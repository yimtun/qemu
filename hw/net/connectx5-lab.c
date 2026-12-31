/* SPDX-License-Identifier: GPL-2.0-or-later */
/* ConnectX-5 lab PF and VFs: bootstrap and event command interface. */
#include "qemu/osdep.h"
#include "hw/pci/pci_device.h"
#include "hw/pci/pcie.h"
#include "hw/pci/pcie_sriov.h"
#include "hw/pci/msix.h"
#include "migration/vmstate.h"
#include "qemu/bswap.h"
#include "qemu/bitmap.h"
#include "qemu/timer.h"
#include "qemu/host-utils.h"
#include "trace.h"

#define TYPE_CONNECTX5_LAB "connectx5-lab"
#define TYPE_CONNECTX5_LAB_VF "connectx5-lab-vf"
OBJECT_DECLARE_SIMPLE_TYPE(ConnectX5Lab, CONNECTX5_LAB)

enum {
    CMD_QUERY_CAP = 0x100,
    CMD_QUERY_ADAPTER = 0x101,
    CMD_INIT_HCA = 0x102,
    CMD_TEARDOWN_HCA = 0x103,
    CMD_ENABLE_HCA = 0x104,
    CMD_DISABLE_HCA = 0x105,
    CMD_QUERY_PAGES = 0x107,
    CMD_MANAGE_PAGES = 0x108,
    CMD_SET_CAP = 0x109,
    CMD_QUERY_ISSI = 0x10a,
    CMD_SET_ISSI = 0x10b,
    CMD_CREATE_MKEY = 0x200,
    CMD_DESTROY_MKEY = 0x202,
    CMD_CREATE_EQ = 0x301,
    CMD_DESTROY_EQ = 0x302,
    CMD_CREATE_CQ = 0x400,
    CMD_DESTROY_CQ = 0x401,
    CMD_CREATE_QP = 0x500,
    CMD_DESTROY_QP = 0x501,
    CMD_RST2INIT_QP = 0x502,
    CMD_INIT2RTR_QP = 0x503,
    CMD_RTR2RTS_QP = 0x504,
    CMD_2ERR_QP = 0x507,
    CMD_2RST_QP = 0x50a,
    CMD_MAD_IFC = 0x50d,
    CMD_CREATE_SRQ = 0x700,
    CMD_DESTROY_SRQ = 0x701,
    CMD_CREATE_XRC_SRQ = 0x705,
    CMD_DESTROY_XRC_SRQ = 0x706,
    CMD_QUERY_HCA_VPORT = 0x762,
    CMD_MODIFY_HCA_VPORT = 0x763,
    CMD_ALLOC_PD = 0x800,
    CMD_DEALLOC_PD = 0x801,
    CMD_ALLOC_UAR = 0x802,
    CMD_DEALLOC_UAR = 0x803,
    CMD_ACCESS_REG = 0x805,
    CMD_ALLOC_XRCD = 0x80e,
    CMD_DEALLOC_XRCD = 0x80f,
    CMD_CREATE_RMP = 0x90c,
    CMD_DESTROY_RMP = 0x90e,
    STATUS_BAD_OPCODE = 2,
    STATUS_BAD_PARAM = 3,
    STATUS_BAD_STATE = 4,
    STATUS_NO_RES = 0xf,
};

enum {
    CX5_LOG_MKEY = 13,
    CX5_MKEYS = 1 << CX5_LOG_MKEY,
    CX5_MAX_VFS = 2,
    CX5_VF_DEVICE_ID = 0x1018,
    CX5_BAR_SIZE = 1 << 20,
    CX5_MSIX_SIZE = 4096,
    CX5_EVENT_CMD = 0xa,
    CX5_VECTORS = 8,
    CX5_EQ_LOG = 13,
    CX5_EQ_PAGES = (1 << CX5_EQ_LOG) / 64,
};

enum {
    RES_PD,
    RES_XRCD,
    RES_MKEY,
    RES_CQ,
    RES_SRQ,
    RES_XRC_SRQ,
    RES_QP,
    RES_COUNT,
};

typedef struct CX5EQ {
    uint64_t pas[CX5_EQ_PAGES];
    uint32_t pi, ci, size, uar, vector;
    bool armed;
} CX5EQ;

typedef struct CX5VPort {
    bool allowed;
    uint8_t policy;
    uint64_t port_guid;
    uint64_t node_guid;
} CX5VPort;

struct ConnectX5Lab {
    PCIDevice parent_obj;
    MemoryRegion bar;
    uint64_t cmdq;
    uint32_t uars;
    uint32_t allocated[RES_COUNT];
    DECLARE_BITMAP(mkeys, CX5_MKEYS);
    uint8_t qp_state[32];
    CX5EQ eq[16];
    CX5EQ *cmd_eq;
    /* PF permission survives VF reset, unlike the VF's own HCA state. */
    CX5VPort vf[CX5_MAX_VFS];
    bool enabled;
    bool initialized;
    uint16_t issi;
    uint8_t host_endianness;
};

/* Only the bootstrap host-endianness register is implemented. */
static unsigned cx5_access_reg(ConnectX5Lab *s, const uint8_t *desc)
{
    PCIDevice *dev = PCI_DEVICE(s);
    uint16_t opmod = lduw_be_p(desc + 22);
    uint64_t in = ldq_be_p(desc + 8), out = ldq_be_p(desc + 48);
    uint8_t data[16] = { 0 };

    if (!s->enabled) {
        return STATUS_BAD_STATE;
    }
    if (lduw_be_p(desc + 26) != 0x7004 || opmod > 1 ||
        ldl_be_p(desc + 4) != 32 || ldl_be_p(desc + 56) != 32 ||
        !out || (out & 0x1ff)) {
        return STATUS_BAD_PARAM;
    }
    if (!opmod) {
        if (!in || (in & 0x1ff) ||
            pci_dma_read(dev, in, data, 1) != MEMTX_OK ||
            (data[0] != 0 && data[0] != 0x80)) {
            return STATUS_BAD_PARAM;
        }
    } else {
        data[0] = s->host_endianness;
    }
    if (pci_dma_write(dev, out, data, sizeof(data)) != MEMTX_OK) {
        return STATUS_BAD_PARAM;
    }
    s->host_endianness = data[0];
    return 0;
}

/* The PRM capability union occupies eight 512-byte command mailboxes. */
#define CX5_CAP_BYTES 4096
#define CX5_MAILBOX_DATA 512
#define CX5_MAILBOX_NEXT 560
#define CX5_CAP_NUM_PORTS (0x1b8 / 8)

static unsigned cx5_mailbox_transfer(PCIDevice *dev, uint64_t addr,
                                     uint8_t *data, size_t len, bool output)
{
    uint64_t blocks[CX5_CAP_BYTES / CX5_MAILBOX_DATA];
    size_t count = DIV_ROUND_UP(len, CX5_MAILBOX_DATA);

    if (count > ARRAY_SIZE(blocks)) {
        return STATUS_BAD_PARAM;
    }
    for (size_t i = 0; i < count; i++) {
        uint8_t next[8];

        if (!addr || (addr & 0x3ff)) {
            return STATUS_BAD_PARAM;
        }
        for (size_t j = 0; j < i; j++) {
            if (addr == blocks[j]) {
                return STATUS_BAD_PARAM;
            }
        }
        blocks[i] = addr;
        if (i + 1 < count) {
            if (pci_dma_read(dev, addr + CX5_MAILBOX_NEXT, next,
                             sizeof(next)) != MEMTX_OK) {
                return STATUS_BAD_PARAM;
            }
            addr = ldq_be_p(next);
        }
    }
    for (size_t i = 0; i < count; i++) {
        size_t n = MIN(len, CX5_MAILBOX_DATA);
        MemTxResult ret = output ? pci_dma_write(dev, blocks[i], data, n)
                                 : pci_dma_read(dev, blocks[i], data, n);

        if (ret != MEMTX_OK) {
            return STATUS_BAD_PARAM;
        }
        data += n;
        len -= n;
    }
    return 0;
}

static unsigned cx5_general_caps(ConnectX5Lab *s, const uint8_t *desc,
                                 bool query)
{
    uint8_t caps[CX5_CAP_BYTES] = {
        [16] = 10, /* log_max_srq_sz */
        [17] = 10, /* log_max_qp_sz */
        [19] = 5, /* log_max_qp */
        [21] = 5, /* log_max_srq */
        [25] = 12, /* log_max_cq_sz */
        [27] = 5, /* log_max_cq */
        [29] = CX5_LOG_MKEY, /* log_max_mkey */
        [47] = 1, /* gid_table_size */
        [56] = 20, /* log_max_msg */
        [71] = 8, /* xrc */
        [75] = 12, /* log_pg_sz */
        [77] = 8, /* log_bf_reg_size */
        [82] = 2, /* max_wqe_sz_sq = 512 */
        [86] = 2, /* max_wqe_sz_rq = 512 */
        [101] = 5, /* log_max_pd */
        [103] = 5, /* log_max_xrcd */
        [CX5_CAP_NUM_PORTS] = 1,
        [0xe0 / 8] = CX5_EQ_LOG,
        [0xf8 / 8] = 4, /* log_max_eq */
    };
    uint8_t requested[CX5_CAP_BYTES];
    unsigned status;
    uint16_t opmod = lduw_be_p(desc + 22);

    if (!pci_is_vf(PCI_DEVICE(s))) {
        caps[0x1a0 / 8] = 0x80; /* vport_group_manager */
    }
    if (!s->enabled || (!query && s->initialized)) {
        return STATUS_BAD_STATE;
    }
    if (opmod > (query ? 1 : 0) || ldl_be_p(desc + 24) ||
        ldl_be_p(desc + 4) != (query ? 16 : 16 + sizeof(caps)) ||
        ldl_be_p(desc + 56) != (query ? 16 + sizeof(caps) : 16)) {
        return STATUS_BAD_PARAM;
    }
    if (query) {
        return cx5_mailbox_transfer(PCI_DEVICE(s), ldq_be_p(desc + 48),
                                    caps, sizeof(caps), true);
    }
    /* The lab profile is fixed across QUERY_CAP and SET_CAP. */
    status = cx5_mailbox_transfer(PCI_DEVICE(s), ldq_be_p(desc + 8),
                                  requested, sizeof(requested), false);
    if (status) {
        return status;
    }

    return memcmp(requested, caps, sizeof(caps)) ? STATUS_BAD_PARAM : 0;
}

static void cx5_drop_eq(ConnectX5Lab *s, CX5EQ *eq)
{
    if (s->cmd_eq == eq) {
        s->cmd_eq = NULL;
    }
    if (eq->size) {
        msix_vector_unuse(PCI_DEVICE(s), eq->vector);
        memset(eq, 0, sizeof(*eq));
    }
}

static bool cx5_eq_uses_uar(const ConnectX5Lab *s, unsigned uar)
{
    for (unsigned i = 0; i < ARRAY_SIZE(s->eq); i++) {
        if (s->eq[i].size && s->eq[i].uar == uar) {
            return true;
        }
    }
    return false;
}

static unsigned cx5_destroy_eq(ConnectX5Lab *s, const uint8_t *desc)
{
    unsigned id = ldl_be_p(desc + 24);

    if (!s->initialized) {
        return STATUS_BAD_STATE;
    }
    if (id >= ARRAY_SIZE(s->eq) || !s->eq[id].size ||
        ldl_be_p(desc + 4) != 16 || ldl_be_p(desc + 56) != 16 ||
        lduw_be_p(desc + 22)) {
        return STATUS_BAD_PARAM;
    }
    cx5_drop_eq(s, &s->eq[id]);
    return 0;
}

static void cx5_clear_eqs(ConnectX5Lab *s)
{
    for (unsigned i = 0; i < ARRAY_SIZE(s->eq); i++) {
        cx5_drop_eq(s, &s->eq[i]);
    }
}

/* The inline 16 bytes precede the EQ context in the first mailbox. */
static unsigned cx5_create_eq(ConnectX5Lab *s, const uint8_t *desc,
                              uint8_t *out)
{
    uint8_t buf[256 + CX5_EQ_PAGES * 8];
    unsigned len = ldl_be_p(desc + 4) - 16;
    CX5EQ next = { 0 };
    unsigned log, pages;
    bool command;

    if (len < 264 || len > sizeof(buf) || ldl_be_p(desc + 56) != 16 ||
        lduw_be_p(desc + 22) ||
        cx5_mailbox_transfer(PCI_DEVICE(s), ldq_be_p(desc + 8),
                             buf, len, false)) {
        return STATUS_BAD_PARAM;
    }
    log = buf[12] & 31;
    next.uar = (ldl_be_p(buf + 12) & 0xffffff) - 16;
    next.vector = ldl_be_p(buf + 20) & 0xfff;
    command = !!(ldq_be_p(buf + 72) & (1ULL << CX5_EVENT_CMD));
    if (log > CX5_EQ_LOG || next.uar >= 32 ||
        !(s->uars & (1U << next.uar)) || next.vector >= CX5_VECTORS ||
        (buf[24] & 31) || (ldl_be_p(buf + 8) & 0xfc0) ||
        ldl_be_p(buf + 40) || ldl_be_p(buf + 44)) {
        return STATUS_BAD_PARAM;
    }
    next.size = 1U << log;
    pages = DIV_ROUND_UP(next.size, 64);
    if (len != 256 + pages * 8) {
        return STATUS_BAD_PARAM;
    }
    for (unsigned i = 0; i < pages; i++) {
        next.pas[i] = ldq_be_p(buf + 256 + i * 8);
        if (!next.pas[i] || (next.pas[i] & 4095)) {
            return STATUS_BAD_PARAM;
        }
    }
    if (command && s->cmd_eq) {
        return STATUS_BAD_STATE;
    }
    for (unsigned id = 0; id < ARRAY_SIZE(s->eq); id++) {
        if (!s->eq[id].size) {
            s->eq[id] = next;
            if (command) {
                s->cmd_eq = &s->eq[id];
            }
            msix_vector_use(PCI_DEVICE(s), next.vector);
            out[11] = id;
            return 0;
        }
    }
    return STATUS_NO_RES;
}

static void cx5_notify(ConnectX5Lab *s, CX5EQ *eq)
{
    if (eq->armed && eq->pi != eq->ci && msix_enabled(PCI_DEVICE(s))) {
        eq->armed = false;
        trace_connectx5_lab_irq(eq->vector, eq->pi, eq->ci);
        msix_notify(PCI_DEVICE(s), eq->vector);
    }
}

static void cx5_doorbell(ConnectX5Lab *s, hwaddr offset, uint32_t value)
{
    unsigned id = value >> 24;
    CX5EQ *eq;
    uint32_t advance;

    if (id >= ARRAY_SIZE(s->eq)) {
        return;
    }
    eq = &s->eq[id];
    advance = (value - eq->ci) & 0xffffff;
    if (!eq->size || (offset >> 12) != eq->uar + 16 ||
        advance > eq->pi - eq->ci) {
        return;
    }
    eq->ci += advance;
    if ((offset & 4095) == 0x40) {
        eq->armed = true;
    }
    trace_connectx5_lab_doorbell(id, eq->ci, eq->armed);
    cx5_notify(s, eq);
}

static void cx5_post_cmd(ConnectX5Lab *s, CX5EQ *eq, unsigned slot)
{
    PCIDevice *dev = PCI_DEVICE(s);
    uint8_t event[64] = { [1] = CX5_EVENT_CMD };
    unsigned index = eq->pi & (eq->size - 1);
    uint64_t addr = eq->pas[index / 64] + (index % 64) * 64;

    if (eq->pi - eq->ci >= eq->size) {
        return;
    }
    stl_be_p(event + 32, 1U << slot);
    event[63] = !!(eq->pi & eq->size);
    /* Publish ownership only after the command and EQE are visible. */
    if (pci_dma_write(dev, addr, event, 63) != MEMTX_OK ||
        pci_dma_write(dev, addr + 63, event + 63, 1) != MEMTX_OK) {
        return;
    }
    eq->pi++;
    cx5_notify(s, eq);
}

static uint64_t cx5_node_guid(PCIDevice *dev)
{
    return 0x0200000000000000ULL |
           ((uint64_t)pci_bus_num(pci_get_bus(dev)) << 8) | dev->devfn;
}

static unsigned cx5_set_hca(ConnectX5Lab *s, const uint8_t *desc, bool enable)
{
    PCIDevice *dev = PCI_DEVICE(s);
    unsigned id = ldl_be_p(desc + 24);

    if (ldl_be_p(desc + 4) != 16 || lduw_be_p(desc + 22) ||
        id > CX5_MAX_VFS || ldl_be_p(desc + 28)) {
        return STATUS_BAD_PARAM;
    }

    /* Linux enables function N before it sets PCI SR-IOV VF Enable. */
    if (id) {
        if (pci_is_vf(dev)) {
            return STATUS_BAD_PARAM;
        }
        if (!s->initialized || s->vf[id - 1].allowed == enable) {
            return STATUS_BAD_STATE;
        }
        s->vf[id - 1] = (CX5VPort) { .allowed = enable };
        if (enable) {
            /* VF offset and stride are both one in this PCI profile. */
            uint64_t node = cx5_node_guid(dev) + id;

            s->vf[id - 1].node_guid = node;
            s->vf[id - 1].port_guid = node | (1ULL << 32);
        }
        return 0;
    }

    if (pci_is_vf(dev) && enable) {
        ConnectX5Lab *pf = CONNECTX5_LAB(pcie_sriov_get_pf(dev));

        if (!pf->vf[pcie_sriov_vf_number(dev)].allowed) {
            return STATUS_BAD_STATE;
        }
    }
    if (s->initialized || s->enabled == enable) {
        return STATUS_BAD_STATE;
    }
    s->enabled = enable;
    s->issi = 0;
    s->host_endianness = 0;
    return 0;
}

/* The PF owns VF identities. VF FLR must not discard the PF's settings. */
static unsigned cx5_vport_context(ConnectX5Lab *s, const uint8_t *desc,
                                  bool query)
{
    PCIDevice *dev = PCI_DEVICE(s);
    uint8_t ctx[512] = { 0 };
    unsigned id = lduw_be_p(desc + 26);
    unsigned select;
    CX5VPort *vp;

    if (!s->initialized) {
        return STATUS_BAD_STATE;
    }
    if (lduw_be_p(desc + 22) || ldl_be_p(desc + 28) ||
        ldl_be_p(desc + 4) != (query ? 16 : 16 + sizeof(ctx)) ||
        ldl_be_p(desc + 56) != (query ? 16 + sizeof(ctx) : 16)) {
        return STATUS_BAD_PARAM;
    }
    if (pci_is_vf(dev)) {
        if (!query || ldl_be_p(desc + 24)) {
            return STATUS_BAD_PARAM;
        }
        s = CONNECTX5_LAB(pcie_sriov_get_pf(dev));
        id = pcie_sriov_vf_number(dev) + 1;
    } else if (query && !ldl_be_p(desc + 24)) {
        uint64_t node = cx5_node_guid(dev);

        ctx[32] = 0x40; /* has_smi */
        ctx[34] = 0x20;
        ctx[35] = 0x11;
        stq_be_p(ctx + 40, node);
        stq_be_p(ctx + 48, node | (1ULL << 32));
        stq_be_p(ctx + 56, node);
        return cx5_mailbox_transfer(dev, ldq_be_p(desc + 48), ctx,
                                    sizeof(ctx), true);
    } else if (lduw_be_p(desc + 24) != 0x8000 || !id || id > CX5_MAX_VFS) {
        return STATUS_BAD_PARAM;
    }
    vp = &s->vf[id - 1];
    if (!vp->allowed) {
        return STATUS_BAD_STATE;
    }
    if (query) {
        ctx[34] = 0x20 | vp->policy;
        ctx[35] = 0x11;
        stq_be_p(ctx + 40, vp->node_guid);
        stq_be_p(ctx + 48, vp->port_guid);
        stq_be_p(ctx + 56, vp->node_guid);
        return cx5_mailbox_transfer(dev, ldq_be_p(desc + 48), ctx,
                                    sizeof(ctx), true);
    }
    if (cx5_mailbox_transfer(dev, ldq_be_p(desc + 8), ctx, sizeof(ctx),
                             false)) {
        return STATUS_BAD_PARAM;
    }
    select = ldl_be_p(ctx);
    if ((select & ~7U) || ((select & 4) && (ctx[34] & 15) > 2)) {
        return STATUS_BAD_PARAM;
    }
    if (((select & 1) && !ldq_be_p(ctx + 48)) ||
        ((select & 2) && !ldq_be_p(ctx + 56))) {
        return STATUS_BAD_PARAM;
    }
    if (select & 1) {
        vp->port_guid = ldq_be_p(ctx + 48);
    }
    if (select & 2) {
        vp->node_guid = ldq_be_p(ctx + 56);
    }
    if (select & 4) {
        vp->policy = ctx[34] & 15;
    }
    return 0;
}

/* Local subnet-management GETs used during mlx5_ib registration. */
static unsigned cx5_mad_ifc(ConnectX5Lab *s, const uint8_t *desc)
{
    PCIDevice *dev = PCI_DEVICE(s);
    uint8_t mad[256], *data = mad + 64;
    uint64_t node = cx5_node_guid(dev);
    uint64_t port = node | (1ULL << 32);
    unsigned attr, mod;

    if (!s->initialized) {
        return STATUS_BAD_STATE;
    }
    if (ldl_be_p(desc + 4) != 272 || ldl_be_p(desc + 56) != 272 ||
        lduw_be_p(desc + 22) != 3 || ldl_be_p(desc + 24) != 1 ||
        cx5_mailbox_transfer(dev, ldq_be_p(desc + 8), mad, sizeof(mad),
                             false)) {
        return STATUS_BAD_PARAM;
    }
    if (pci_is_vf(dev)) {
        ConnectX5Lab *pf = CONNECTX5_LAB(pcie_sriov_get_pf(dev));
        CX5VPort *vp = &pf->vf[pcie_sriov_vf_number(dev)];

        node = vp->node_guid;
        port = vp->port_guid;
    }
    attr = lduw_be_p(mad + 16);
    mod = ldl_be_p(mad + 20);
    trace_connectx5_lab_mad(desc[27], attr, mod);
    if (ldl_be_p(mad) == 0x01040101 && attr == 1 && !mod) {
        /* Performance management ClassPortInfo, no extended counters. */
        mad[3] = 0x81;
        memset(data, 0, 192);
        data[0] = data[1] = 1;
        return cx5_mailbox_transfer(dev, ldq_be_p(desc + 48), mad,
                                    sizeof(mad), true);
    }
    if (ldl_be_p(mad) != 0x01010101) {
        return STATUS_BAD_PARAM;
    }
    mad[3] = 0x81; /* GET_RESP */
    memset(data, 0, 192);
    if (mod && !((attr == 0x15 || attr == 0xff90) && mod == 1)) {
        return STATUS_BAD_PARAM;
    }
    switch (attr) {
    case 0xff90: /* ExtendedPortInfo: no extended speeds. */
        break;
    case 0x10: /* NodeDescription */
        memcpy(data, "ConnectX-5 lab", 14);
        break;
    case 0x11: /* NodeInfo */
        stl_be_p(data, 0x01010101); /* base, class, CA, port count */
        stq_be_p(data + 4, node);
        stq_be_p(data + 12, node);
        stq_be_p(data + 20, port);
        stw_be_p(data + 28, 1);
        stw_be_p(data + 30, pci_is_vf(dev) ? CX5_VF_DEVICE_ID : 0x1017);
        stl_be_p(data + 36, 0x010015b3);
        break;
    case 0x14: /* GUIDInfo */
        stq_be_p(data, port);
        break;
    case 0x15: /* PortInfo: disconnected until a fabric is attached. */
        stw_be_p(data + 8, 0xfe80);
        data[28] = data[29] = data[30] = data[31] = 1;
        data[32] = 0x11;
        data[33] = 0x20;
        data[35] = 0x11;
        data[36] = 0x40;
        data[37] = 0x10;
        data[41] = 4;
        data[50] = 1;
        break;
    case 0x16: /* P_Key table */
        stw_be_p(data, 0xffff);
        break;
    default:
        return STATUS_BAD_PARAM;
    }
    return cx5_mailbox_transfer(dev, ldq_be_p(desc + 48), mad, sizeof(mad),
                                true);
}

/* Control-plane handles only. No WQE execution or payload DMA yet. */
static unsigned cx5_resource(ConnectX5Lab *s, const uint8_t *desc,
                             uint8_t *out, unsigned pool, bool create)
{
    unsigned len = ldl_be_p(desc + 4);
    uint32_t busy;
    uint32_t *used = &s->allocated[pool];
    unsigned id = ldl_be_p(desc + 24) & 0xffffff;
    uint8_t context[CX5_CAP_BYTES];

    if (!s->initialized) {
        return STATUS_BAD_STATE;
    }
    if (ldl_be_p(desc + 56) != 16 || lduw_be_p(desc + 22)) {
        return STATUS_BAD_PARAM;
    }
    if (!create) {
        if (pool == RES_MKEY) {
            if (len != 16 || !id || id > CX5_MKEYS ||
                !test_bit(id - 1, s->mkeys)) {
                return STATUS_BAD_PARAM;
            }
            clear_bit(id - 1, s->mkeys);
            return 0;
        }
        if (len != 16 || !id || id > 32 || !(*used & (1U << (id - 1)))) {
            return STATUS_BAD_PARAM;
        }
        *used &= ~(1U << (id - 1));
        return 0;
    }
    if (pool == RES_PD || pool == RES_XRCD) {
        if (len != 16) {
            return STATUS_BAD_PARAM;
        }
    } else if (len < 272 || (len & 7) ||
               cx5_mailbox_transfer(PCI_DEVICE(s), ldq_be_p(desc + 8),
                                    context, len - 16, false)) {
        return STATUS_BAD_PARAM;
    }
    if (pool == RES_MKEY) {
        id = find_first_zero_bit(s->mkeys, CX5_MKEYS);
        if (id == CX5_MKEYS) {
            return STATUS_NO_RES;
        }
        set_bit(id, s->mkeys);
        stl_be_p(out + 8, id + 1);
        return 0;
    }
    /* RMP and XRC SRQs share the driver's SRQ number space. */
    busy = *used;
    if (pool == RES_SRQ || pool == RES_XRC_SRQ) {
        busy = s->allocated[RES_SRQ] | s->allocated[RES_XRC_SRQ];
    }
    if (busy == UINT32_MAX) {
        return STATUS_NO_RES;
    }
    id = ctz32(~busy);
    if (pool == RES_QP) {
        s->qp_state[id] = 0;
    }
    *used |= 1U << id;
    stl_be_p(out + 8, id + 1);
    return 0;
}

/* Track the bootstrap QP lifecycle independently for each function. */
static unsigned cx5_transition_qp(ConnectX5Lab *s, const uint8_t *desc,
                                  unsigned opcode)
{
    unsigned id = ldl_be_p(desc + 24) & 0xffffff;
    unsigned len = ldl_be_p(desc + 4);
    uint8_t context[256];
    uint8_t *state;

    if (!s->initialized) {
        return STATUS_BAD_STATE;
    }
    if (!id || id > 32 || !(s->allocated[RES_QP] & (1U << (id - 1))) ||
        ldl_be_p(desc + 56) != 16) {
        return STATUS_BAD_PARAM;
    }
    state = &s->qp_state[id - 1];
    if (opcode == CMD_2RST_QP || opcode == CMD_2ERR_QP) {
        if (len != 16) {
            return STATUS_BAD_PARAM;
        }
        *state = opcode == CMD_2RST_QP ? 0 : 6;
        return 0;
    }
    if (*state != opcode - CMD_RST2INIT_QP) {
        return STATUS_BAD_STATE;
    }
    if (len != 16 + sizeof(context) ||
        cx5_mailbox_transfer(PCI_DEVICE(s), ldq_be_p(desc + 8), context,
                             sizeof(context), false)) {
        return STATUS_BAD_PARAM;
    }
    (*state)++;
    return 0;
}

static void cx5_command(ConnectX5Lab *s, unsigned slot)
{
    PCIDevice *dev = PCI_DEVICE(s);
    uint64_t addr = s->cmdq + slot * 64;
    uint8_t desc[64], out[112] = { 0 };
    unsigned opcode, status = 0, required = 16;
    uint32_t inlen, outlen;
    uint64_t mailbox;
    /* The command EQ's own creation and destruction use polling. */
    CX5EQ *cmd_eq = s->cmd_eq;

    if (pci_dma_read(dev, addr, desc, sizeof(desc)) != MEMTX_OK ||
        !(desc[63] & 1)) {
        return;
    }
    opcode = lduw_be_p(desc + 16);
    inlen = ldl_be_p(desc + 4);
    outlen = ldl_be_p(desc + 56);
    mailbox = ldq_be_p(desc + 48);
    if (desc[0] != 7 || inlen < 16 || outlen < 12) {
        status = STATUS_BAD_PARAM;
    } else {
        switch (opcode) {
        case CMD_CREATE_EQ:
            status = s->initialized ? cx5_create_eq(s, desc, out)
                                    : STATUS_BAD_STATE;
            break;
        case CMD_DESTROY_EQ:
            status = cx5_destroy_eq(s, desc);
            break;
        case CMD_ALLOC_PD:
            status = cx5_resource(s, desc, out, RES_PD, true);
            break;
        case CMD_DEALLOC_PD:
            status = cx5_resource(s, desc, out, RES_PD, false);
            break;
        case CMD_ALLOC_XRCD:
            status = cx5_resource(s, desc, out, RES_XRCD, true);
            break;
        case CMD_DEALLOC_XRCD:
            status = cx5_resource(s, desc, out, RES_XRCD, false);
            break;
        case CMD_CREATE_MKEY:
            status = cx5_resource(s, desc, out, RES_MKEY, true);
            break;
        case CMD_DESTROY_MKEY:
            status = cx5_resource(s, desc, out, RES_MKEY, false);
            break;
        case CMD_CREATE_CQ:
            status = cx5_resource(s, desc, out, RES_CQ, true);
            break;
        case CMD_DESTROY_CQ:
            status = cx5_resource(s, desc, out, RES_CQ, false);
            break;
        case CMD_RST2INIT_QP:
        case CMD_INIT2RTR_QP:
        case CMD_RTR2RTS_QP:
        case CMD_2ERR_QP:
        case CMD_2RST_QP:
            status = cx5_transition_qp(s, desc, opcode);
            break;
        case CMD_CREATE_RMP:
        case CMD_CREATE_SRQ:
            status = cx5_resource(s, desc, out, RES_SRQ, true);
            break;
        case CMD_DESTROY_RMP:
        case CMD_DESTROY_SRQ:
            status = cx5_resource(s, desc, out, RES_SRQ, false);
            break;
        case CMD_CREATE_XRC_SRQ:
            status = cx5_resource(s, desc, out, RES_XRC_SRQ, true);
            break;
        case CMD_DESTROY_XRC_SRQ:
            status = cx5_resource(s, desc, out, RES_XRC_SRQ, false);
            break;
        case CMD_CREATE_QP:
            status = cx5_resource(s, desc, out, RES_QP, true);
            break;
        case CMD_DESTROY_QP:
            status = cx5_resource(s, desc, out, RES_QP, false);
            break;
        case CMD_MAD_IFC:
            status = cx5_mad_ifc(s, desc);
            break;
        case CMD_QUERY_HCA_VPORT:
        case CMD_MODIFY_HCA_VPORT:
            status = cx5_vport_context(s, desc, opcode == CMD_QUERY_HCA_VPORT);
            break;
        case CMD_ALLOC_UAR:
        case CMD_DEALLOC_UAR: {
            /* BAR0 pages 16..47 are reserved for user access regions. */
            unsigned idx = ldl_be_p(desc + 24) - 16;

            if (!s->initialized) {
                status = STATUS_BAD_STATE;
            } else if (inlen != 16 || outlen != 16 || lduw_be_p(desc + 22)) {
                status = STATUS_BAD_PARAM;
            } else if (opcode == CMD_ALLOC_UAR) {
                if (s->uars == UINT32_MAX) {
                    status = STATUS_NO_RES;
                } else {
                    idx = ctz32(~s->uars);
                    s->uars |= 1U << idx;
                    stl_be_p(out + 8, 16 + idx);
                }
            } else if (idx >= 32 || !(s->uars & (1U << idx))) {
                status = STATUS_BAD_PARAM;
            } else if (cx5_eq_uses_uar(s, idx)) {
                status = STATUS_BAD_STATE;
            } else {
                s->uars &= ~(1U << idx);
            }
            break;
        }
        case CMD_QUERY_ADAPTER: {
            uint8_t adapter[256] = { 0 };

            if (!s->initialized) {
                status = STATUS_BAD_STATE;
            } else if (inlen != 16 || outlen != 16 + sizeof(adapter) ||
                       lduw_be_p(desc + 22)) {
                status = STATUS_BAD_PARAM;
            } else {
                /* Last 16 bytes of the adapter parameter block are the PSID. */
                memcpy(adapter + 240, "CX5LAB0000000001", 16);
                status = cx5_mailbox_transfer(dev, mailbox, adapter,
                                              sizeof(adapter), true);
            }
            break;
        }
        case CMD_QUERY_CAP:
        case CMD_SET_CAP:
            status = cx5_general_caps(s, desc, opcode == CMD_QUERY_CAP);
            break;
        case CMD_INIT_HCA:
        case CMD_TEARDOWN_HCA:
            if (!s->enabled || s->initialized == (opcode == CMD_INIT_HCA)) {
                status = STATUS_BAD_STATE;
            } else if (lduw_be_p(desc + 22) || ldl_be_p(desc + 24) ||
                       ldl_be_p(desc + 28) || outlen != 16 ||
                       inlen != (opcode == CMD_INIT_HCA ? 32 : 16)) {
                status = STATUS_BAD_PARAM;
            } else if (opcode == CMD_INIT_HCA) {
                uint8_t owner[16];

                status = cx5_mailbox_transfer(dev, ldq_be_p(desc + 8),
                                              owner, sizeof(owner), false);
                if (!status && memcmp(owner, (uint8_t[16]) { 0 },
                                      sizeof(owner))) {
                    status = STATUS_BAD_PARAM;
                }
                s->initialized = !status;
            } else {
                memset(s->vf, 0, sizeof(s->vf));
                cx5_clear_eqs(s);
                bitmap_zero(s->mkeys, CX5_MKEYS);
                memset(s->allocated, 0, sizeof(s->allocated));
                s->uars = 0;
                s->initialized = false;
            }
            break;
        case CMD_ENABLE_HCA:
        case CMD_DISABLE_HCA:
            status = cx5_set_hca(s, desc, opcode == CMD_ENABLE_HCA);
            break;
        case CMD_QUERY_ISSI:
            required = sizeof(out);
            if (outlen < required || !mailbox || (mailbox & 0x1ff)) {
                status = STATUS_BAD_PARAM;
                break;
            }
            stw_be_p(out + 10, s->issi);
            stl_be_p(out + 108, 2);
            if (pci_dma_write(dev, mailbox, out + 16, required - 16)
                != MEMTX_OK) {
                status = STATUS_BAD_PARAM;
            }
            break;
        case CMD_SET_ISSI:
            if (lduw_be_p(desc + 26) != 1) {
                status = STATUS_BAD_PARAM;
            } else {
                s->issi = 1;
            }
            break;
        case CMD_ACCESS_REG:
            status = cx5_access_reg(s, desc);
            break;
        case CMD_MANAGE_PAGES:
            /* Linux submits GIVE even when QUERY_PAGES returned zero. */
            if (lduw_be_p(desc + 22) != 1 || ldl_be_p(desc + 24) != 0 ||
                ldl_be_p(desc + 28) != 0 || inlen != 16) {
                status = STATUS_BAD_PARAM;
                break;
            }
            /* fall through */
        case CMD_QUERY_PAGES:
            /* The bootstrap model needs zero guest firmware pages. */
            if (!s->enabled) {
                status = STATUS_BAD_STATE;
            }
            break;
        default:
            status = STATUS_BAD_OPCODE;
        }
    }
    out[0] = status;
    trace_connectx5_lab_command(slot, opcode, status);
    if (pci_dma_write(dev, addr + 32, out, MIN(outlen, 16)) == MEMTX_OK) {
        uint8_t done = 0;

        if (pci_dma_write(dev, addr + 63, &done, 1) == MEMTX_OK &&
            cmd_eq && cmd_eq == s->cmd_eq) {
            cx5_post_cmd(s, cmd_eq, slot);
        }
    }
}

static uint64_t cx5_read(void *opaque, hwaddr offset, unsigned size)
{
    ConnectX5Lab *s = opaque;

    switch (offset) {
    case 4:
        return 5 << 16; /* Command interface revision. */
    case 0x10:
        return s->cmdq >> 32;
    case 0x14:
        return (uint32_t)s->cmdq | 0x56; /* 32 slots, 64 bytes each. */
    case 0x1010:
        return qemu_clock_get_ms(QEMU_CLOCK_VIRTUAL) / 100;
    default:
        return 0;
    }
}

static void cx5_write(void *opaque, hwaddr offset, uint64_t val, unsigned size)
{
    ConnectX5Lab *s = opaque;

    if ((offset & 4095) == 0x40 || (offset & 4095) == 0x48) {
        cx5_doorbell(s, offset, val);
        return;
    }
    switch (offset) {
    case 0x10:
        s->cmdq = (val << 32) | (uint32_t)s->cmdq;
        break;
    case 0x14:
        s->cmdq = (s->cmdq & ~UINT64_C(0xffffffff)) | (val & 0xfffff000);
        break;
    case 0x18:
        for (unsigned slot = 0; slot < 32; slot++) {
            if (val & (1U << slot)) {
                cx5_command(s, slot);
            }
        }
        break;
    }
}

static const MemoryRegionOps cx5_ops = {
    .read = cx5_read,
    .write = cx5_write,
    .endianness = DEVICE_BIG_ENDIAN,
    .valid = { .min_access_size = 4, .max_access_size = 4 },
};

static void cx5_vf_write_config(PCIDevice *dev, uint32_t addr, uint32_t val,
                                int len)
{
    pci_default_write_config(dev, addr, val, len);
    pcie_cap_flr_write_config(dev, addr, val, len);
}

static void cx5_realize(PCIDevice *dev, Error **errp)
{
    ConnectX5Lab *s = CONNECTX5_LAB(dev);

    if (msix_init_exclusive_bar(dev, CX5_VECTORS, 4, errp) < 0) {
        return;
    }
    pcie_endpoint_cap_init(dev, 0x80);
    if (pci_is_vf(dev)) {
        pcie_cap_flr_init(dev);
    } else {
        if (!pcie_sriov_pf_init(dev, 0x100, TYPE_CONNECTX5_LAB_VF,
                                CX5_VF_DEVICE_ID, CX5_MAX_VFS, CX5_MAX_VFS,
                                1, 1, errp)) {
            pcie_cap_exit(dev);
            msix_uninit_exclusive_bar(dev);
            return;
        }
        pcie_sriov_pf_init_vf_bar(dev, 0, PCI_BASE_ADDRESS_MEM_TYPE_64,
                                  CX5_BAR_SIZE);
        pcie_sriov_pf_init_vf_bar(dev, 4, PCI_BASE_ADDRESS_SPACE_MEMORY,
                                  CX5_MSIX_SIZE);
    }
    memory_region_init_io(&s->bar, OBJECT(s), &cx5_ops, s,
                          "connectx5-init", CX5_BAR_SIZE);
    pci_register_bar(dev, 0, PCI_BASE_ADDRESS_MEM_TYPE_64, &s->bar);
}

static void cx5_exit(PCIDevice *dev)
{
    if (!pci_is_vf(dev)) {
        pcie_sriov_pf_exit(dev);
    }
    msix_uninit_exclusive_bar(dev);
    pcie_cap_exit(dev);
}

static void cx5_reset(Object *obj, ResetType type)
{
    ConnectX5Lab *s = CONNECTX5_LAB(obj);

    cx5_clear_eqs(s);
    memset(s->vf, 0, sizeof(s->vf));
    memset(s->allocated, 0, sizeof(s->allocated));
    bitmap_zero(s->mkeys, CX5_MKEYS);
    s->cmdq = 0;
    s->uars = 0;
    s->initialized = false;
    s->enabled = false;
    s->host_endianness = 0;
    s->issi = 0;
}

static const VMStateDescription cx5_vmstate = {
    .name = TYPE_CONNECTX5_LAB,
    .unmigratable = 1,
};

static void cx5_class_init(ObjectClass *klass, const void *data)
{
    PCIDeviceClass *pc = PCI_DEVICE_CLASS(klass);
    DeviceClass *dc = DEVICE_CLASS(klass);

    pc->realize = cx5_realize;
    pc->exit = cx5_exit;
    pc->vendor_id = 0x15b3;
    pc->device_id = 0x1017;
    pc->class_id = 0x0207; /* InfiniBand controller. */
    dc->desc = "Experimental ConnectX-5 lab PF (bootstrap)";
    dc->vmsd = &cx5_vmstate;
    RESETTABLE_CLASS(klass)->phases.hold = cx5_reset;
    set_bit(DEVICE_CATEGORY_NETWORK, dc->categories);
}

static const TypeInfo cx5_info = {
    .name = TYPE_CONNECTX5_LAB,
    .parent = TYPE_PCI_DEVICE,
    .instance_size = sizeof(ConnectX5Lab),
    .class_init = cx5_class_init,
    .interfaces = (const InterfaceInfo[]) {
        { INTERFACE_PCIE_DEVICE }, { }
    },
};

static void cx5_vf_class_init(ObjectClass *klass, const void *data)
{
    PCIDeviceClass *pc = PCI_DEVICE_CLASS(klass);
    DeviceClass *dc = DEVICE_CLASS(klass);

    pc->device_id = CX5_VF_DEVICE_ID;
    pc->config_write = cx5_vf_write_config;
    dc->desc = "Experimental ConnectX-5 lab VF";
    dc->user_creatable = false;
}

static const TypeInfo cx5_vf_info = {
    .name = TYPE_CONNECTX5_LAB_VF,
    .parent = TYPE_CONNECTX5_LAB,
    .class_init = cx5_vf_class_init,
};

static void cx5_register_types(void)
{
    type_register_static(&cx5_info);
    type_register_static(&cx5_vf_info);
}

type_init(cx5_register_types)
