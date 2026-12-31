#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-2.0-or-later
"""Exercise the lab PF command and event queues via qtest."""
import struct
import subprocess
import sys


def check(binary):
    bar, queue, mailbox = 0xe0000000, 0x100000, 0x101000
    cmd = [binary, "-machine", "q35,accel=qtest", "-m", "64M", "-nodefaults",
           "-display", "none", "-qtest", "stdio", "-qtest-log", "/dev/null",
           "-device", "connectx5-lab,addr=04.0"]
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        def request(line):
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
            result = proc.stdout.readline().strip().split()
            if not result or result[0] != "OK":
                raise RuntimeError(f"{line}: {result}")
            return result[1] if len(result) > 1 else None

        def store(addr, data):
            request(f"write {addr:#x} {len(data)} 0x{data.hex()}")

        def load(addr, count):
            return bytes.fromhex(request(f"read {addr:#x} {count}")[2:])

        def config(reg):
            request(f"outl 0xcf8 {0x80002000 + reg:#x}")

        def submit(opcode, *, slot=0, size=16, arg16=0, reg=None, read=False,
                   inlen=16, opmod=0, inbox=0, base=bar, cmdq=queue,
                   other=False):
            desc = bytearray(64)
            desc[0], desc[63] = 7, 1
            struct.pack_into(">IQ", desc, 4, inlen, inbox)
            struct.pack_into(">H", desc, 22, opmod)
            struct.pack_into(">H", desc, 16, opcode)
            struct.pack_into(">H", desc, 26, arg16)
            if other:
                desc[24] = 0x80
            if reg is not None:
                struct.pack_into(">IQ", desc, 4, 32, mailbox + 4096)
                struct.pack_into(">H", desc, 22, int(read))
                struct.pack_into(">H", desc, 26, reg)
            struct.pack_into(">QI", desc, 48, mailbox, size)
            addr = cmdq + slot * 64
            store(addr, desc)
            store(base + 0x18, struct.pack(">I", 1 << slot))
            response = load(addr, 64)
            assert response[63] == 0, "device retained command ownership"
            return response[32:48]

        try:
            config(0)
            assert int(request("inl 0xcfc"), 0) == 0x101715b3
            config(0x10)
            request(f"outl 0xcfc {bar:#x}")
            config(4)
            request("outw 0xcfc 0x6")
            assert load(bar + 4, 4) == bytes.fromhex("00050000")
            store(bar + 0x14, struct.pack(">I", queue))
            assert load(bar + 0x14, 4) == struct.pack(">I", queue | 0x56)
            assert submit(0x107)[0] == 4
            assert submit(0x104, size=12)[0] == 0
            assert submit(0x10a, size=16)[0] == 3
            assert submit(0x10a, size=112)[0] == 0
            assert load(mailbox + 92, 4) == bytes.fromhex("00000002")
            assert submit(0x10b, arg16=1)[0] == 0
            assert submit(0x10a, size=112)[10:12] == bytes.fromhex("0001")
            assert submit(0x107, slot=31) == bytes(16)
            store(mailbox + 4096, bytes([0x80]) + bytes(15))
            assert submit(0x805, size=32, reg=0x7004)[0] == 0
            store(mailbox, bytes(16))
            assert submit(0x805, size=32, reg=0x7004, read=True)[0] == 0
            assert load(mailbox, 16) == bytes([0x80]) + bytes(15)
            assert submit(0x805, size=32, reg=0xffff)[0] == 3
            # Discontiguous PRM mailbox chain, with a sentinel in each block.
            blocks = [mailbox + i * 8192 for i in range(8)]
            for i, block in enumerate(blocks):
                store(block, b"\xa5" * 512)
                link = blocks[i + 1] if i + 1 < len(blocks) else 0
                store(block + 560, struct.pack(">Q", link))
            assert submit(0x100, size=4112)[0] == 0
            profile = bytearray(4096)
            profile[16] = 10
            profile[17] = 10
            profile[19] = 5
            profile[21] = 5
            profile[25] = 12
            profile[27] = 5
            profile[29] = 13
            profile[47] = 1
            profile[56] = 20
            profile[71] = 8
            profile[75] = 12
            profile[77] = 8
            profile[82] = 2
            profile[86] = 2
            profile[101] = 5
            profile[103] = 5
            profile[0xe0 // 8] = 13
            profile[0xf8 // 8] = 4
            profile[0x1a0 // 8] = 0x80
            profile[0x1b8 // 8] = 1
            assert b"".join(load(b, 512) for b in blocks) == profile
            assert submit(0x100, size=4112, opmod=1)[0] == 0
            assert submit(0x100, size=4112, opmod=2)[0] == 3
            assert submit(0x109, inlen=4112, inbox=mailbox)[0] == 0
            store(blocks[-1] + 511, b"\x01")
            assert submit(0x109, inlen=4112, inbox=mailbox)[0] == 3
            store(blocks[0] + 560, struct.pack(">Q", blocks[0]))
            assert submit(0x100, size=4112)[0] == 3
            assert submit(0x101, size=272)[0] == 4
            store(mailbox + 4096, bytes(16))
            assert submit(0x102, inlen=32, inbox=mailbox + 4096)[0] == 0
            assert submit(0x102, inlen=32, inbox=mailbox + 4096)[0] == 4
            assert submit(0x101, size=272)[0] == 0
            assert load(mailbox + 240, 16) == b"CX5LAB0000000001"
            # Local SMP GETs preserve transaction IDs and report link down.
            inbox = mailbox + 4096

            def mad_get(attr, mod=0, header=0x01010101):
                packet = bytearray(256)
                struct.pack_into(">I4xQH2xI", packet, 0, header,
                                 0x11223344, attr, mod)
                store(inbox, packet)
                return submit(0x50d, arg16=1, inlen=272, inbox=inbox,
                              size=272, opmod=3)[0]

            assert mad_get(0x11) == 0
            assert load(mailbox + 3, 1) == b"\x81"
            assert load(mailbox + 8, 8) == struct.pack(">Q", 0x11223344)
            node = load(mailbox + 76, 8)
            port = load(mailbox + 84, 8)
            assert node != port and node != bytes(8) and port != bytes(8)
            assert mad_get(0x14) == 0
            assert load(mailbox + 64, 8) == port
            assert mad_get(0x15, 1) == 0
            assert load(mailbox + 96, 1)[0] & 15 == 1
            assert mad_get(0x16) == 0
            assert load(mailbox + 64, 2) == b"\xff\xff"
            assert mad_get(1, header=0x01040101) == 0
            assert load(mailbox + 64, 2) == b"\x01\x01"
            assert mad_get(0x15, 2) == 3
            assert mad_get(0x11, header=0x01010102) == 3
            assert mad_get(0x99) == 3

            def create(op):
                response = submit(op, inlen=280, inbox=inbox)
                assert response[0] == 0
                return int.from_bytes(response[8:12], "big")

            store(inbox, bytes(264))
            xrc, rmp = create(0x705), create(0x90c)
            assert xrc != rmp
            assert submit(0x706, arg16=rmp)[0] == 3
            assert submit(0x706, arg16=xrc)[0] == 0
            assert submit(0x90e, arg16=rmp)[0] == 0
            keys = [create(0x200) for _ in range(65)]
            assert len(set(keys)) == 65
            for key in keys:
                assert submit(0x202, arg16=key)[0] == 0
            assert submit(0x202, arg16=keys[0])[0] == 3
            qp = create(0x500)
            assert submit(0x504, arg16=qp, inlen=272, inbox=inbox)[0] == 4
            for op in (0x502, 0x503, 0x504):
                assert submit(op, arg16=qp, inlen=272, inbox=inbox)[0] == 0
            assert submit(0x50a, arg16=qp)[0] == 0
            assert submit(0x501, arg16=qp)[0] == 0
            assert submit(0x50a, arg16=qp)[0] == 3
            pages = [int.from_bytes(submit(0x802)[8:12], "big")
                     for _ in range(32)]
            assert pages == list(range(16, 48))
            assert submit(0x802)[0] == 0xf
            assert submit(0x803, arg16=20)[0] == 0
            assert submit(0x803, arg16=20)[0] == 3
            assert int.from_bytes(submit(0x802)[8:12], "big") == 20
            # Direct MSI-X vector 2 to a RAM sentinel instead of the APIC.
            table, target = 0xe0200000, 0x180000
            config(0x20)
            request(f"outl 0xcfc {table:#x}")
            config(0x34)
            cap = int(request("inb 0xcfc"), 0)
            seen = set()
            while cap:
                assert cap not in seen
                seen.add(cap)
                config(cap)
                if int(request("inb 0xcfc"), 0) == 0x11:
                    break
                cap = int(request("inb 0xcfd"), 0)
            assert cap
            request("outw 0xcfe 0x8000")
            store(table + 32, struct.pack("<QII", target, 0x55aa, 0))
            ring = 0x200000
            arm = bar + 16 * 4096 + 0x40
            ctx = bytearray(264)
            struct.pack_into(">I", ctx, 12, (1 << 24) | 16)
            struct.pack_into(">I", ctx, 20, 2)
            struct.pack_into(">Q", ctx, 72, 1 << 10)
            store(mailbox, ctx)
            assert submit(0x301, inlen=280, inbox=mailbox)[0] == 3
            store(mailbox + 256, struct.pack(">Q", ring))
            store(ring, bytes([0xff]) * 128)
            assert submit(0x301, inlen=280, inbox=mailbox) == bytes(16)
            assert load(ring, 1) == b"\xff"
            store(arm, bytes(4))
            assert submit(0x107, slot=31) == bytes(16)
            assert load(ring + 1, 1) == b"\x0a"
            assert load(ring + 32, 4) == struct.pack(">I", 1 << 31)
            assert load(ring + 63, 1) == bytes(1)
            assert load(target, 4) == struct.pack("<I", 0x55aa)
            store(target, bytes(4))
            assert submit(0x803, arg16=16)[0] == 4
            assert load(ring + 96, 4) == struct.pack(">I", 1)
            assert load(target, 4) == bytes(4)
            store(arm + 8, struct.pack(">I", 1))
            assert load(target, 4) == bytes(4)
            store(arm, struct.pack(">I", 1))
            assert load(target, 4) == struct.pack("<I", 0x55aa)
            assert submit(0x107, slot=3) == bytes(16)
            assert load(ring + 63, 1) == b"\x01"
            assert submit(0x302) == bytes(16)
            assert submit(0x302)[0] == 3
            # Cross a non-contiguous page boundary and reject a CI beyond PI.
            store(mailbox + 12, struct.pack(">I", (7 << 24) | 16))
            store(mailbox + 264, struct.pack(">Q", ring + 8192))
            assert submit(0x301, inlen=288, inbox=mailbox) == bytes(16)
            for _ in range(64):
                assert submit(0x107) == bytes(16)
            assert submit(0x107, slot=7) == bytes(16)
            assert load(ring + 8192 + 32, 4) == struct.pack(">I", 128)
            store(target, bytes(4))
            store(arm, struct.pack(">I", 66))
            assert load(target, 4) == bytes(4)
            store(arm, struct.pack(">I", 64))
            assert load(target, 4) == struct.pack("<I", 0x55aa)
            assert submit(0x302) == bytes(16)
            # Expose q35 ECAM and the PF's extended SR-IOV capability.
            request("outl 0xcf8 0x80000060")
            request("outl 0xcfc 0xb0000001")
            pf = 0xb0000000 + (0x20 << 12)
            sriov = pf + 0x100
            assert load(sriov, 2) == struct.pack("<H", 0x10)
            assert load(sriov + 0xe, 2) == struct.pack("<H", 2)
            assert load(sriov + 0x1a, 2) == struct.pack("<H", 0x1018)
            assert submit(0x104, arg16=3)[0] == 3
            assert submit(0x104, arg16=1)[0] == 0
            assert submit(0x104, arg16=1)[0] == 4
            vf_bar = 0xe1000000
            store(sriov + 0x24, struct.pack("<I", vf_bar))
            store(sriov + 0x34, struct.pack("<I", 0xe2000000))
            store(sriov + 0x10, struct.pack("<H", 2))
            store(sriov + 8, struct.pack("<H", 9))
            for i in range(2):
                store(pf + (i + 1) * 4096 + 4, struct.pack("<H", 6))
                addr = vf_bar + i * 0x100000
                assert load(addr + 4, 4) == bytes.fromhex("00050000")
                store(addr + 0x14, struct.pack(">I", 0x400000 + i * 4096))

            def vf_submit(i, op, **kwargs):
                return submit(op, base=vf_bar + i * 0x100000,
                              cmdq=0x400000 + i * 4096, **kwargs)[0]

            assert vf_submit(0, 0x104) == 0
            assert vf_submit(0, 0x104, arg16=2) == 3
            assert vf_submit(1, 0x104) == 4
            assert submit(0x104, arg16=2)[0] == 0
            assert vf_submit(1, 0x104) == 0
            ctx = bytearray(512)
            ctx[3], ctx[34] = 7, 2
            struct.pack_into(">QQ", ctx, 48, 0x1234, 0x5678)
            store(mailbox, ctx)
            assert submit(0x763, inlen=528, inbox=mailbox,
                          arg16=1, other=True)[0] == 0
            assert submit(0x762, size=528, arg16=1, other=True)[0] == 0
            assert load(mailbox + 34, 1)[0] & 15 == 2
            assert load(mailbox + 48, 16) == ctx[48:64]
            # FLR resets only VF0's command queue and function state.
            store(pf + 4096 + 0x88, struct.pack("<H", 0x8000))
            store(pf + 4096 + 4, struct.pack("<H", 6))
            assert load(vf_bar + 0x14, 4) == struct.pack(">I", 0x56)
            assert vf_submit(1, 0x107) == 0
            assert submit(0x107)[0] == 0
            store(vf_bar + 0x14, struct.pack(">I", 0x400000))
            assert vf_submit(0, 0x104) == 0
            store(mailbox + 4096, bytes(16))
            for i in range(2):
                assert vf_submit(i, 0x102, inlen=32, inbox=mailbox + 4096) == 0
                assert vf_submit(i, 0x762, size=528) == 0
                identity = load(mailbox + 48, 16)
                assert identity != bytes(16)
                assert (identity == ctx[48:64]) == (i == 0)
                packet = bytearray(256)
                struct.pack_into(">I12xH", packet, 0, 0x01010101, 0x11)
                store(inbox, packet)
                assert vf_submit(i, 0x50d, arg16=1, opmod=3, size=272,
                                 inlen=272, inbox=inbox) == 0
                assert load(mailbox + 76, 16) == identity[8:] + identity[:8]
                store(inbox, bytes(256))
            assert vf_submit(1, 0x763, inlen=528, inbox=mailbox,
                             arg16=1, other=True) == 3
            store(sriov + 8, bytes(2))
            assert load(vf_bar + 4, 4) != bytes.fromhex("00050000")
            assert submit(0x105, arg16=1)[0] == 0
            assert submit(0x105, arg16=2)[0] == 0
            assert submit(0x105, size=12)[0] == 4
            assert submit(0x103)[0] == 0
            assert submit(0xffff)[0] == 2
            assert submit(0x105, size=12)[0] == 0
            assert submit(0x104, size=12)[0] == 0
        finally:
            proc.terminate()
    print("PASS: polling, chained capabilities, HCA lifecycle, PSID, "
          "UAR, EQ DMA, rearm, MSI-X, SR-IOV VF FLR, MADs and QPs")


if __name__ == "__main__":
    check(sys.argv[1])
