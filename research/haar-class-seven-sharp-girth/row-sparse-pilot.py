"""Bounded direct-tree pilot with individual touched cells, not dense banks.

This emits a shard-specific cache, *not* a certificate for cross-shard
injectivity. A full replay must use common data or certify globally consistent
reads. The missing slot marker M cannot equal any legal index.
"""
import argparse
import mmap
from pathlib import Path
import runpy
import struct

p = argparse.ArgumentParser()
p.add_argument("generator", type=Path, help="Original row-bank-pilot.py")
p.add_argument("certificate", type=Path)
p.add_argument("out", type=Path)
p.add_argument("--start", type=int, required=True)
p.add_argument("--count", type=int, required=True)
a = p.parse_args()
g = runpy.run_path(str(a.generator))
M, B, PS, C, D, E = (g[k] for k in ("M", "B", "PS", "C", "D", "E"))
n = a.count
assert n in (128, 256, 512, 1024, 2048) and a.start % n == 0
assert 0 <= a.start < M and a.start+n <= M
assert a.start // 2**21 == (a.start+n-1) // 2**21
shift, slots = {}, {}
with a.certificate.open("rb") as fd, mmap.mmap(fd.fileno(), 0, access=mmap.ACCESS_READ) as mm:
    assert len(mm) == 4*(B+M)
    def get(i):
        return struct.unpack_from("<I",mm,4*i)[0]
    for i in range(a.start, a.start+n):
        key = g["endpoint"](i)
        b = ((key*C+E)%PS)%B
        d = get(b)
        z = d-100000 if d>=100000 else ((key*(C+D*d)+E)%PS)%M
        owner = get(B+z)
        assert owner == i
        shift[b] = d
        slots[z] = owner

def tree(xs, default):
    if not xs:
        return str(default)
    m = len(xs)//2
    k,v = xs[m]
    return f"(if b < {k} then {tree(xs[:m],default)} else if b = {k} then {v} else {tree(xs[m+1:],default)})"

depth = n.bit_length()-1
src = f"""import Haar319DirectTree
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0
def shiftPilot (b : Nat) : Nat := {tree(sorted(shift.items()),0)}
def slotPilot (b : Nat) : Nat := {tree(sorted(slots.items()),M)}
theorem sparse_pilot :
    let pre := (word {a.start}).take {22-depth}
    let state := pre.foldl directPort (true, (⟨0,0,0,0,0,0,0⟩ : Row7))
    directTree shiftPilot slotPilot state pre.getLast! {a.start//n} {depth} = true := by decide +kernel
#print axioms sparse_pilot
end Haar319Row
"""
a.out.write_text(src)
print(f"selected={n} shift_cells={len(shift)} slot_cells={len(slots)} Lean_bytes={len(src.encode())}")
