"""Bounded pilot: two proofs import the same 23-bit packed owner maps."""
import argparse, mmap, runpy, struct
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('base',type=Path)
p.add_argument('cert',type=Path)
p.add_argument('out',type=Path)
a=p.parse_args()
g=runpy.run_path(str(a.base))
M,B,PS,C,D,E=(g[x] for x in ('M','B','PS','C','D','E'))
width,bits=256,23
ranges=[(0,512),(2101248,1024)]
assert all(0 <= s < M and s % n == 0 and s//B==(s+n-1)//B for s,n in ranges)
def packed_tree(xs):
    if not xs: return '0'
    m=len(xs)//2
    k,v=xs[m]
    return f'(if b < {k} then {packed_tree(xs[:m])} else if b = {k} then 0x{v:x} else {packed_tree(xs[m+1:])})'
with a.cert.open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
    assert len(mm)==4*(B+M)
    def get(i): return struct.unpack_from('<I',mm,4*i)[0]
    banks=[set(),set()]
    for s,n in ranges:
        for i in range(s,s+n):
            k=g['endpoint'](i); sh=(k*C+E)%PS%B; d=get(sh)
            pos=d-100000 if d>=100000 else (k*(C+D*d)+E)%PS%M
            assert get(B+pos)==i
            banks[0].add(sh//width); banks[1].add(pos//width)
    for j,name in enumerate(('Shift','Slot')):
        payload=[]
        for k in sorted(banks[j]):
            v=[get((0,B)[j]+k*width+i) for i in range(width)]
            assert all(0<=x<2**bits for x in v)
            packed=sum(x<<(bits*i) for i,x in enumerate(v))
            assert all((packed>>(bits*i))%(2**bits)==x for i,x in enumerate(v))
            payload.append((k,packed))
        a.out.joinpath(f'Common{name}.lean').write_text(
            f'import Lean\nnamespace Haar319Row\nset_option maxRecDepth 80000\ndef common{name}Bank (b : Nat) : Nat :=\n  {packed_tree(payload)}\nend Haar319Row\n')
    print('union banks',list(map(len,banks)))
for j,(s,n) in enumerate(ranges):
    dep=n.bit_length()-1
    a.out.joinpath(f'CommonPilot{j}.lean').write_text(f'''import Haar319DirectTree
import CommonShift
import CommonSlot
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0
theorem common_pilot_{j} :
    let pre := (word {s}).take {22-dep}
    let state := pre.foldl directPort (true, (⟨0,0,0,0,0,0,0⟩ : Row7))
    let lookup := fun (f : Nat → Nat) (i : Nat) => (f (i/{width}) >>> ({bits}*(i%{width}))) % {2**bits}
    directTree (lookup commonShiftBank) (lookup commonSlotBank) state pre.getLast! {s//n} {dep} = true := by decide +kernel
#print axioms common_pilot_{j}
end Haar319Row
''')
