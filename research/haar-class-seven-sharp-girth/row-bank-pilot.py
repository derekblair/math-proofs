"""Generate untrusted data for the first n existing Haar319 owner checks.

Use the original 32 MiB little-endian certificate from rowowner.cpp.
Only banks touched by the requested pilot are embedded. This is not a
full certificate or a proof about omitted bank values.
"""
import argparse
import mmap, struct
from pathlib import Path

P=251
PS=18446744073709551557
C,D,E=6364136223846793005,1442695040888963407,123456789
M=3*2**21
B=2**21
WIDTH=256
WEIGHTS=(3,5,11,17,37,67,101)

def endpoint(i):
    prev=i//(2**21)
    ports=[prev]
    for k in range(20,-1,-1):
        prev=(prev+1+((i>>k)&1))%3
        ports.append(prev)
    r=[1]+[0]*7
    for j,p in enumerate(ports):
        if p==0: continue
        weights=(1,)*7 if p==1 else WEIGHTS
        plus=j%2==0
        for t in (range(7,0,-1) if plus else range(1,8)):
            r[t]=(r[t]+(1 if plus else -1)*weights[t-1]*r[t-1])%P
    key=0
    for z in r[1:]:
        key=P*key+z
    return key

def tree(pairs, default=0):
    if not pairs:
        return str(default)
    m=len(pairs)//2
    i,value=pairs[m]
    return f"(if b < {i} then {tree(pairs[:m],default)} else if b = {i} then 0x{value:x} else {tree(pairs[m+1:],default)})"

def main():
    p=argparse.ArgumentParser()
    p.add_argument('certificate',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--count',type=int,default=128)
    a=p.parse_args()
    assert 0<=a.start<M and 0<a.count<=M-a.start
    shift_banks=set()
    slot_banks=set()
    with a.certificate.open('rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as mm:
        assert len(mm)==4*(B+M)
        def get(i):return struct.unpack_from('<I',mm,4*i)[0]
        for i in range(a.start,a.start+a.count):
            key=endpoint(i)
            b=(key*C+E)%PS%B
            d=get(b)
            z=d-100000 if d>=100000 else (key*(C+D*d)+E)%PS%M
            assert get(B+z)==i
            shift_banks.add(b//WIDTH)
            slot_banks.add(z//WIDTH)
        def packed(offset,b):
            lo=4*(offset+b*WIDTH)
            return int.from_bytes(mm[lo:lo+4*WIDTH],'little')
        parts=[]
        for name,base,bs in (('pilotShiftBank',0,shift_banks),('pilotSlotBank',B,slot_banks)):
            parts.append(f"def {name} (b : Nat) : Nat :=\n  {tree([(b,packed(base,b)) for b in sorted(bs)])}\n")
    code="""import Haar319RowPilot
namespace Haar319Row
set_option maxRecDepth 80000
set_option maxHeartbeats 0
"""+"\n".join(parts)+f"""
def bankLookup (bank : Nat → Nat) (i : Nat) : Nat :=
  (bank (i / {WIDTH}) >>> (32 * (i % {WIDTH}))) % 4294967296

theorem bank_pilot :
    check (bankLookup pilotShiftBank) (bankLookup pilotSlotBank)
      (List.range' {a.start} {a.count}) = true := by decide +kernel

#print axioms bank_pilot
end Haar319Row
"""
    a.out.write_text(code)
    print(f"covered={a.count} shift_banks={len(shift_banks)} slot_banks={len(slot_banks)} bytes={len(code.encode())}")

if __name__=='__main__':main()
