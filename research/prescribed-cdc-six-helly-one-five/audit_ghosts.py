#!/usr/bin/env python3
"""Direct independent terminal checks on the literal one-special ghost rows."""
from pathlib import Path
import sys

PAIRS=[[]]+[[(a,b)] for a in range(5) for b in range(5) if abs(a-b)<=1]+[
    [(r,r+1),(r+1,r)] for r in range(4)]

def unpack(words):
    value=sum(word<<(64*i) for i,word in enumerate(words))
    return {z for z in range(256) if value>>z&1}

def count_axes(f):
    H=sum(all(16*p+v in f for p in range(16)) for v in range(16))
    V=sum(all(16*p+v in f for v in range(16)) for p in range(16))
    return H,V
def palette_diff(f,g):
    loc=set()
    for a in f:
        for b in g:
            p,v=divmod(a^b,16)
            loc.update(16*a+b for a,b in [(p,v),(v,p),(p^v,v),(p,p^v),(v,p^v),(p^v,p)])
    return loc

def replay(path):
    rows=[]
    for line in Path(path).read_text().splitlines():
        a,b,*h=[int(w,16) for w in line.split()]
        q=[a,b]+h
        assert len(q)==42
        f,g=unpack(q[:4]),unpack(q[4:8]);k,l=q[-2:]
        assert f.isdisjoint(g)
        Hf,Vf=count_axes(f);Hg,Vg=count_axes(g)
        assert (k,l) in [(3,0),(2,1)]
        if k==3: assert len(f)>128 and len(g)<=8 and (Hf or Vf) and not (Hg or Vg)
        else: assert len(g)>128 and len(f)<=8 and (Hg or Vg) and not (Hf or Vf)
        for x,y in zip(q[9:24],q[25:40]):
            assert any(a+c>=4 and b+d>=4 for a,b in PAIRS[x] for c,d in PAIRS[y])
        D=palette_diff(f,g)
        for pair in [x for x in range(1,16) if x.bit_count()<=2]:
            assert len({d^e for d in D for e in (0,pair,16*pair,17*pair)})==256
        rows.append((k,l,len(f),len(g),Hf,Vf,Hg,Vg))
    print('PASS literal terminal rows',len(rows),sorted(rows))

if __name__=='__main__':
    replay(sys.argv[1])
