#!/usr/bin/env python3
"""Replay the exact V-only terminal; independently derive the packed input when supplied its progenitor."""
from base64 import b85decode
from gzip import decompress, compress
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import argparse
import re
import sys

H = tuple(sum(1<<(16*p+v) for p in range(16)) for v in range(16))
V = tuple(65535<<(16*p) for p in range(16))
PROFILE_SHA = '93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3'
GZ_SHA = 'f48a0a433db645f5bfe2586e6208a362e3c123490c7889ae992317b5444b277f'
BIN_SHA = 'c28ad83fa00bcab3fea8c11442a7129fd6aa1ea27865fc6f33fa830e2969d879'

def lut(w):
    p=0;v=0;r=1
    for i in range(4):
        c=w>>(2*i)&3;p|=(c>>1)<<i;v|=(c&1)<<i;r^=c
    return p*16+v, tuple((w>>(2*i))&3 for i in range(4))+(r,)

def from_load(c):
    assert c[0]^c[1]^c[2]^c[3]^c[4]==1
    return sum(((d&1)+16*(d>>1))<<i for i,d in enumerate(c[:4]))

def bits(b):
    while b:
        u=b&-b;b^=u;yield u.bit_length()-1

def join(W):
    return sum(x<<(64*i) for i,x in enumerate(W))

def isV(f):
    return any(f&v==v for v in V) and not any(f&h==h for h in H)

def decode():
    fragments=sorted((Path(__file__).parent/'data').glob('*.b85'))
    assert len(fragments)==9
    raw=b85decode(b''.join(b''.join(f.read_bytes().split())for f in fragments))
    assert sha256(raw).hexdigest()==GZ_SHA
    plain=decompress(raw)
    assert len(plain)==9188*32 and sha256(plain).hexdigest()==BIN_SHA
    out=[int.from_bytes(plain[i:i+32],'little') for i in range(0,len(plain),32)]
    assert out==sorted(set(out)) and all(map(isV,out))
    return out

def derive(profile_file):
    data=Path(profile_file).read_bytes()
    assert sha256(data).hexdigest()==PROFILE_SHA
    rows=data.splitlines();assert len(rows)==51807
    catalogue=[join(int(x,16)for x in line.split()[:4])for line in rows]
    out=sorted(f for f in catalogue if isV(f))
    assert len(out)==9188 and len(set(out))==9188
    plain=b''.join(f.to_bytes(32,'little')for f in out)
    assert sha256(plain).hexdigest()==BIN_SHA
    return out

def verify(log,birth):
    ts=[]
    for line in Path(log).read_text().splitlines():
        if not line.startswith('TARGET '):continue
        _, w, *q=line.split()
        assert len(q)==4
        ts.append((int(w),join(int(x,16)for x in q)))
    assert len(ts)==14
    assert sorted(w for w,_ in set(ts))==[70,88,88,88]
    for size,raw in sorted(set(ts)):
        packed=[lut(x) for x in bits(raw)]
        target=sum(1<<q for q,_ in packed)
        assert target.bit_count()==size and not any(target&h==h for h in H)
        targets=set()
        for perm in permutations(range(5)):
            new=0
            for _,c in packed:new|=1<<from_load(tuple(c[i]for i in perm))
            targets.add(new)
        assert len(targets)==30
        nh=sum(1 for f in birth if any(f & ~t==0 for t in targets))
        assert nh==0
        print('target',size,'permuted targets',len(targets),'fitting canonical V births',nh)

parser=argparse.ArgumentParser()
parser.add_argument('--profiles')
parser.add_argument('--targets')
a=parser.parse_args()
birth=decode()
print('V-only selected projection',len(birth),BIN_SHA)
if a.profiles:
    assert derive(a.profiles)==birth
    print('Independent re-derivation from 51807 profiles matches every projected byte')
if a.targets:verify(a.targets,birth)
