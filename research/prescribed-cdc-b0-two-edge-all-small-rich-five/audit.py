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
GZ_SHA = '01e742ad889da78ba065dac0dcf840b8e3f86f854a28b03c7a9bd372dfbd671d'
BIN_SHA = '7c369f3660d172acb6efc612d78fd94b9e1ae90db865f987bc21a46216896ba1'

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
    assert len(fragments)==1
    raw=b85decode(b''.join(b''.join(f.read_bytes().split())for f in fragments))
    assert sha256(raw).hexdigest()==GZ_SHA
    plain=decompress(raw)
    assert len(plain)==557*32 and sha256(plain).hexdigest()==BIN_SHA
    out=[int.from_bytes(plain[i:i+32],'little') for i in range(0,len(plain),32)]
    assert out==sorted(set(out)) and all(isV(f) and f.bit_count()<=89 for f in out)
    return out

def derive(profile_file):
    data=Path(profile_file).read_bytes()
    assert sha256(data).hexdigest()==PROFILE_SHA
    rows=data.splitlines();assert len(rows)==51807
    catalogue=[join(int(x,16)for x in line.split()[:4])for line in rows]
    allv=[f for f in catalogue if isV(f)]
    assert len(allv)==9188
    h_only=[f for f in catalogue if f&H[15]==H[15] and not any(f&h==h for h in H[:15]) and not any(f&v==v for v in V)]
    assert not h_only
    print('predecessor contains zero first births with H-allones as sole complete line')
    out=sorted(f for f in allv if f.bit_count()<=89)
    assert len(out)==557 and len(set(out))==557
    plain=b''.join(f.to_bytes(32,'little')for f in out)
    assert sha256(plain).hexdigest()==BIN_SHA
    return out

def verify(log,birth,case):
    ts=[]
    for line in Path(log).read_text().splitlines():
        if not line.startswith('TARGET '):continue
        _, w, *q=line.split()
        assert len(q)==4
        ts.append((int(w),join(int(x,16)for x in q)))
    expected={'33':(14,4,0),'asym':(2,1,0),'24':(95,21,6)}[case]
    assert (len(ts),len(set(ts)))==expected[:2]
    hor=0
    for size,raw in sorted(set(ts)):
        packed=[lut(x) for x in bits(raw)]
        target=sum(1<<q for q,_ in packed)
        assert target.bit_count()==size and size<=89
        assert all(target>>(16*(q//16)+(q%16 ^ q//16))&1 for q in bits(target))
        hs=[i for i,h in enumerate(H) if target&h==h]
        targets=set()
        for perm in permutations(range(5)):
            new=0
            for _,c in packed:new|=1<<from_load(tuple(c[i]for i in perm))
            targets.add(new)
        if hs:
            assert hs==[15] and not any(target&v==v for v in V)
            hor+=1
            def L(x):return (x%16)*16 + x//16
            # Inverse of one exact mono graft through L(carried)+R(mono).
            targets={sum(1<<L(x^(17*m))for x in bits(t))
                for t in targets for m in (0,1,2,4,8)}
        nh=sum(1 for f in birth if any(f & ~t==0 for t in targets))
        assert nh==0
        print('target',case,size,'H-only one-mono inverse' if hs else 'V-only',
              'permuted targets',len(targets),'fitting canonical V births',nh)
    assert hor==expected[2]
    print('case',case,'all distinct targets',expected[1],'H-only',hor,'zero fitting V births')

parser=argparse.ArgumentParser()
parser.add_argument('--profiles')
parser.add_argument('--targets')
parser.add_argument('--case', choices=['33','asym','24'], default='33')
a=parser.parse_args()
birth=decode()
print('V-only selected projection',len(birth),BIN_SHA)
if a.profiles:
    assert derive(a.profiles)==birth
    print('Independent re-derivation from 51807 profiles matches every projected byte')
if a.targets:verify(a.targets,birth,a.case)
