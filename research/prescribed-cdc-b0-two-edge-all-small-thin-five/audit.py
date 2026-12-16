#!/usr/bin/env python3
from base64 import b85decode, b85encode
from gzip import decompress
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import argparse
import re

H=tuple(sum(1<<(16*p+v) for p in range(16))for v in range(16))
V=tuple(65535<<(16*p)for p in range(16))
SHA='93e551b9961dec013617871ebb7d98cdf132e1a773df4ac742385e02d48635f3'

def join(W):
    return sum(n<<(64*i)for i,n in enumerate(W))
def bit(x):
    while x:
        b=x&-x;x^=b;yield b.bit_length()-1
def plain(f):
    p,v=divmod(f,16)
    out=tuple(((p>>i&1)<<1)|(v>>i&1)for i in range(4))
    return out+(1^out[0]^out[1]^out[2]^out[3],)
def keep(W):
    f=join(W)
    if any(f&q==q for q in H+V):return False
    present={i for f in bit(f)for i,c in enumerate(plain(f))if c}
    return len(present)==5
def derive(f):
    src=Path(f).read_bytes();assert sha256(src).hexdigest()==SHA
    lines=src.splitlines();assert len(lines)==51807
    out=[]
    for t in lines:
        x=[int(i,16)for i in t.split()]
        assert len(x)==20
        if not keep(x[:4]):continue
        out.append(b''.join(i.to_bytes(8,'little')for i in x[:4])+bytes(x[4:]))
    out=sorted(out)
    assert len(set(out))==len(out)==3257
    return b''.join(out)
def decoded():
    raw=decompress(b85decode(b''.join(b''.join(p.read_bytes().split())for p in sorted(
        (Path(__file__).parent/'data').glob('*.b85')))))
    assert len(raw)==3257*48
    assert sha256(raw).hexdigest()==Path(__file__).with_name('PROJECTED.sha256').read_text().strip()
    return raw
def text(raw):
    for i in range(0,len(raw),48):
        r=raw[i:i+48]
        x=[int.from_bytes(r[j:j+8],'little')for j in range(0,32,8)]
        assert keep(x)
        print(*(format(y,'x')for y in x+list(r[32:])))
def sig(l,r,m,x,y):
    a=[0]*8
    for k in range(6):a[(l>>k&1)+2*(r>>k&1)+4*(m>>k&1)]+=1
    return min(tuple(a[k^i^(2*j)]for k in range(8))for i in range(x+1)for j in range(y+1))
def roles(f,spec):
    x,y={'33':(1,1),'asym':(0,1),'24':(0,0)}[spec]
    L=[3,7][x]
    src=Path(f).read_text()
    pat=list(re.findall(r'^PAT (\d+) (\d+) (\d+)$',src,re.M))
    expected={sig(L,r,m,x,y)for r in range(64)if r.bit_count()==2+y for m in range(64)if m.bit_count()==5}
    actual=[sig(L,int(r),int(m),x,y)for r,m,g in pat]
    assert len(actual)==len(set(actual))==len(expected)=={'33':3,'asym':5,'24':9}[spec] and set(actual)==expected
    for r,m,n,k in re.findall(r'^AUT (\d+) (\d+) (\d+) stencils (\d+)$',src,re.M):
        r,m,n,k=map(int,(r,m,n,k))
        def ren(a,p):return sum(1<<p[i]for i in range(6)if a>>i&1)
        group=sum(ren(L,p) in ([L,63^L] if x else [L]) and ren(r,p) in ([r,63^r] if y else [r]) and ren(m,p)==m
            for p in permutations(range(6)))
        assert group==n
    print('independent occupancy:',len(actual),'geometries, stabilizers independently verified')
parser=argparse.ArgumentParser()
parser.add_argument('--profiles')
parser.add_argument('--output-binary')
parser.add_argument('--text',action='store_true')
parser.add_argument('--roles')
parser.add_argument('--case', choices=['33','asym','24'], default='33')
a=parser.parse_args()
if a.output_binary:
    assert a.profiles; Path(a.output_binary).write_bytes(derive(a.profiles))
elif a.profiles:
    assert derive(a.profiles)==decoded()
    print('precise 3257-row full-support thin projection matches every byte')
if a.text:text(decoded())
if a.roles:roles(a.roles,a.case)
