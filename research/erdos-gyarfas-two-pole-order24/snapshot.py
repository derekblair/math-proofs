#!/usr/bin/env python3
import argparse,hashlib,sys,subprocess
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument("root",type=Path)
p.add_argument("--strict",action="store_true")
p.add_argument("--bin",type=Path)
a=p.parse_args()
def sha(b):return hashlib.sha256(b).hexdigest()
manifest=(a.root/'manifest').read_bytes()
m=manifest.decode().splitlines()
magic,nn,want,N,prep=m[0].split()
assert magic=='eg-shards-v1'
n=int(nn);N=int(N)
assert len(m)==N+1
if a.bin:subprocess.run([str(a.bin.resolve()),'audit',nn,str(a.root)],check=True)
def check_witness(row):
    zz=list(map(int,row.split()))
    assert len(zz)==n+2 and zz[0]==n
    mask=zz[2:]
    assert all(0<=a<(1<<n) and not (a>>u)&1 for u,a in enumerate(mask))
    assert all(((mask[u]>>v)&1)==((mask[v]>>u)&1) for u in range(n) for v in range(n))
    assert all(a.bit_count()==2 if u<2 else a.bit_count()>=3 for u,a in enumerate(mask))
    adj=[{v for v in range(n) if (a>>v)&1} for a in mask]
    def cycle(st,u,seen,k):
        if k==0:return st in adj[u]
        return any(cycle(st,w,seen|{w},k-1) for w in adj[u]-seen if w>st)
    assert not any(cycle(st,st,{st},l-1) for l in (4,8,16) if l<=n for st in range(n))
    return [(u,v) for u in range(n) for v in adj[u] if u<v]
states=[];roots=[];found=[];known=set();dn=steps=tested=slices=started=0
for i,line in enumerate(m[1:]):
    j,s,k=line.split()
    assert int(j)==i and 0<=int(s)<=3 and k.startswith('_') and set(k[1:])<={'0','1','r'}
    assert (s,k) not in known
    assert not any((s,k[:z]) in known for z in range(1,len(k)))
    assert not any(s2==s and k2.startswith(k) for s2,k2 in known)
    known.add((s,k))
    roots.append(f'{j}:{sha((a.root/"roots"/j).read_bytes())}\n')
    cur=a.root/'cursors'/j
    if not cur.exists():continue
    data=cur.read_bytes();states.append(f'{j}:{sha(data)}\n')
    h,*rows=data.decode().splitlines()
    magic2,n2,i2,sl,st,lf,pending,hit=h.split()
    assert magic2=='eg-cursor-v1' and n2==nn and i2==j
    sl,st,lf,pending,hit=map(int,(sl,st,lf,pending,hit))
    assert hit in (0,1) and min(sl,st,lf,pending)>=0 and len(rows)==pending+hit
    started+=1;slices+=sl;steps+=st;tested+=lf
    if hit:found.append((i,check_witness(rows[0])))
    elif not pending:dn+=1
print(f'manifest_sha256={sha(manifest)} roots_digest={sha("".join(roots).encode())} cursor_digest={sha("".join(states).encode())}')
print(f'order={n} done={dn} active={started-dn-len(found)} unstarted={N-started} found={len(found)} total={N} slices={slices} nodes={steps} leaves={tested} prep={prep}')
for i,e in found: print(f'VALID DYADIC-FREE TWO-POLE in shard {i}: {e}')
if found:sys.exit(1)
if a.strict and dn!=N:sys.exit(2)
