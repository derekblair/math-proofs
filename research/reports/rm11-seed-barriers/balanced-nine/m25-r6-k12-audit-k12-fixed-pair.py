"""Differential against literal 128-frequency checks on restricted support pools."""
from itertools import combinations
from pathlib import Path
from random import Random
from subprocess import run
from sys import argv
import os
import numpy as np

base, atlas, prior, exe, target=map(Path,argv[1:])
target.mkdir(exist_ok=True)
payload=base.read_bytes()
_,*v=payload.decode().split()
F=np.array(list(map(int,v[:64]))*2,dtype=np.int64)
A=np.array(list(map(int,v[64:]))+[0]*64,dtype=np.int64)
C=np.array([[1-2*((x&y).bit_count()%2) for y in range(128)] for x in range(128)],dtype=np.int64)
assert np.array_equal(F@C,A)
pairs=list(combinations(range(7),2))
mon=[0,*(1<<i for i in range(7)),*((1<<i)|(1<<j) for i,j in pairs)]
E=np.array([[int((x&m)==m) for m in mon] for x in range(128)],dtype=np.int64)
palette=np.array([6,-2,-10,-18],dtype=np.int64)
atlas={a:((x,s),(y,t)) for a,x,s,y,t,_ in (map(int,l.split()) for l in atlas.read_text().splitlines())}
seeds={}
for l in prior.read_text().splitlines():
    a=l.split()
    if a[0]!='pin': continue
    z=tuple((int(x),int(s)) for x,s in (t.split(':') for t in a[4:]))
    key=tuple((x,s) for x,s in z if not F[x])
    seeds.setdefault(key,z)
for case in (1,11,14):
    fixed=atlas[case]
    seed=seeds[fixed]
    slots=[x for x,s in seed if F[x]]
    pool=set(slots)|set(Random(case).sample([i for i in range(128) if F[i] and i not in slots],6))
    assert len(pool)==16
    cands=list(combinations(sorted(pool),10))
    expected=set()
    for at in range(0,len(cands),256):
        B=cands[at:at+256]
        X=np.zeros((len(B),128),dtype=np.int64)
        for i, mv in enumerate(B):
            X[i,list(mv)]=F[list(mv)]
            for x,s in fixed:X[i,x]=s
        D=A[None,:]-3*(X@C)
        pos=np.isin(D,palette);neg=np.isin(D,-palette)
        keep=np.flatnonzero(np.all(pos^neg,axis=1))
        if not len(keep):continue
        sig=pos[keep].astype(np.int64)-neg[keep].astype(np.int64)
        Q=neg[keep].astype(np.int64)
        const=Q[:,[0]];L=Q[:,mon[1:8]]^const
        M=np.stack([Q[:,(1<<i)|(1<<j)]^Q[:,1<<i]^Q[:,1<<j]^Q[:,0] for i,j in pairs],axis=1)
        poly=np.all((np.hstack((const,L,M))@E.T)%2==Q,axis=1)
        S=sig@C
        for i,b in enumerate(keep):
            src=X[b];s=S[i]
            if not poly[i] or not np.all((src==0)|(s==0)|(s==16*src)):continue
            h=int(s[0]==0)
            zz=[z for z in range(1,128) if np.array_equal(np.abs(s),16*(C[z]==1-2*h))]
            if not zz:continue
            assert len(zz)==1
            z=zz[0]
            cap=int(np.sum((s==0)&(F==0))-np.sum((s==0)&(F!=0)&(src!=0)))
            if cap<14:continue
            expected.add(tuple([z,h,*((int(x),int(src[x])) for x in np.flatnonzero(src))]))
    env=os.environ.copy()
    env.pop('CANONICAL_SHEAR',None)
    env.update({k:'1' for k in 'PHASE_PREFIX ORBIT_MASKS PHASE_TABLE RIGHT_START_GATE RIGHT_XOR_GATE PACKED_FULL LEFT_XOR_GATE RIGHT_EXACT_QUOTA'.split()})
    env['AUDIT_MOVABLE_POOL']=''.join('1' if i in pool else '0' for i in range(128))
    inp=payload+b'\n'+(' '.join(f'{x} {s}' for x,s in fixed)+'\n').encode()
    got=run([str(exe.resolve()),'6','12','18','0','1','1'],env=env,input=inp,capture_output=True,check=True)
    raw=got.stdout.decode().splitlines()
    assert raw[-1].startswith('terminal ')
    actual=[tuple([int(l[2]),int(l[3]),*(tuple(map(int,p.split(':'))) for p in l[4:])])
            for t in raw[:-1] if (l:=t.split())[0]=='pin']
    assert expected==set(actual) and len(expected)==len(actual) and expected
    (target/f'case-{case}.log').write_bytes(got.stdout)
    print(f'fixed zero pair {case}: {len(cands)} independently enumerated; {len(actual)} matching pins')
