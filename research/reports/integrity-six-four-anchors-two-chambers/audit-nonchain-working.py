#!/usr/bin/env python3
"""Reconcile terminal two-chamber and fallback records, never an unfinished stream."""
import hashlib,gzip,re,subprocess,sys
from pathlib import Path
from itertools import zip_longest
from functools import lru_cache

def count(P,extra=None):
    P=list(P)
    if extra is not None:
        a,b=extra
        P[b]|=1<<a
    @lru_cache(None)
    def go(S):
        if not S:return 1
        return sum(go(S^(1<<j)) for j,u in enumerate(P) if S>>j&1 and not u&S)
    return go((1<<len(P))-1)

def digest(f):
    H=hashlib.sha256()
    for b in iter(lambda:f.read(1<<20),b''):H.update(b)
    return H.hexdigest()

for P in map(Path,sys.argv[1:]):
    f=str(P.with_suffix(''))
    q=Path(f+'.ok')
    if q.exists():continue
    status=P.read_text()
    assert len(re.findall(r'^exit ',status,re.M))==1
    assert re.search(r'^exit 0 ',status,re.M)
    logs=Path(f+'.census').read_text().splitlines()
    r=re.fullmatch(r'edges (\d+) calls (\d+) capped 0 rejected (\d+) at least two residual pairs (\d+) and n>=8 (\d+) balanced (\d+) opposite (\d+) fallback (\d+) samples (\d+)',logs[-2])
    E,C,J,A,T,B,O,F,K=map(int,r.groups())
    assert T==A==B+O+F and sum(int(t.split(':')[1]) for t in logs[-1].split())==C
    ch=0
    for line in logs[:-2]:
        n,k,a,b,x,y,*P0=map(int,line.split()[1:])
        assert line.startswith('sample ') and len(P0)==n
        assert x==(1<<k)*count(P0,(a,b)) and y==(1<<k)*count(P0,(b,a))
        ch+=1
    assert ch==K
    z=re.fullmatch(r'rows (\d+) balance (\d+) chains 0 comparisons (\d+)\n?',Path(f+'.literal').read_text())
    r,w,comparisons=map(int,z.groups())
    assert r==w==F
    h1=hashlib.sha256();h2=hashlib.sha256();witnesses=0;rows=0
    with open(f+'.inputs','rb') as I,open(f+'.witnesses','rb') as W:
        for i,(a,b) in enumerate(zip_longest(I,W)):
            assert a is not None and b is not None and a.endswith(b'\n') and b.endswith(b'\n')
            h1.update(a);h2.update(b);rows+=1
            assert a.split(b' ',3)[:3]==b.split(b' ',3)[:3]
            if (i+1)%max(1,F//60)==0:
                A0=list(map(int,a.split()))[3:]
                n,u,v,t,c=map(int,b.split()[3:])
                assert len(A0)==n and 0<=u<v<n and t<=3*c<=2*t
                assert count(A0)==t and count(A0,(u,v))==c
                witnesses+=1
    assert rows==F
    summary=f'calls {C} candidates {T} balance {B} opposite {O} fallback {F} chamber samples {ch} literal samples {witnesses}'
    q.write_text(summary+'\n'+h1.hexdigest()+'  '+f+'.inputs\n'+h2.hexdigest()+'  '+f+'.witnesses\n')
    print(f,summary,flush=True)
    for ext,h in (('.inputs',h1.hexdigest()),('.witnesses',h2.hexdigest())):
        p=Path(f+ext)
        if p.stat().st_size<=8*(1<<20):continue
        stage=Path(str(p)+'.gz.stage'); assert not stage.exists()
        gzipfile=Path(str(p)+'.gz'); assert not gzipfile.exists()
        with stage.open('xb') as out:
            subprocess.run(['gzip','-n','-1','-c',str(p)],stdout=out,check=True)
        with gzip.open(stage,'rb') as I:assert digest(I)==h
        stage.rename(gzipfile)
        old=p.stat().st_size;p.unlink()
        print('archived',f+ext,old-gzipfile.stat().st_size,'bytes recovered',flush=True)
