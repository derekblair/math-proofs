#!/usr/bin/env python3
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess,sys
from bounded_checks import cases
from gamma_dp import rejecting_masks
p=Path(sys.argv[1])
src=(Path(__file__).resolve().parent/'leaf-batch20.cpp').read_text()
assert src.count('Calc C(E,m,false)')==1
with TemporaryDirectory(prefix='gamma20-') as name:
    T=Path(name); cpp=T/'gamma-only.cpp'; raw=T/'shape.txt'; exe=T/'only'
    cpp.write_text(src.replace('Calc C(E,m,false)','Calc C(E,m,true)'))
    for n,label,M,E in cases(p):
        D=[0]*n
        for u,v in E:D[u]+=1;D[v]+=1
        L=D.count(1)
        subprocess.run(['g++','-O3','-std=c++17',f'-DLEAF_COUNT={L}',str(cpp),'-o',str(exe)],check=True)
        raw.write_text(' '.join(str(v) for e in E for v in e)+'\n')
        t=monotonic()
        r=subprocess.run([str(exe),str(raw),str(M)],check=True,text=True,capture_output=True)
        dt=monotonic()-t
        c=list(map(lambda z:int(z.split()[1]),r.stdout.splitlines()))
        z=sorted(rejecting_masks(E,M))
        assert sorted(c)==z and len(set(c))==len(z)
        assert any(q.split()[-2:]==['0',str(len(z))] for q in r.stderr.splitlines() if q.startswith('COMPLETE '))
        print(label,len(z),'exact production-order gamma-only masks match',f'{dt:.6f}s cxx runtime',flush=True)
