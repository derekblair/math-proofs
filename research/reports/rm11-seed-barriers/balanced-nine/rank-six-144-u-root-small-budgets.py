from itertools import combinations
from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import os
P=Path(__file__).resolve().parent
with TemporaryDirectory() as D:
    E={}
    for name in ('144-affine-shapes-point','144-u-root-small-budgets'):
        exe=E[name]=str(Path(D)/name)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-{name}.cpp'),'-o',exe],check=True)
    for z,num,cost in [(2,1,48),(4,2,14),(6,4,14),(8,11,4),(10,29,8)]:
        shapes=[]
        for r in range((z-1).bit_length(),min(z-1,6)+1):
            b={0,*[1<<i for i in range(r)]}
            bank=''.join(f'{sum(1<<a for a in b.union(S))} 0\n'
                         for S in combinations(sorted(set(range(1<<r))-b),z-len(b)))
            if r>=3:
                bank=run([E['144-affine-shapes-point'],str(1<<r)],input=bank,
                         text=True,stdout=PIPE,check=True).stdout
            shapes.append(bank)
        ans=run([E['144-u-root-small-budgets'],str(z)],input=''.join(shapes),
                 text=True,stdout=PIPE,check=True).stdout.strip()
        assert ans==f'{z} normalized shapes {num} min U defect cost {cost}'
        print(ans,flush=True)
