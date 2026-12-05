from pathlib import Path
from subprocess import run,PIPE
from tempfile import TemporaryDirectory
import os
P=Path(__file__).resolve().parent
with TemporaryDirectory() as tmp:
    E={}
    for name in ('affine-shapes-up-to24','inverse-ternary-zero'):
        E[name]=str(Path(tmp)/name)
        run(['c++','-O3',*os.environ.get('CXXFLAGS','').split(),'-std=c++20',
             str(P/f'rank-six-144-{name}.cpp'),'-o',E[name]],check=True)
    signs=['7 0\n'] # The sole three-point affine type.
    for r in range(3,7):
        B={sum(1<<x for x in (0,*[1<<j for j in range(r)]))}
        for j in range(r+1,min(15,1<<r)+1):
            if j>r+1:
                A={s|1<<x for s in B for x in range(1<<r) if not s>>x&1}
                V=run([E['affine-shapes-up-to24'],str(1<<r)],input=''.join(f'{s} 0\n' for s in sorted(A)),
                      text=True,stdout=PIPE,check=True).stdout
                B={int(l.split()[0]) for l in V.splitlines()}
            if j%3==0:signs.extend(f'{s} 0\n' for s in sorted(B))
    v=run([E['inverse-ternary-zero'],'24'],input=''.join(signs),text=True,stdout=PIPE,stderr=PIPE,check=True)
    assert not v.stdout
    assert v.stderr.strip()=='signed 172386 weight 116 quadratic 106 bent 0 cap 0 means 0'
    print(v.stderr.strip())
