from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    E={}
    for f in ('t10-forms',):
        E[f]=str(Path(td)/f)
        run(['c++','-O3','-std=c++20',str(P/f'rank-six-{f}.cpp'),'-o',E[f]],check=True)
    got=check_output([E['t10-forms']],text=True).splitlines()
    small={}
    for row in got:
        w,r,m,*rest=row.split()
        k=int(w[2:]),int(r[2:])
        if rest:small[k]=tuple(int(x.split(':')[0]) for x in rest)
    assert small=={(4,3):(24,),(4,4):(24,),(2,3):(8,),(2,4):(20,),(2,5):(26,),
                   (1,4):(24,),(0,4):(16,),(0,5):(22,)},small
    print("Verified support restrictions",small)
