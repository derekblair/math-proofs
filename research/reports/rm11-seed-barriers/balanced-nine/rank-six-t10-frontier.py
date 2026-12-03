from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    E={}
    for f in ('t10-forms','t10-root','t8-extra-four','t8-extra-eight'):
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
    for r,prog,target in (
         ('3','t8-extra-eight','135 69 993 417 0'),
         ('4','t8-extra-four','288 288 3168 288 288 0 0'),
    ):
        root=check_output([E['t10-root'],'4',r],text=True)
        # The slice accumulator always used budget four, larger than the
        # available two here; the reported zero therefore still excludes.
        got=run([E[prog]],input=root,text=True,capture_output=True,check=True).stdout.strip()
        assert got==target,(r,got,target)
        print(r,got)
    root=check_output([E['t10-root'],'1','4'],text=True)
    got=run([E['t8-extra-four']],input=root,text=True,capture_output=True,check=True).stdout.strip()
    assert got=='3996 3996 23004 4428 4428 432 0',got
    print('one flip',got)
