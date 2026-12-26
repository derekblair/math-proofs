from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory
from itertools import product
from collections import Counter
P=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    E={}
    for f in ('forms','root','r4-orbit','r4-prefix'):
        E[f]=str(Path(td)/f)
        run(['c++','-O3','-std=c++20',str(P/f'rank-six-t12-{f}.cpp'),'-o',E[f]],check=True)
    D={}
    for line in check_output([E['forms']],text=True).splitlines():
        w,r,m,*small=line.split()
        if small:D[int(w[2:]),int(r[2:])]=tuple(int(y.split(':')[0]) for y in small)
    assert D=={(6,3):(24,),(6,4):(24,),(4,3):(8,),(4,4):(20,),
               (3,4):(24,),(2,4):(16,),(2,5):(22,),(1,4):(20,),(1,5):(20,),
               (0,4):(12,24),(0,5):(12,18,24),(0,6):(21,24)}
    banks=[check_output([E['root'],'6',r],text=True).splitlines() for r in ('3','4')]
    assert [len(v) for v in banks]==[21,0]
    for s in banks[0]:
        Y=list(map(int,s.split()))
        assert Counter(Y)=={-12:12,-8:32,-4:12,4:8}
        assert any(all(Y[8*x+i]==-8 for x in range(8) if (x&a).bit_count()%2==p for i in range(8))
                   for a,p in product(range(1,8),range(2)))
    print('six flips excluded on all 21 roots; five flips exceed ternary support budget')
    for w,count,tests in [('3',12,[('0','96')]),('4',3,[('0','96'),('4','94')])]:
        axes=check_output([E['r4-orbit'],w,'4'],text=True)
        assert len(axes.splitlines())==count
        for b,n in tests:
            s=run([E['r4-prefix'],b,n],input=axes,text=True,capture_output=True,check=True).stdout.splitlines()
            assert s==[f'root {j} joined 0' for j in range(1,count+1)]+[f'joined 0/{count}']
            print(w,b,n,s[-1])
