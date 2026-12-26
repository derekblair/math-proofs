from collections import Counter
from itertools import product
from pathlib import Path
from subprocess import run,check_output
from tempfile import TemporaryDirectory

root=Path(__file__).resolve().parent
with TemporaryDirectory() as td:
    exe={}
    for s in ('t10-r4-orbit','t10-r4-prefix','t10-root'):
        exe[s]=str(Path(td)/s)
        run(['c++','-O3','-std=c++20',str(root/f'rank-six-{s}.cpp'),'-o',exe[s]],check=True)
    for w,weight,n in [('1','98',4),('4','92',1),('2','98',5),('0','104',1)]:
        Y=check_output([exe['t10-r4-orbit'],w,'4'],text=True)
        assert len(Y.splitlines())==n
        z=run([exe['t10-r4-prefix'],weight],input=Y,text=True,capture_output=True,check=True).stdout.splitlines()
        assert z==[f'root {k} joined 0' for k in range(1,n+1)]+[f'joined 0/{n}']
        print(w,'rank four:',z[-1])
    Y=check_output([exe['t10-root'],'4','3'],text=True)
    counts=Counter()
    for l in Y.splitlines():
        vals=list(map(int,l.split()))
        forms=[]
        for b,p in product(range(1,8),range(2)):
            d=Counter(y for x in range(8) if (x&b).bit_count()%2==p
                      for y in vals[8*x:8*(x+1)])
            if set(d)<={-14,-8,-2}:forms.append(tuple(sorted(d.items())))
        assert len(forms)==1
        counts[forms[0]]+=1
    assert counts=={((-8,32),):63,((-14,4),(-8,16),(-2,12)):72}
    print('4 rank three:',dict(counts),'each outside pair projection needs a ternary term')
