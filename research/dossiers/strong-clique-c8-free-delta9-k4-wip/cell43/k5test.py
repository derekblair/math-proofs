# k5test.py: does gen43_compare close the e=10, |W|=5 (Q = K5) (4,3) vectors? (k4d9 B1 (4,3) link; native)
import itertools, contextlib, io
SRC='/workspace/research/STRC6/k4d9/exp01/sweep43_r6.py'
code=open(SRC).read(); code=code[:code.index('# === exp01 (native): full (4,3) sweep')]
g={'__name__':'k5test'}
with contextlib.redirect_stdout(io.StringIO()): exec(compile(code,SRC,'exec'),g)
K5=list(itertools.combinations(range(5),2))
for e in [10]:
    seen=set()
    for name,q,cq,shape,gi,F,m in g['all_orbits_43'][e]:
        if (gi,m) in seen: continue
        seen.add((gi,m)); print(gi,sorted(F),m, g['gen43_compare'](F,m,5,K5,early_r2=True,node_limit=3000000))
