import json, itertools, subprocess, sys, time
from model import *
cq={}
for l in open('../search/cells43.jsonl'):
    r=json.loads(l); cq[r['Q']]=r['CQ']
def qadj(CQ):
    n=max(max(e) for e in CQ)+1
    a=[0]*n
    for x,y in CQ: a[x]|=1<<y; a[y]|=1<<x
    return n,a
def vectors(F,e):
    S=setup(F,[0]*4); need=44+len(F)-e
    return [m for m in itertools.product(*[range(c+1) for c in S['cap']]) if sum(m)==need]
def run_lab(CQ,F,m,flags="111111",limit=1000000,D=10,label=None):
    S=setup(F,m,D)
    if ext43_closed(S): return 'EXT',None
    n,a=qadj(CQ)
    PO=pathok_table(S)
    uadj=[sum(1<<y for y in range(4) if S['adj'][x][y]) for x in range(4)]
    inp=[str(n)]+[str(x) for x in a]+[str(x) for x in S['cap']]+[str(x) for x in m]+[str(x) for x in uadj]
    for v in range(4):
        for u in range(4):
            for L in range(10):
                inp.append(' '.join('1' if PO[v][u][L][s] else '0' for s in range(10)))
    import os
    env=dict(os.environ,DELTA=str(D))
    if label is not None:
        out=subprocess.run(['./lab',str(limit),flags,'check'],input='\n'.join(inp)+'\n'+' '.join(map(str,label)),capture_output=True,text=True,env=env).stdout
        l=[x for x in out.splitlines() if x.startswith('LABEL')][0]
        return ('LABELPASS' if 'pass=1' in l else 'LABELFAIL:'+l.split('why=')[1]), out
    out=subprocess.run(['./lab',str(limit),flags],input='\n'.join(inp),capture_output=True,text=True,env=env).stdout
    res=[l for l in out.splitlines() if l.startswith('RESULT')][0]
    surv=int(res.split()[1].split('=')[1])
    return ('CLOSED' if surv==0 else 'OPEN'), out
if __name__=='__main__':
    d=json.load(open('../search/ext43.json'))
    # quick test on one job
    Q,F,cnt,left=d[int(sys.argv[1])]
    e=len(cq[Q])
    for m in vectors(F,e):
        t=time.time(); st,out=run_lab(cq[Q],F,m)
        print(Q,F,m,st,round(time.time()-t,2), (out or '').strip().splitlines()[-1:] )
