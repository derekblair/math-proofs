import json,itertools,subprocess,os
import modelg
def run_g(CQ,F,m,D=10,nu=4,label=None,limit=1000000,flags="111111"):
    S=modelg.setup(F,m,D,nu)
    if modelg.cycle_closed(S): return 'EXT',None
    n=max(max(e) for e in CQ)+1; a=[0]*n
    for x,y in CQ: a[x]|=1<<y; a[y]|=1<<x
    PO=modelg.pathok_table(S)
    uadj=[sum(1<<y for y in range(nu) if S['adj'][x][y]) for x in range(nu)]
    inp=[str(n)]+list(map(str,a))+list(map(str,S['cap']))+list(map(str,m))+list(map(str,uadj))
    for v in range(nu):
        for u in range(nu):
            for L in range(10): inp.append(' '.join('1' if PO[v][u][L][s] else '0' for s in range(10)))
    env=dict(os.environ,DELTA=str(D))
    exe='./lab%d'%nu
    if label is not None:
        out=subprocess.run([exe,str(limit),flags,'check'],input='\n'.join(inp)+'\n'+' '.join(map(str,label)),capture_output=True,text=True,env=env).stdout
        l=[x for x in out.splitlines() if x.startswith('LABEL')][0]
        return ('LABELPASS' if 'pass=1' in l else 'LABELFAIL:'+l.split('why=')[1]),out
    out=subprocess.run([exe,str(limit),flags],input='\n'.join(inp),capture_output=True,text=True,env=env).stdout
    res=[l for l in out.splitlines() if l.startswith('RESULT')][0]
    return ('CLOSED' if int(res.split()[1].split('=')[1])==0 else 'OPEN'),out
if __name__=='__main__':
    rows=[json.loads(l) for l in open('../search/cells_w5.jsonl')]
    tot=0
    for r in rows:
        CQ=r['CQ']; F=r['F']; e=len(CQ); nu=5
        S=modelg.setup(F,[0]*5,10,5); cap=S['cap']; need=50-(10-len(F))-e
        vs=[m for m in itertools.product(*[range(c+1) for c in cap]) if sum(m)==need]
        res=[run_g(CQ,F,m,10,5)[0] for m in vs]
        print(r['Q'],F,'e',e,'need',need,'sumcap',sum(cap),'vectors',len(vs),res)
