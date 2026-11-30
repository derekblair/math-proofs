from pathlib import Path
from subprocess import run
from audit import RELATIONS, predecessors, orders

def panel(shape):
    rows = set()
    for m in Path(shape+'-orbit-masks.txt').read_text().splitlines()[::101]:
        r=run(['./cut-generator',shape,'0',m,'0','emit'],text=True,capture_output=True,check=True)
        x=r.stdout.splitlines()
        if x:
            rows.add(tuple(map(int,x[0].split())))
            rows.add(tuple(map(int,x[-1].split())))
    payload=''.join('%d %d %d\n'%a for a in sorted(rows))
    r=run(['./evaluate',shape,'--rows'],input=payload,text=True,capture_output=True,check=True)
    seen=set()
    for line in r.stdout.splitlines():
        a,b,m,Z,P=map(int,line.split())
        p=predecessors(shape,a,b,m)
        assert orders(p)==Z and orders(p,(0,4))==P
        seen.add((a,b,m))
    assert seen==rows
    return len(seen)

def literal(shape):
    path=Path('witnesses-'+shape+'.txt')
    probes=[]
    chains=0
    with path.open() as f:
        for i, l in enumerate(f):
            if i%11117==0 or l.endswith(" -1 -1 0\n"):
                probes.append(l)
        probes.append(l)
    for l in probes:
        s,*rest=l.split()
        a,b,m,n,Z,i,j,P=map(int,rest)
        assert s==shape
        p=predecessors(s,a,b,m)
        assert len(p)==n and orders(p)==Z
        if i==j==-1:
            assert Z==1 and P==0
            chains+=1
        else:
            assert Z<=3*P<=2*Z and orders(p,(i,j))==P
    return len(probes),chains

if __name__=='__main__':
    import sys
    for s in RELATIONS:
        if len(sys.argv)>1:
            print(s, literal(s),'independent Python witness audits')
        else:
            print(s, panel(s),'independent Python chamber total/orientation audits')
