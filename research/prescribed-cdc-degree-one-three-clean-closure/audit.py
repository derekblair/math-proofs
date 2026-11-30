from itertools import product,combinations
from pathlib import Path
from collections import Counter
D=(1,2,3)
U=[(i,j) for i,j in combinations(range(5),2) if (i,j)!=(0,1)]
P=((0,8),(1,7),(5,6))
# A failure iff a nontrivial functional annihilates every column.
def isgood(f):
    for a,b,c in product(D,repeat=3):
        q=[a,b,f[0],f[1],f[2],c,c^f[5],b^f[4],a^f[3]]
        if any(x==0 for x in q):continue
        col=[(h<<(2*i))^(h<<(2*j)) for h,(i,j) in zip(q,U)]
        if all(any((v&z).bit_count()%2 for z in col) for v in range(1,256)):return True
    return False

def trial(E,at,rare):
    steiner=100+at
    ex=[e for e in E if steiner not in e]
    V=sorted({x for p in E for x in p})
    iv=[x for x in V if sum(x in q for q in E)==3]
    known={x:int(x in rare) for x in V if x not in iv and x!=steiner}
    if len(rare)<3:return 'cut'
    for b in product((0,1),repeat=len(iv)+1):
        col=known|dict(zip(iv+[steiner],b))
        if sum(col[u]!=col[v] for u,v in E)<3:return 'cut'
    r=next(x for p in E if steiner in p for x in p if x!=steiner)
    pending=[(r,steiner)]
    steps=[]
    while pending:
        x,y=pending.pop()
        nxt=[v for p in ex if x in p for v in p if v!=x and v!=y]
        if nxt:
            steps.append((y,x,*sorted(nxt)));pending.extend((z,x) for z in nxt)
    for bits in product((0,1), repeat=len(steps)):
        color={r:1}
        for (_,x,j,k),flip in zip(steps,bits):
            pair=[h for h in D if h!=color[x]]
            color[j],color[k]=pair[::(-1 if flip else 1)]
        if sum(color[p]!=1 for p in rare)%2 and isgood(tuple(color[k] for k in range(6))):return 'good'
    return 'hard'

if __name__=='__main__':
 stats=Counter()
 for line in Path(__file__).with_name('PREVIOUS-GEOMETRY.txt').read_text().splitlines():
     if not line.startswith('HIGH '):continue
     s,edges=line.split('|')
     mask=int(s.split()[1]);E=[]; short=[]
     for i,e in enumerate(edges.split()):
         x,y=map(int,e.split(','))
         if mask>>i&1:E.extend(((x,30+i),(y,30+i),(30+i,100+i)));short.append(i)
         else:E.append((x,y))
     for at in short:
         positions=[i for i in short if i!=at]
         for subset in range(1<<len(positions)):
             rare={100+i for j,i in enumerate(positions) if subset>>j&1}
             stats[trial(E,at,rare)]+=1
 print(dict(stats))
 assert stats=={'cut':280,'good':16}
