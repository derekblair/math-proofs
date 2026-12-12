import sys
def check(line):
    k,*z=map(int,line.split())
    N={i:[]for i in range(4,12)}
    cp=[]
    for j in range(0,36,12):
        row=z[j:j+12];assert sorted(row)==list(range(12))
        fixa=0
        for u,v in zip(row[::2],row[1::2]):
            if min(u,v)<4:continue
            N[u].append(v);N[v].append(u);fixa+=(u^1)==v
        cp.append(fixa)
    assert all(len(n)==3 for n in N.values())
    seen={};bip=True;sizes=[]
    for u in N:
        if u in seen:continue
        Q=[u];seen[u]=0
        for t in Q:
            for v in N[t]:
                if v not in seen:seen[v]=seen[t]^1;Q.append(v)
                elif seen[v]==seen[t]:bip=False
        sizes.append(len(Q))
    return k,tuple(sorted(cp)),tuple(sorted(sizes)),bip

rows=[check(s)for s in open(sys.argv[1])]
assert [r[0]for r in rows if r[1:]==((0,2,2),(8,),False)]==[5]
for r in rows:print(*r)
