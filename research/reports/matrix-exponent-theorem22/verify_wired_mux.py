from itertools import product
cases=0
for u in product((0,1),repeat=4):
    paths=[]
    for wires in product((0,1),repeat=5):
        q,s,inv,l,r=wires
        if q==u[0] and s==u[0] and inv==1-q and l==(inv&u[1]) and r==(s&u[2]) and u[3]==(l|r):
            paths.append(wires)
        cases+=1
    want = u[2] if u[0] else u[1]
    s=u[0]; inv=1-s
    assert paths == ([(s,s,inv,inv&u[1],s&u[2])] if u[3]==want else [])
print(cases,'exterior and internal assignments for the fully wired mux')
