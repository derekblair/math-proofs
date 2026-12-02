from itertools import product,permutations,combinations
import json

def closure(pred):
    p=list(pred)
    for k in range(len(p)):
        for j in range(len(p)):
            if p[j]>>k&1:p[j]|=p[k]
    return tuple(p)

def edges(pred):
    return {(i,j) for j,ds in enumerate(pred) for i in range(len(pred)) if ds>>i&1}

def relabel(E,p):
    return tuple(sorted((p[a],p[b]) for a,b in E))

def forms(n):
    P=list(permutations(range(n)))
    reps=set()
    Q=list(combinations(range(n),2))
    for k in range(1<<len(Q)):
        E={x for i,x in enumerate(Q) if k>>i&1}
        if any((a,d) not in E for a,b in E for c,d in E if b==c):continue
        dual={(b,a) for a,b in E}
        reps.add(min(relabel(s,p) for s in [E,dual] for p in P))
    return sorted(reps,key=lambda e:(len(e),e))

def pred_form(E,n=4):
    p=[0]*n
    for a,b in E:p[b]|=1<<a
    return tuple(p)

def cat(E):
    p=pred_form(E)
    out=[[],[]]
    for state in product(range(3),repeat=4):
        if not any(state): continue
        q=list(p)+[0]
        for i,z in enumerate(state):
            if z==1:q[4]|=1<<i
            if z==2:q[i]|=16
        if closure(q)==tuple(q):out[0].append(q)
    # States are unrelated, below x, below y only, above x only, above y;
    # “between x and y” is forbidden because the residual edge is a cover.
    for state in product(range(5),repeat=4):
        q=list(p)+[0,16]
        for i,z in enumerate(state):
            if z in (1,2):q[5]|=1<<i
            if z==1:q[4]|=1<<i
            if z in (3,4):q[i]|=16
            if z==4:q[i]|=32
        if closure(q)==tuple(q):out[1].append(q)
    return out

def mat_type(n,E):
    return [str(n),[list(x) for x in E],cat(E)]

if __name__=='__main__':
    F=forms(4)
    assert len(F)==12
    rows=[mat_type(i,E) for i,E in enumerate(F)]
    for i,E,T in rows:print(i,repr(E),*(len(x) for x in T))
    with open('types4.json','w') as f:json.dump(rows,f)
