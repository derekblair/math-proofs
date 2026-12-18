from audit import Audit
from random import Random
from itertools import product

def rank(p,columns):
    basis={}
    for col in columns:
        v=list(col)
        for j,w in basis.items():
            z=v[j]
            if z:v=[(a-z*b)%p for a,b in zip(v,w)]
        j=next((i for i,x in enumerate(v) if x),None)
        if j is not None:basis[j]=tuple(x*pow(v[j],-1,p)%p for x in v)
    return len(basis)

def columns(p,d,r,n,records):
    rows=list(records)
    ms=[tuple(c.get((v,j),0)%p for c,k in rows) for v in range(n) for j in range(d)]
    ss=[tuple(c.get((v,0),0)%p for c,k in rows) for v in range(-r,0)]
    b=tuple(k%p for c,k in rows)
    return ms,ss,b

def check(a,n,rows):
    p,d,r=a.p,a.d,a.r
    ms,ss,b=columns(p,d,r,n,rows)
    rm=rank(p,ms); rt=rank(p,ms+ss)
    want=None if rank(p,ms+ss+[b])!=rt else (r+rm-rt,d*n-rm)
    assert a.dimensions()==want,(a.dimensions(),want)
    for s in product(range(p),repeat=r):
        z=tuple((k-sum(sj*col[i] for sj,col in zip(s,ss)))%p for i,k in enumerate(b))
        assert a.allows(s)==(rank(p,ms+[z])==rm)

def synthetic(rng,a,b):
    coeff={}
    target=rng.choice(a.g) if a.g else None
    if target is not None:coeff[target,0]=rng.randrange(a.p)
    u=rng.choice(b); v=rng.choice(b); x=rng.randrange(1,a.p)
    for j in range(a.d):
        z=pow(x,j+1,a.p)
        coeff[u,j]=z
        if u!=v:coeff[v,j]=-z
    return coeff,rng.randrange(a.p) if rng.randrange(4)==0 else 0

def main():
    rng=Random(366089);snap=cycles=infeasible=partial=0
    for trial in range(170):
        p=rng.choice([2,3,5]); d=rng.randrange(1,4); r=rng.randrange(1,3)
        m=rng.randrange(4,18); b=[{0,1,2}]; E=[]
        for i in range(1,m):
            j=rng.randrange(i); shared=rng.sample(sorted(b[j]),rng.randrange(1,len(b[j])+1))
            b.append(set(shared+[i+2])); E.append((i,j))
        a=Audit(p,d,r,b,E); records={}
        for step in range(40):
            i=rng.randrange(m); k=rng.randrange(4)
            if (i,k) in records and rng.randrange(3)==0:
                del records[i,k];a.set_bank(i,k,None)
            else:
                row=synthetic(rng,a,sorted(b[i])); records[i,k]=row;a.set_bank(i,k,row)
            check(a,m+2,records.values());snap+=1
            dim=a.dimensions()
            infeasible+=dim is None
            partial+=dim is not None and 0<dim[0]<r
    # Every proper two-edge subgraph is private, but the full cycle is not.
    p,d=5,2; a=Audit(p,d,1,[{0,1,2},{0,1,2},{0,2}],[(0,1),(1,2)])
    def direct(v,x):return ({(-1,0):1,(v,0):x,(v,1):x*x},0)
    def edge(u,v,x):return ({(u,0):x,(u,1):x*x,(v,0):-x,(v,1):-x*x},0)
    rr=[direct(0,3),direct(1,1),direct(1,2)]
    ed=[edge(0,1,4),edge(1,2,1),edge(0,2,1)]
    for j,row in enumerate(rr):a.set_bank(0,j,row)
    for h,row in enumerate(ed):a.set_bank(h,3+h,row)
    check(a,3,rr+ed); assert a.dimensions()[0]==0
    for h,row in enumerate(ed):
        a.set_bank(h,3+h,None);assert a.dimensions()[0]==1
        check(a,3,rr+ed[:h]+ed[h+1:]);a.set_bank(h,3+h,row)
    cycles+=1; print('strict full cycle witness: directs (3),(1,2),(); edges (4,1,1)')
    # Width-two triangulation: closing a four-cycle creates an independent
    # end-to-end restriction without revealing a global target by itself.
    b=[{0,1,2},{0,2,3}];a=Audit(5,2,2,b,[(0,1)])
    rows=[direct(0,1),direct(0,2),direct(3,1),direct(3,3),edge(0,1,1),edge(1,2,1),edge(2,3,1),edge(3,0,2)]
    for state in range(256):
        g=state^(state>>1)
        if state:
            k=(g^prev).bit_length()-1
            a.set_bank(0 if k in (0,1,4,5) else 1,k,rows[k] if (g>>k)&1 else None)
        check(a,4,[row for j,row in enumerate(rows) if (g>>j)&1]);prev=g
    # Non-rank literal fiber-count checks including inconsistent RHS, an
    # empty-maintained system, and a target with varying feasible coordinates.
    small_rng=Random(12427); fiber_tuples=0
    for trial in range(96):
        b=[{0,1},{1,2}];a=Audit(3,1,2,b,[(0,1)])
        literal=[]
        for k in range(trial%7):
            i=k%2;c,rhs=synthetic(small_rng,a,sorted(b[i]))
            a.set_bank(i,k,(c,rhs));literal.append((c,rhs))
        for sv in product(range(3),repeat=2):
            count=0
            for zv in product(range(3),repeat=3):
                dct={(v,0):x for v,x in enumerate(sv,-2)}|{(v,0):x for v,x in enumerate(zv)}
                count+=all((sum(k*dct[v] for v,k in row.items())-rhs)%3==0 for row,rhs in literal)
            got=3**a.dimensions()[1] if a.allows(sv) else 0
            assert count==got
            fiber_tuples+=1
    for mode in ('star','path'):
        m=4096
        b=[{i,i+1,i+2} if mode=='path' else {0,1,i+2} for i in range(m)]
        a=Audit(5,2,1,b,[(i,i-1 if mode=='path' else 0) for i in range(1,m)])
        D=2*(m+2);assert a.dimensions()==(1,D); peak=0
        for i in range(0,m,64):
            for j in (1,2,3):
                before=a.steps;a.set_bank(i,j,direct(i+2,j));peak=max(peak,a.steps-before)
                assert a.dimensions()==(int(j!=3),D-min(j,2))
            for j in (3,2,1):
                a.set_bank(i,j,None)
                assert a.dimensions()==(1,D-(j-1))
        assert peak<=100
        print('large',mode,'bags',m,'edits',384,'peak summary callbacks',peak)
    print('literal target fiber counts',fiber_tuples)
    print('random',snap,'infeasible',infeasible,'strict partial',partial,'strict cycles',cycles,'gray',256)

if __name__=='__main__':main()
