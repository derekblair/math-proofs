from functools import lru_cache
from itertools import product

@lru_cache(None)
def times(A,B):
    out=[]
    for row in A:
        y=0
        while row:
            h=row&-row;row-=h
            y|=B[h.bit_length()-1]
        out.append(y)
    return tuple(out)

class NFA:
    def __init__(self,n,a,edges,I,F,P=1):
        self.n,self.a,self.P=n,a,P
        self.I,self.F=list(I),list(F)
        self.support={c:tuple(sum(1<<v for v in edges[c][u]) for u in range(n))
                      for c in a}
        self.edges=edges
        self.id=tuple(1<<u for u in range(n))
        reach=[1<<u for u in range(n)]
        for B in self.support.values():
            for u,row in enumerate(B):reach[u]|=row
        for j in range(n):
            for i in range(n):
                if reach[i]>>j&1:reach[i]|=reach[j]
        self.same=[sum(1<<j for j in range(n)
                       if reach[i]>>j&1 and reach[j]>>i&1) for i in range(n)]
        self.Fmask=sum(1<<s for s in self.F)
    def mul(self,A,B):
        return times(A[0],B[0]), (A[1]+B[1])%self.P
    def phi(self,w):
        B=self.id
        for c in w:B=times(B,self.support[c])
        return B,len(w)%self.P
    def accepts(self,B):
        return any(B[i]&self.Fmask for i in self.I)
    def count(self,w):
        row=[int(i in self.I) for i in range(self.n)]
        for c in w:
            new=[0]*self.n
            for u in range(self.n):
                if row[u]:
                    for v in self.edges[c][u]:new[v]+=row[u]
            row=new
        return sum(row[i] for i in self.F)
    def monoid(self):
        data={self.phi(''):''}
        queue=list(data)
        for B in queue:
            for c in self.a:
                R=self.mul(B,self.phi(c))
                if R not in data:
                    data[R]=data[B]+c;queue.append(R)
        nonempty={}
        for B,w in data.items():
            for c in self.a:
                R=self.mul(B,self.phi(c))
                nonempty.setdefault(R,w+c)
        return data,nonempty
    def witness(self,a,d=2):
        M,nonempty=self.monoid()
        idems=[B for B in M if self.mul(B,B)==B]
        for e in idems:
            if e not in nonempty:continue
            ex=tuple(a&~b for a,b in zip(e[0],self.same))
            ls=[L for L in M if self.mul(L,e)==L]
            rs=[R for R in M if self.mul(e,R)==R]
            for V in idems:
                if self.mul(e,V)!=V or self.mul(V,e)!=V:continue
                exvx=ex
                for _ in range(d-1):exvx=times(times(exvx,V[0]),ex)
                for L in ls:
                    if self.mul(L,V)!=L:continue
                    for R in rs:
                        if (L[1]+R[1])%self.P!=a or self.mul(V,R)!=R:continue
                        if not self.accepts(times(L[0],R[0])):continue
                        if self.accepts(times(times(L[0],exvx),R[0])):continue
                        return M[L],nonempty[e],M[V],M[R]
        return None
    def classification_counts(self,parts):
        # Absolute run count classified by masked SCC-crossed variable blocks.
        row={(u,0):1 for u in self.I}
        for w,tag in parts:
            new={}
            for (u,mask),count in row.items():
                a={u:count}
                for c in w:
                    out={}
                    for i,t in a.items():
                        for j in self.edges[c][i]:out[j]=out.get(j,0)+t
                    a=out
                for v,t in a.items():
                    nu=mask|tag if not(self.same[u]>>v&1) else mask
                    new[v,nu]=new.get((v,nu),0)+t
            row=new
        out={}
        for (v,m),c in row.items():
            if v in self.F:out[m]=out.get(m,0)+c
        return out

def unary(D,parity=None):
    # exactly D crosses of a one-step chain, count binomial(|w|,D)
    if parity is None:
        edge=[([i,i+1] if i<D else [i]) for i in range(D+1)]
        return NFA(D+1,'a',{'a':edge},[0],[D])
    edge=[]
    for i in range(D+1):
        for b in range(2):
            edge.append([2*i+1-b]+([2*i+3-b] if i<D else []))
    return NFA(2*(D+1),'a',{'a':edge},[0],[2*D+parity],2)

def union(A,B):
    q=A.n
    E={c:A.edges[c]+[[j+q for j in row] for row in B.edges[c]] for c in A.a}
    return NFA(q+B.n,A.a,E,A.I+[j+q for j in B.I],A.F+[j+q for j in B.F],A.P)

def sharp():
    # first branch: two labelled marks in one block. second: earlier start then zero.
    labels=[(b,p,s) for b,t in enumerate((4,3)) for p in range(2) for s in range(t)]
    E={c:[[] for _ in labels] for c in '01'}
    for i,(b,p,s) in enumerate(labels):
        if p and (b or s in (0,3)):
            E['1'][i].append(labels.index((b,0,s)))
        if b==0:
            new=[t for t in range(4) if t&s==s]
        else:
            new=[0,1,2] if s==0 and p==0 else [s] if s==0 or s==2 else [1,2]
        E['0'][i]+=[labels.index((b,1,t)) for t in new]
    return NFA(len(labels),'01',E,[labels.index((0,0,0)),labels.index((1,0,0))],
               [labels.index((0,0,3)),labels.index((1,0,2))])

def tensor(A,B):
    assert A.a==B.a and A.P==B.P
    q=B.n
    E={c:[[i*q+j for i in r0 for j in r1]
          for r0 in A.edges[c] for r1 in B.edges[c]] for c in A.a}
    return NFA(A.n*B.n,A.a,E,[i*q+j for i in A.I for j in B.I],
               [i*q+j for i in A.F for j in B.F],A.P)

def check_decomposition(A,W,d=2):
    X,b,v,Z=W
    tests=0
    for D in range(1,7):
        def counts(xs):
            args=[(X,0)]
            for i,x in enumerate(xs):
                if i:args.append((v,0))
                args.append((b*x,1<<i))
            args.append((Z,0))
            return A.classification_counts(args)
        for xs in product((1,3),repeat=D):
            c=counts(xs)
            assert all(x.bit_count()<d for x in c)
            assert sum(c.values())==A.count(X+v.join(b*x for x in xs)+Z)>0
            ref=counts([1]*D)
            assert c.get(0,0)==ref.get(0,0)
            for mask, value in c.items():
                tmp=[x if mask>>i&1 else 1 for i,x in enumerate(xs)]
                assert value==counts(tmp).get(mask,0)
            tests+=1
    return tests

def main():
    tests=0
    for A,expected in [(unary(2),[False]),(unary(1),[True]),
                       (union(unary(2,0),unary(1,1)),[False,True]),(sharp(),[True])]:
        for r,value in enumerate(expected):
            W=A.witness(r)
            assert bool(W)==value,(r,value,W)
            if W: tests+=check_decomposition(A,W)
        print(f'{A.n} states, support monoid {len(A.monoid()[0])}, witnesses {expected}')
    m=unary(1)
    mark=NFA(m.n,'01',{'0':m.edges['a'],'1':m.edges['a']},m.I,m.F)
    prodNFA=sharp()
    for d in (3,4):
        assert not unary(d).witness(0,d)
        prodNFA=tensor(prodNFA,mark)
        W=prodNFA.witness(0,d)
        assert W is not None
        tests+=check_decomposition(prodNFA,W,d)
        for w in ('01','0010010001','010001','0000001'):
            assert prodNFA.count(w)==sharp().count(w)*len(w)**(d-2)
        print(f'degree {d}: unary top branch; {prodNFA.n}-state product sub-top branch')
    A=sharp()
    exact=0
    for w in (''.join(x) for l in range(1,13) for x in product('01',repeat=l)):
        blocks=w.split('1')
        good=not blocks[-1] and all(b for b in blocks[:-1])
        value=sum(len(s)**2+(i+1)*len(s) for i,s in enumerate(blocks[:-1])) if good else 0
        assert A.count(w)==value,(w,A.count(w),value)
        exact+=1
    print(f'{tests} pumped-word class decompositions; {exact} literal sharp-example checks')
if __name__=='__main__':main()
