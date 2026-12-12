from itertools import permutations
from functools import cache
from collections import defaultdict
from math import comb, factorial
from random import Random

def bp(S):
    while S:
        x=S&-S;yield x;S^=x

SAT=-1; TAG=-2; EMPTY=0
# Exact small helper. Actual last core or chosen distinguished satellite is visible.
def F(P,Q,A,z=0):
    q=Q.bit_count();out=defaultdict(int)
    if q<=1:
        # polynomial symmetry base, no branching over actual unmarked labels
        dep=sum(bool(P[x.bit_length()-1]&Q) for x in bp(A&~z))
        free=(A&~z).bit_count()-dep
        dp={(0,0,0,0,EMPTY,EMPTY,0):1}
        for size in range(1+q+A.bit_count()):
            nex=defaultdict(int)
            for (a,b,c,w,f,l,t),v in dp.items():
                if w==q:out[a+b+c,c,f,l,t]+=v
                if w<q:
                    e=Q.bit_length()
                    nex[a,b,c,1,f or e,e,t]+=v
                if a<free:nex[a+1,b,c,w,f or SAT,SAT,t]+=v*(free-a)
                if b<dep and w:nex[a,b+1,c,w,f or SAT,SAT,t+int(l>0)]+=v*(dep-b)
                if A&z and not c:
                    dependent=bool(P[z.bit_length()-1]&Q)
                    if w or not dependent:nex[a,b,1,w,f or SAT,TAG,t+int(l>0 and dependent)]+=v
            dp=nex
        return out
    L=Q;half=q//2
    while L:
        R=Q^L
        if L.bit_count()==half and all(not(P[x.bit_length()-1]&R) for x in bp(L)):
            E=sum(x for x in bp(A) if not(P[x.bit_length()-1]&R))
            B=A^E
            U=F(P,L,E,z);V=F(P,R,B,z)
            for (i,c1,f1,l1,t1),v1 in U.items():
                avail_tag=int(bool(E&z) and not c1)
                avail=E.bit_count()-i-avail_tag
                for (r,c2,f2,l2,t2),v2 in V.items():
                    assert f2>0 and not(c1 and c2)
                    d0=int(l1>0 and bool(P[f2-1]>>(l1-1)&1))
                    out[i+r,c1+c2,f1,l2,t1+t2+d0]+=v1*v2
                    length=R.bit_count()+r
                    for newtag in range(avail_tag+1):
                      for a in range(avail+1):
                        j=a+newtag
                        if not j:continue
                        base=v1*v2*comb(avail,a)
                        for d in range(t2+1):
                         for e in range(length-t2):
                          for trailing in [0,1]:
                           occupied=d+e+trailing
                           if occupied==0 or occupied>j:continue
                           ways=base*comb(t2,d)*comb(length-1-t2,e)*comb(j-1,occupied-1)
                           end=l2 if not trailing else SAT
                           nt=t1+t2+d0-d
                           tagged_last=factorial(j-1) if trailing and newtag else 0
                           out[i+r+j,c1+c2+newtag,f1,end,nt]+=ways*(factorial(j)-tagged_last)
                           if tagged_last:out[i+r+j,c1+c2+newtag,f1,TAG,nt]+=ways*tagged_last
        L=(L-1)&Q
    return {key:v for key,v in out.items() if v}

def literal(P,Q,A,z):
    out=defaultdict(int); S=A
    while True:
        for p in permutations(x.bit_length() for x in bp(Q|S)):
            seen=0;t=0;l=0
            for x in p:
                if P[x-1]&(Q|S)&~seen:break
                seen|=1<<(x-1)
                if l and (P[x-1]>>(l-1)&1):t+=1
                l=x
            else:
                f=p[0] if p else 0
                if f and not (Q>>(f-1)&1): f=SAT
                if l and not (Q>>(l-1)&1):l=TAG if z>>(l-1)&1 else SAT
                out[S.bit_count(),int(bool(S&z)),f,l,t]+=1
        if not S:break
        S=(S-1)&A
    return dict(out)


def unrank_choices(seq,k,z):
    assert 0<=z<comb(len(seq),k)
    ans=[]
    for i,v in enumerate(seq):
        if not k:break
        q=comb(len(seq)-i-1,k-1)
        if z<q:ans.append(v);k-=1
        else:z-=q
    assert not k and not z
    return ans

def unrank_perm(seq,z):
    seq=list(seq);ans=[]
    while seq:
        i,z=divmod(z,factorial(len(seq)-1))
        ans.append(seq.pop(i))
    assert not z
    return ans

def decomp(P,Q,A,z,target):
    # One record: weight, data needed for unranking the positive rank block.
    q=Q.bit_count();k,tag,first,last,bump=target
    L=Q
    while L:
        R=Q^L
        if L.bit_count()==q//2 and all(not(P[x.bit_length()-1]&R) for x in bp(L)):
            E=sum(x for x in bp(A) if not(P[x.bit_length()-1]&R));B=A^E
            U=F(P,L,E,z);V=F(P,R,B,z)
            for left,v1 in sorted(U.items()):
                i,c1,f1,l1,t1=left
                if f1!=first:continue
                avail_tag=int(bool(E&z) and not c1);avail=E.bit_count()-i-avail_tag
                for right,v2 in sorted(V.items()):
                    r,c2,f2,l2,t2=right
                    d0=int(l1>0 and bool(P[f2-1]>>(l1-1)&1));j=k-i-r;newtag=tag-c1-c2
                    if j<0 or not 0<=newtag<=avail_tag or not 0<=j-newtag<=avail:continue
                    d=t1+t2+d0-bump
                    if not j:
                        if d==0 and last==l2 and not newtag:
                            yield v1*v2,(L,E,R,B,left,right,v2,0,0,0,0,0,0)
                        continue
                    if not 0<=d<=t2:continue
                    length=R.bit_count()+r
                    for e in range(length-t2):
                      for tau in [0,1]:
                        h=d+e+tau
                        if not 1<=h<=j:continue
                        if not tau:
                            if last!=l2:continue
                            pp=factorial(j); mode=0
                        elif last==TAG and newtag:pp=factorial(j-1);mode=1
                        elif last==SAT:pp=factorial(j)-(factorial(j-1) if newtag else 0);mode=2 if newtag else 0
                        else:continue
                        weight=comb(avail,j-newtag)*comb(t2,d)*comb(length-1-t2,e)*comb(j-1,h-1)*pp
                        if weight:yield v1*v2*weight,(L,E,R,B,left,right,v2,j,newtag,d,e,tau,mode)
        L=(L-1)&Q

def direct_base(P,Q,A,z,target,rank):
    q=Q.bit_count();k,tag,first,last,bump=target
    @cache
    def suffix(free,dep,usedtag,core,f,l,b):
        # actual identities of free or dependent labels symmetric
        nused=A.bit_count()-free-dep-int(bool(A&z) and not usedtag)
        if nused==k and core==q:
            return int((nused,usedtag,f,l,b)==target)
        return sum(v*suffix(*s) for _,v,s in options(free,dep,usedtag,core,f,l,b,k-nused))
    def options(free,dep,usedtag,core,f,l,b,rem):
        if core<q:
            x=Q.bit_length();yield 0,1,(free,dep,usedtag,1,f or x,x,b)
        if rem<=0:return
        if free:
            yield 1,free,(free-1,dep,usedtag,core,f or SAT,SAT,b)
        if dep and core:
            yield 2,dep,(free,dep-1,usedtag,core,f or SAT,SAT,b+int(l>0))
        if A&z and not usedtag:
            need=bool(P[z.bit_length()-1]&Q)
            if core or not need:
                yield 3,1,(free,dep,1,core,f or SAT,TAG,b+int(l>0 and need))
    F0=[x.bit_length() for x in bp(A&~z) if not P[x.bit_length()-1]&Q]
    D0=[x.bit_length() for x in bp(A&~z) if P[x.bit_length()-1]&Q]
    state=(len(F0),len(D0),0,0,0,0,0);res=[]
    assert 0<=rank<suffix(*state)
    while len(res)<q+k:
        nused=len(res)-state[3]
        for typ,v,s in options(*state,k-nused):
            block=suffix(*s)
            if rank>=v*block:rank-=v*block;continue
            at,rank=divmod(rank,block)
            res.append((lambda:Q.bit_length(),lambda:F0.pop(at),lambda:D0.pop(at),lambda:z.bit_length())[typ]())
            state=s;break
        else:raise AssertionError('base rank')
    assert not rank
    return res

STATS=defaultdict(int)

def unpack(P,Q,A,z,target,rank):
    if Q.bit_count()<=1:return direct_base(P,Q,A,z,target,rank)
    for weight,data in decomp(P,Q,A,z,target):
        if rank>=weight:rank-=weight;continue
        L,E,R,B,left,right,v2,j,newtag,d,e,tau,mode=data
        tail=weight//(F(P,L,E,z)[left]*v2)
        ab,filler=divmod(rank,tail)
        la,ra=divmod(ab,v2)
        leftword=unpack(P,L,E,z,left,la);rightword=unpack(P,R,B,z,right,ra)
        if not j:
            STATS["zero_extras"]+=1
            return leftword+rightword
        STATS[f"nonzero_extras_mode_{mode}"]+=1
        STATS["terminal"]+=tau
        STATS["destroyed_bumps"]+=d
        available=[x.bit_length() for x in bp(E&~z) if x.bit_length() not in leftword]
        hit=[k for k in range(1,len(rightword)) if P[rightword[k]-1]>>(rightword[k-1]-1)&1]
        non=[k for k in range(1,len(rightword)) if k not in hit]
        h=d+e+tau
        radices=[comb(len(available),j-newtag),comb(len(hit),d),comb(len(non),e),comb(j-1,h-1)]
        pp=tail
        for r in radices:pp//=r
        zper=filler%pp;filler//=pp
        digits=[]
        for n in radices[::-1]:
            filler,b=divmod(filler,n);digits.append(b)
        assert not filler
        a,b,c,q=digits[::-1]
        extra=unrank_choices(available,j-newtag,a)
        if newtag:extra.append(z.bit_length())
        gaps=sorted(unrank_choices(hit,d,b)+unrank_choices(non,e,c)+([len(rightword)] if tau else []))
        sep=[0]+unrank_choices(range(1,j),h-1,q)+[j]
        if mode==1:
            assert newtag and tau;ordered=unrank_perm([x for x in extra if x!=z.bit_length()],zper)+[z.bit_length()]
        elif mode==2:
            seq=[x for x in extra if x!=z.bit_length()]
            p,s=divmod(zper,factorial(j-1))
            final=seq.pop(p);ordered=unrank_perm(seq+[z.bit_length()],s)+[final]
        else:ordered=unrank_perm(extra,zper)
        parts=dict(zip(gaps,[ordered[sep[i]:sep[i+1]] for i in range(h)]))
        return leftword+[v for u in range(1,len(rightword)+1) for v in [rightword[u-1],*parts.get(u,[])]]
    raise AssertionError('rank outside mass')

def reverse(P):
    return [sum(1<<j for j in range(len(P)) if P[j]>>i&1) for i in range(len(P))]

def end_rows(P,D):
    A=sum(x for x in bp(D) if all(not(P[y.bit_length()-1]&x) for y in bp(D)))
    Q=D^A
    for z in bp(A):
        for key,v in sorted(F(P,Q,A,z).items()):
            if key[0]==A.bit_count() and key[3]==TAG:yield z,Q,A,key,v

def unrank(P,bump,z):
    n=len(P)
    if n<=1:
        assert bump==0 and z==0
        return list(range(1,n+1))
    X=(1<<n)-1;Rvp=reverse(P)
    L=X
    while L:
        R=X^L
        if L.bit_count()==n//2 and all(not(P[x.bit_length()-1]&R) for x in bp(L)):
            a=list(end_rows(P,L));b=list(end_rows(Rvp,R))
            for x,Q,A,p,u in a:
              for y,T,B,q,v in b:
                if p[-1]+q[-1]+bool(P[y.bit_length()-1]&x)!=bump:continue
                if z>=u*v:z-=u*v;continue
                i,j=divmod(z,v)
                return unpack(P,Q,A,x,p,i)+list(reversed(unpack(Rvp,T,B,y,q,j)))
        L=(L-1)&X
    raise AssertionError('outside histogram')

def literal_words(P):
    n=len(P);H=defaultdict(set)
    def go(mask,w,j):
        if len(w)==n:H[j].add(tuple(w));return
        for x in bp(((1<<n)-1)^mask):
            v=x.bit_length()
            if not P[v-1]&~mask:go(mask|x,w+[v],j+bool(w and P[v-1]>>(w[-1]-1)&1))
    go(0,[],0);return H

from itertools import combinations
rng=Random(690)
graphs=0;orders=0
for n in range(6):
  edges=list(combinations(range(n),2))
  for sel in (range(1<<len(edges)) if n<=4 else [rng.randrange(1<<len(edges)) for _ in range(50)]):
    P=[0]*n
    for i,(a,b) in enumerate(edges):
        if sel>>i&1:P[b]|=1<<a
    for a in range(n):
        for b in range(a):
            if P[a]>>b&1:P[a]|=P[b]
    for score,ref in literal_words(P).items():
        out={tuple(unrank(P,score,r)) for r in range(len(ref))}
        assert out==ref,(P,score,out^ref)
        orders+=len(ref)
    graphs+=1
print(graphs,orders,'exhaustive attainable-rank comparisons')

more=0;queries=0
for n in [6,7,8,9]:
  for trial in range(16):
    density=rng.randrange(1,10)
    P=[sum(1<<i for i in range(j) if rng.randrange(10)<density) for j in range(n)]
    for j in range(n):
      for i in range(j):
        if P[j]>>i&1:P[j]|=P[i]
    for score,ref in literal_words(P).items():
      R=sorted({0,len(ref)-1,*(rng.randrange(len(ref)) for _ in range(6))})
      actual=[tuple(unrank(P,score,r)) for r in R]
      assert len(actual)==len(set(actual)) and set(actual)<=ref
      queries+=len(R)
    more+=1
targets=0
for P,Q,A,z in [([0,1,0,0],3,12,4),([0,1,0,2],3,12,4),([0,0,1,2,6,0,8],15,112,32)]:
    expected=F(P,Q,A,z)
    obtained=set()
    for key,c in expected.items():
        for r in range(c):
            w=tuple(unpack(P,Q,A,z,key,r))
            assert w not in obtained
            labels=sum(1<<(v-1) for v in w); seen=0
            assert labels & Q == Q and labels & ~(Q|A) == 0
            for v in w:
                assert not(P[v-1]&labels&~seen);seen|=1<<(v-1)
            f=w[0] if w and Q>>(w[0]-1)&1 else SAT if w else EMPTY
            l=w[-1] if w and Q>>(w[-1]-1)&1 else TAG if w and z>>(w[-1]-1)&1 else SAT if w else EMPTY
            t=sum(bool(P[v-1]>>(u-1)&1) for u,v in zip(w,w[1:]))
            assert ((labels&A).bit_count(),int(bool(labels&z)),f,l,t)==key
            obtained.add(w);targets+=1
    assert len(obtained)==sum(literal(P,Q,A,z).values())
assert STATS["nonzero_extras_mode_1"] and STATS["nonzero_extras_mode_2"] and STATS["destroyed_bumps"]
print(more,queries,targets,dict(STATS))
