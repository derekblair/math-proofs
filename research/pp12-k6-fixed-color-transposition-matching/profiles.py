from doubled import *
import sys
def gauge_rows(x):
    m=[sum(1<<I[e]for e in E if i in e)for i in range(1,6)]
    m += [sum(1<<I[e]for e in M)for M,n in zip(matchings,x)if n==2]
    piv={}
    for z in m:
       while z:
          j=z.bit_length()-1
          if j in piv:z^=piv[j]
          else:piv[j]=z;break
    return tuple(sorted(piv.values(),reverse=True))
def reduce(z,r):
    for a in r:
        if z>>(a.bit_length()-1)&1:z^=a
    return z
def affine(x):
    seq=tuple(i for i in range(15)for _ in range(x[i]))
    occurrences={e:[j for j,i in enumerate(seq)if e in matchings[i]]for e in E}
    assert all(len(L)==2 for L in occurrences.values())
    actions=[]
    for p,perm in zip(permutations(V),P):
       if any(x[i]!=x[perm[i]]for i in range(15)):continue
       order={j:seq.index(perm[i])+j-seq.index(i) for j,i in enumerate(seq)}
       bitperm=[]
       off=0
       for e in E:
          f=tuple(sorted(p[i]for i in e))
          j=I[f]
          bitperm.append(1<<j)
          if order[occurrences[e][0]]!=occurrences[f][0]:off^=1<<j
       actions.append((p,tuple(bitperm),off))
    return seq,occurrences,actions
def fit(seq,occ,z):
    fixed=tuple((2*i,2*i+1)for i in V)
    F=[fixed]
    for i,j in enumerate(seq):
       L=[]
       for e in matchings[j]:
          a,b=e
          t=(z>>I[e]&1)^(i!=occ[e][0])
          L.extend(((2*a,2*b+t),(2*a+1,2*b+(t^1))))
       F.append(tuple(sorted(L)))
    assert sorted(e for M in F for e in M)==list(combinations(range(12),2))
    return tuple(sorted(F))
def run():
    for kind,(x,orbit) in enumerate(parts()):
       seq,occ,A=affine(x)
       assert len(A)*orbit==720
       W=gauge_rows(x)
       # All five independent gauge degrees survive modulo duplicate-row exchanges.
       assert len(W)==5+x.count(2)
       Q={reduce(z,W)for z in range(1<<15)}
       def act(z,bitperm,a):
           while z:
               b=z&-z;z^=b;a^=bitperm[b.bit_length()-1]
           return reduce(a,W)
       H=collections.Counter()
       while Q:
           z=min(Q);O={act(z,T,c)for _,T,c in A}
           assert z in O and O<=Q and len(A)%len(O)==0
           Q-=O
           s=len(A)//len(O);H[s]+=1
           if s==1:
             yield kind,fit(seq,occ,z)
       print(kind,'profile classes',1<<(15-len(W)),'skeleton maps',len(A),'stabilizers',dict(sorted(H.items())),file=sys.stderr)
if __name__=='__main__':
    # parts() prints its public census to stdout; route those lines to stderr.
    import contextlib
    out=sys.stdout;buf=[]
    class Side:
        def write(self,t):
            sys.stderr.write(t)
    with contextlib.redirect_stdout(Side()):
       buf=list(run())
    print('free representatives',len(buf),file=sys.stderr)
    for kind,F in buf:
       print(kind,*(u for M in F for e in M for u in e))
