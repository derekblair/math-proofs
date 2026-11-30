from skeleton import *
import contextlib,sys
def mask(F):return sum(1<<I[e]for e in F)
cuts=[mask([e for e in E if v in e])for v in V[1:]]
def basis(rows):
 R={}
 for m in rows:
    while m:
       i=m.bit_length()-1
       if i in R:m^=R[i]
       else:R[i]=m;break
 return tuple(sorted(R.values(),reverse=True))
def red(x,W):
 for w in W:
    if x>>(w.bit_length()-1)&1:x^=w
 return x
def occurrences(S):
 L={e:[j for j,i in enumerate(S)if e in M[i][1]]for e in E}
 assert all(len(v)==2 for v in L.values())
 return L
def lift(S,O,z):
 F=[]
 for j,i in enumerate(S):
    L,T=M[i];B=[(2*u,2*u+1)for u in L]
    for u,v in T:
       b=(z>>I[u,v]&1)^(j!=O[u,v][0])
       B.extend(((2*u,2*v+b),(2*u+1,2*v+(b^1))))
    F.append(tuple(sorted(B)))
 assert sorted(e for m in F for e in m)==list(combinations(range(12),2))
 return tuple(sorted(F))
def run():
 for k,(tag,S,q) in enumerate(types()):
    O=occurrences(S)
    ds=[mask(M[i][1])for i in set(S)if S.count(i)==2]
    assert all(len(M[i][0])==0 for i in set(S)if S.count(i)==2)
    W=basis(cuts+ds)
    A=[]
    for p,T in zip(ALL,P):
       if tuple(sorted(T[i]for i in S))!=S:continue
       perm={k:S.index(T[i])+k-S.index(i)for k,i in enumerate(S)}
       t=[];off=0
       for e in E:
          e2=tuple(sorted(p[x]for x in e));t.append(1<<I[e2])
          if perm[O[e][0]]!=O[e2][0]:off|=1<<I[e2]
       A.append((t,off))
    assert len(A)*q==720
    hist=collections.Counter()
    ker= len(W)!=5+len(ds)
    if not ker:
       Q={red(z,W)for z in range(32768)}
       while Q:
          z=min(Q);images=set()
          for t,off in A:
             h=z;y=off
             while h:
                low=h&-h;h^=low;y^=t[low.bit_length()-1]
             images.add(red(y,W))
          assert z in images and images<=Q and len(A)%len(images)==0
          Q-=images;s=len(A)//len(images);hist[s]+=1
          if s==1:yield k,lift(S,O,z)
    print(k,tag,q,len(ds),len(W),len(A),ker,dict(sorted(hist.items())),file=sys.stderr)
if __name__=='__main__':
 out=sys.stdout
 with contextlib.redirect_stdout(sys.stderr):
    F=list(run())
 print('free',len(F),file=sys.stderr)
 for k,f in F: print(k,*(u for m in f for e in m for u in e))
