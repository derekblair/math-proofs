from skeleton import *
import sys
CYC=(((0,1,2,3,4,5),),((0,1,2),(3,4,5)))
def edges(C):return tuple(sorted(tuple(sorted((u,v)))for L in C for u,v in zip(L,L[1:]+L[:1])))
def pack():
 for R in (V,):yield (ID[R,()],)
 for R in combinations(V,4):
    S=tuple(y for y in V if y not in R)
    for F in pairings(R):yield tuple(sorted((ID[R,(S,)],ID[S,F])))
 for B0 in matchings:
    for z in product(*[tuple(ID[L,F]for F in pairings(tuple(x for x in V if x not in L)))for L in B0]):
       yield tuple(sorted(z))
def types9(alt=False):
 for label,C in enumerate(CYC):
    CE=edges(C);cap=[2-int(e in CE)for e in E]
    H=[(p,T)for p,T in zip(ALL,P) if tuple(sorted(tuple(sorted(p[u]for u in e))for e in CE))==CE]
    raw=[]
    for L in pack():
       n=cap.copy()
       for i in L:
          for e in M[i][1]:n[I[e]]-=1
       if min(n)<0:continue
       for R in (tails_alt(tuple(n)) if alt else tails(tuple(n))):
          S=tuple(sorted(L+R));assert len(S)==9;raw.append(S)
    R=set(raw);assert len(R)==len(raw)
    ans=[]
    while R:
       S=min(R);O={tuple(sorted(T[i]for i in S))for p,T in H};assert O<=R;R-=O
       A=[p for p,T in H if tuple(sorted(T[i]for i in S))==S]
       assert len(A)*len(O)==len(H)
       ans.append((S,A,len(O)))
    print('shape',label,'raw',len(raw),'types',len(ans),file=sys.stderr)
    for s,A,n in ans:yield label,C,CE,s,A,n
if __name__=='__main__': list(types9())
