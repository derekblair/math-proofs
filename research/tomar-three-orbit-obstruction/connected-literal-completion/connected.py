"""All STS and base completions retaining either literal connected Tomar auxiliary."""
import json
from collections import Counter,defaultdict
from itertools import combinations,product,permutations
from signature import Fixed,bit,lowbits
from search import PG,LINE,chart,GOOD,compatible
def phase0(path,k):
 w=json.load(open(path)); B=[list(map(tuple,w['T'][9*i:9*i+9]))for i in range(13)]
 assert Counter(e for C in B for t in C for e in combinations(t,2))==Counter(combinations(range(27),2))
 A=[tuple(sorted((tuple(sorted(tuple(w['T'][b])for b in C))for C in aux)))for aux in w['cert']]
 R=A[k]
 S=tuple(sorted({t for C in R for t in C}));assert len(S)==81
 P0=tuple(sorted(set(combinations(range(27),2))-{e for t in S for e in combinations(t,2)}))
 P={e:i for i,e in enumerate(P0)}
 assert len(P)==108 and all(sum(p in e for e in P0)==8 for p in range(27))
 T0=[t for t in combinations(range(27),3) if all(e in P for e in combinations(t,2))]
 T=[(t,sum(bit(x)for x in t),sum(bit(P[e])for e in combinations(t,2)))for t in T0]
 C=[[]for x in range(27)]
 for t,j,k0 in T:
  for p in t:C[p].append((t,j,k0))
 def pc(U,P,A):
  if not U:yield (P,tuple(sorted(A)));return
  Q=min(([v for v in C[p] if v[1]&U==v[1]]for p in lowbits(U)),key=len)
  for t,j,k0 in Q:
   yield from pc(U^j,P|k0,(*A,t))
 poses=list(pc((1<<27)-1,0,()))
 assert len(poses)==len(set(poses))
 Z=[[]for _ in range(108)]
 for p,a in poses:
  for i in lowbits(p):Z[i].append((p,a))
 def pack(U,A):
  if not U:yield tuple(sorted(A));return
  D=min(([v for v in Z[p]if v[0]&U==v[0]]for p in lowbits(U)),key=len)
  for u,p in D:yield from pack(U^u,(*A,p))
 systems=list(pack((1<<108)-1,()))
 assert len(set(systems))==len(systems)
 # The known STS is one omitted-side partition; determine retained-side grouping as well.
 original=tuple(sorted(tuple(sorted(C))for C in B if C[0] not in S))
 assert original in systems and len(original)==4
 return R,S,T0,poses,systems,original,A

def chartify(masks):
 target=chart([set(lowbits(k))for k in masks])
 for ids in permutations(range(13),len(masks)):
  L=[LINE[i]for i in ids]
  if chart(L)!=target:continue
  N=[PG[i]for i in ids];X=[None]*13
  G={tuple(i for i,m in enumerate(masks) if m>>j&1)for j in range(13)}
  for sig in G:
   A=[j for j in range(13)if tuple(i for i,m in enumerate(masks)if m>>j&1)==sig]
   B=[j for j in range(13)if tuple(i for i,ell in enumerate(L)if j in ell)==sig]
   for c,p in zip(A,B):X[c]=PG[p]
  assert all(x is not None for x in X)
  return X,N
 return None

def edges(R):
 return sum(bit(117*a+b)for row in R for a,b in combinations(sorted(row),2))

def components(T,B,m):
 E=[set()for _ in range(27)]
 for r in lowbits(m):
  for b in B[r]:
   for x in T[b]:E[x].update(T[b])
 U=set(range(27)); answer=[]
 while U:
  S=set();Q=[min(U)]
  for p in Q:
   if p in S:continue
   S.add(p);Q+=sorted(E[p]-S)
  U-=S;answer.append(len(S))
 return tuple(sorted(answer))

def main(path='PAIR-CONNECTED.json'):
 for k in range(2):
  R,S,T0,poses,systems,original,A=phase0(path,k)
  cache={}; bases=0; live=0; liveT=set(); triples=0; fours=0; true2=0
  stats=Counter(); sub=Counter(); profiles=Counter(); literal=defaultdict(set); live_masks=Counter(); controls={}; originalT=tuple(sorted(sum(original,())))
  witnesses=[]; terminals=[]
  for inside in systems:
   T_in=tuple(sorted(sum(inside,())))
   if T_in not in cache:
    T=sorted((*T_in,*S));IX={t:i for i,t in enumerate(T)}
    Rids=[[IX[t]for t in C]for C in R]
    F=Fixed(T,[Rids]);EC=F.classes(F.sigs[(0,)])
    G=list(F.split(F.sigs[(0,)],EC));C=F.classes(range(117))
    # Every extra line uses three omitted-side (not-retained) blocks per class.
    C=[q for q in C if sum(T[b] not in S for b in q)==3]
    cache[T_in]=T,IX,Rids,F,G,C
   T,IX,Rids,F,G,C=cache[T_in]
   assert len(G)==2
   tot=Counter()
   for G0 in G:
    bases+=1
    B=tuple(tuple(sorted(IX[t]for t in D))for D in inside)+G0
    own={b:i for i,C0 in enumerate(B)for b in C0}
    rows=defaultdict(list)
    for Q in C:
     cand=sum(bit(z)for z in {own[b]for b in Q})
     if cand.bit_count()!=9 or (cand&15).bit_count()!=3:continue
     rows[cand].append(Q)
    found=[]
    for rm,P in rows.items():
     if len(P)<9:continue
     U=sum((list(B[r])for r in lowbits(rm)),[])
     V=[(X,edges(X))for X in F.split(U,P)]
     if V:found.append((8191^rm,V))
    found.sort()
    live_masks[len(found)]+=1
    if not found:continue
    live+=1;liveT.add(T_in)
    true2+=sum(len(V)for m,V in found)
    typ='original' if T_in==originalT else 'altered'
    tot['live_bases']+=1
    tot['new_lines']+=sum(len(V)for m,V in found)
    def save(om,RR):
     chartD=chartify((15,*om))
     assert chartD is not None
     X,N=chartD
     return dict(parallel=[[T[b]for b in C0]for C0 in B],labels=X,lines=N,
                 orthogonal=[R,*[[[T[q]for q in cls]for cls in R0]for R0 in RR]],
                 original=T_in==originalT,retained=k)
    for m,V in found:
     tag=components(T,B,m)
     profiles[tag]+=len(V)
     for Xa,_ in V:literal[tag].add(tuple(sorted(tuple(sorted(T[b] for b in row))for row in Xa)))
     tag=str(tag)
     if tag not in controls:controls[tag]=save([m],[V[0][0]])
    if typ not in controls:
     m,X=found[0];controls[typ]=save([m],[X[0][0]])
    for (m,X),(n,Y) in combinations(found,2):
     diagnostics=[]
     for (a,P),(b,Q) in product(X,Y):
      if P&Q:
       x,y=next((x,y)for x in a for y in b if len(set(x)&set(y))>=2)
       diagnostics.append((x,y))
     terminals.append(dict(masks=[m,n],counts=[len(X),len(Y)],common=(m&n).bit_count(),conflicts=diagnostics))
     if (m&n).bit_count()!=1:continue
     for (a,P),(b,Q) in product(X,Y):
      if P&Q:continue
      triples+=1;tot['triples']+=1
      shape='concurrent' if (m&n&15) else 'triangle'
      sub[shape]+=1
      if shape not in controls:controls[shape]=save([m,n],[a,b])
      for o,Z in found:
       if o<=n or (o&m).bit_count()!=1 or (o&n).bit_count()!=1:continue
       for c,W in Z:
        if (P|Q)&W:continue
        fours+=1;tot['relaxed_fours']+=1
        if chart([set(lowbits(z))for z in (15,m,n,o)]) in GOOD:
         v=save([m,n,o],[a,b,c]);witnesses.append(v)
         print('FOUND FOUR',k,m,n,o,flush=True)
   stats.update({typ+'_'+i:v for i,v in tot.items()})
  print('retained',k,'missing_triangles',len(T0),'omitted_cs',len(poses),'omitted_partitions',len(systems),
        'STS_completions',len(cache),'bases',bases,'live_STS',len(liveT),'live_bases',live,
        'added_line_resolutions',true2,'true_triples',triples,'relaxed_fours',fours,'actual_fours',len(witnesses))
  print('retained',k,'breakdown',dict(stats),'added_graph_profiles',dict(profiles),'triple_shapes',dict(sub),'live_mask_histogram',dict(live_masks),'distinct literal partners',{k:len(v)for k,v in literal.items()},flush=True)
  assert not witnesses
  with open(f'CONTROLS{k}.json','w')as out:json.dump(controls,out,separators=(',',':'))
  with open(f'TERMINALS{k}.json','w')as out:json.dump(terminals,out,separators=(',',':'))

if __name__=='__main__':
 import sys
 main(sys.argv[1] if len(sys.argv)>1 else 'PAIR-CONNECTED.json')
