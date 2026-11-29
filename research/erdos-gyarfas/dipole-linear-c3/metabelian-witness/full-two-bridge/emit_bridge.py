from itertools import combinations,product
print('''import FullSlits
set_option linter.unusedSimpArgs false
namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit

variable {F : Type} (A B V : Rev F)
variable (s t : Fin 4 → F)
''')
def pos(i,typ="s"):return f'({typ} {i} : F)'
def xx(i,j,typ="s"):return f'A.run {pos(i,typ)} = {pos(j,typ)}'
def LL(r,x):return f'L {str(bool(r)).lower()} {x}'
def RR(r,x):return f'R {str(bool(r)).lower()} {x}'
for sa,ta in product([False,True],repeat=2):
 print(f'theorem bridge_rect_{int(sa)}{int(ta)}')
 print('    (hs : Function.Injective s) (ht : Function.Injective t)')
 print('    (disj : ∀ i j, s i≠t j)')
 for i in range(2):
  z=(i,i+1) if sa else (i+1,i)
  print(f'    (s{i}: {xx(*z)})')
 for i in range(3):
  z=(i,i+1) if ta else (i+1,i)
  print(f'    (t{i}: {xx(*z,typ="t")})')
 print('    (hb : B.run (s 3) = s 2) (v0 : V.run (s 0) = t 0) (v3 : V.run (s 3) = t 3) :')
 print('    FullCycle A B V 16 := by')
 names=[]
 for ty in 'st':
  for p,q in combinations(range(4),2):
   name=f'h{ty}{p}{q}';names.append(name)
   print(f'  have {name} : {ty} {p} ≠ {ty} {q} := fun h => (by decide : ({p}:Fin 4) ≠ {q}) (h{ty} h)')
   rev=f'h{ty}{q}{p}';names.append(rev)
   print(f'  have {rev} : {ty} {q} ≠ {ty} {p} := Ne.symm {name}')
 print('  have rdisj (i j : Fin 4) : t i ≠ s j := Ne.symm (disj j i)')
 paths=[]
 e=[]
 # Export transformed marked bridges and explicitly equal endpoints.
 for i in range(2):
  right=i+1 if sa else i
  l0=LL(0,pos(i)); l1=LL(0,pos(i+1));r=RR(0,pos(right))
  if not paths:paths.append(l0)
  paths.extend([r,l1])
  if sa:
   e.extend([(l0,r,f'rw [← s{i}]; exact .marked0 _'),(r,l1,'exact .inv (.idEdge _ _)')])
  else:
   e.extend([(l0,r,'exact .idEdge _ _'),(r,l1,f'rw [← s{i}]; exact .inv (.marked0 _)')])
 n=[RR(1,pos(2)),LL(1,pos(3)),RR(0,pos(3,'t'))]
 e.extend([(paths[-1],n[0],'exact .cross0 _'),(n[0],n[1],'rw [← hb]; exact .inv (.marked1 _)'),(n[1],n[2],'rw [← v3]; exact .crossV _')]);paths.extend(n)
 for i in [2,1,0]:
  l=LL(0,pos(i if ta else i+1,'t'));r=RR(0,pos(i,'t'));cur=paths[-1]
  if ta: e.extend([(cur,l,f'rw [← t{i}]; exact .inv (.marked0 _)'),(l,r,'exact .idEdge _ _')])
  else: e.extend([(cur,l,'exact .inv (.idEdge _ _)'),(l,r,f'rw [← t{i}]; exact .marked0 _')])
  paths.extend([l,r])
 n=[LL(1,pos(0)),RR(1,pos(0)),paths[0]]
 e.extend([(paths[-1],n[0],'rw [← v0]; exact .inv (.crossV _)'),(n[0],n[1],'exact .idEdge _ _'),(n[1],n[2],'exact .inv (.cross0 _)')]);paths.extend(n[:-1])
 assert len(e)==16==len(paths)
 for i,(p,q,proof) in enumerate(e):print(f'  have e{i} : EdgeFull A B V ({p}) ({q}) := by {proof}')
 print(f'  refine ⟨{paths[0]},[{",".join(paths[1:])}],rfl,?_,?_⟩')
 print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,disj,rdisj,'+','.join(names)+']')
 print('  · exact '+''.join('.step e'+str(i)+' (' for i in range(15))+'.edge e15'+')'*15)
 print(f'#print axioms bridge_rect_{int(sa)}{int(ta)}\n')
print('end OrderTwoFullSlits')
