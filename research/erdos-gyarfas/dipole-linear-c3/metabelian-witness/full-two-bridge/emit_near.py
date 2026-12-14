from itertools import combinations
cases=[(-1,'01010212'),(0,'0202'),(1,'0212'),(2,'1212'),(3,'01012021')]
print('''import BridgeGauge

set_option linter.unusedSimpArgs false
namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit
variable {F : Type} (A V : Rev F) (phase : Int → F)
''')
def nd(t):
 s,r,k=t
 return f'{"R" if s else "L"} {str(bool(r)).lower()} (phase ({k}))'
for c,w in cases:
 S=[(0,0,0)];eds=[]
 for i,x in enumerate(w):
  s,r,k=S[-1];t=r;z=k
  if x=='1':z+=1-2*s
  if x=='2':
   if not s and r:z+=c
   if s and not r:z-=c
   t^=1
  S.append((1-s,t,z))
  e=''
  if x=='0':e=f'exact {".inv (" if s else ""}.idEdge _ _'+(')' if s else '')
  elif x=='1':
   kn=k if not s else z
   nxt=z if not s else k
   e=f'have h : A.run (phase ({kn}))=phase ({nxt}) := stepA ({kn}); rw [← h]; exact '+('.inv (.marked'+str(r)+' _)' if s else '.marked'+str(r)+' _')
  elif (not s and not r) or (s and r):e='exact '+('.inv (.cross0 _)' if s else '.cross0 _')
  else:
   kn=k if not s else z;nxt=z if not s else k
   edge=f'EdgeFull.crossV (A:=A) (B:=A) (V:=V) (phase ({kn}))'
   e=f'have h : V.run (phase ({kn}))=phase ({nxt}) := stepV ({kn}); simpa only [h] using '+('EdgeFull.inv ('+edge+')' if s else '('+edge+')')
  eds.append(e)
 assert S[0]==S[-1]
 n={-1:'m1'}.get(c,str(c))
 print(f'''theorem near_translation_{n}
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+({c})))
    (sep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j) :
    FullCycle A A V {len(w)} := by''')
 for i,e in enumerate(eds):print(f'  have e{i} : EdgeFull A A V ({nd(S[i])}) ({nd(S[i+1])}) := by {e}')
 hs=[]
 for i,j in combinations(range(len(w)),2):
  if S[i][:2]!=S[j][:2]:continue
  a,b=S[i][2],S[j][2]
  assert 0<abs(a-b)<=2
  name=f'h{i}{j}';hs.append(name)
  print(f'  have {name} : phase ({a}) ≠ phase ({b}) := sep ({a}) ({b}) (by decide) (by decide) (by decide)')
 print(f'  refine ⟨{nd(S[0])},[{",".join(nd(v) for v in S[1:-1])}],rfl,?_,?_⟩')
 print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq'+''.join(','+x for x in hs)+']')
 print('  · exact '+''.join(f'.step e{i} (' for i in range(len(w)-1))+f'.edge e{len(w)-1}'+')'*(len(w)-1))
 print(f'#print axioms near_translation_{n}')
print('end OrderTwoFullSlits')
