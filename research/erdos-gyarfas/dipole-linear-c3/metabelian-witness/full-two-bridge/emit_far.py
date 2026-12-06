from itertools import combinations
w='0101212010101202'
S=[(0,0,0,0)]
for k in w:
 s,r,z,c=S[-1]
 if k=='1':z+=1-2*s
 if k=='2':
  if not s and r:c+=1
  if s and not r:c-=1
  r^=1
 S.append((s^1,r,z,c))
assert S[-1]==S[0]
def kfmt(t):
 z,c=t[2:]
 return f'({z})' if not c else ('(c)' if not z else f'(({z})+c)')
def nd(t): return f'{"R" if t[0] else "L"} {str(bool(t[1])).lower()} (phase {kfmt(t)})'
print('''import BridgeNear

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace OrderTwoFullSlits
open OrderTwoRecover OrderTwoSlit
variable {F : Type} (A V : Rev F) (phase : ℤ → F)

theorem far_translation
    (c : ℤ)
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+c))
    (sep : ∀ i j : ℤ, -3 ≤ i-j → i-j ≤ 3 → i≠j → phase i≠phase j)
    (shift : ∀ k i j, phase i=phase j → phase (k+i)=phase (k+j))
    (far : ∀ k : ℤ, -1≤k → k≤3 → phase c≠phase k) :
    FullCycle A A V 16 := by''')
for i,e in enumerate(w):
 p,q=S[i:i+2];s,r,_,_=p
 clause='exact '
 if e=='0': clause+=('.inv (.idEdge _ _)' if s else '.idEdge _ _')
 elif (e=='2' and ((not s and not r) or(s and r))):
  clause+=('.inv (.cross0 _)' if s else '.cross0 _')
 else:
  l,h=(q,p) if s else (p,q)
  E,pr=('A','marked'+str(r)) if e=='1' else ('V','crossV')
  clause=f'have h : {E}.run (phase {kfmt(l)})=phase {kfmt(h)} := (step{E} {kfmt(l)}).trans (congrArg phase (by omega)); rw [← h]; exact '
  clause+=f'.inv (.{pr} _)' if s else f'.{pr} _'
 print(f'  have e{i} : EdgeFull A A V ({nd(p)}) ({nd(q)}) := by {clause}')
hs=[]
for i,j in combinations(range(16),2):
 p,q=S[i],S[j]
 if p[:2]!=q[:2]:continue
 z,c0=p[2:]; y,c1=q[2:]
 nm=f'h{i}_{j}';hs.append(nm)
 if c0==c1:
  assert z!=y and abs(z-y)<=3
  print(f'  have {nm} : phase {kfmt(p)} ≠ phase {kfmt(q)} := sep {_fmt if False else kfmt(p)} {kfmt(q)} (by omega) (by omega) (by omega)')
 else:
  if c0:q,p=p,q
  d,l=p[2],q[2];t=d-l
  assert -1<=t<=3
  print(f'  have {nm} : phase {kfmt(S[i])} ≠ phase {kfmt(S[j])} := by')
  print(f'    intro eq; apply far ({t}) (by omega) (by omega)')
  eq='eq' if not c0 else 'eq.symm'
  print(f'    have h := shift ({-l}) {kfmt(p)} {kfmt(q)} {eq}')
  print(f'    exact (congrArg phase (by omega : c=({-l})+{kfmt(q)})).trans (h.symm.trans (congrArg phase (by omega : ({-l}:ℤ)+{kfmt(p)}=({t}))))')
print(f'  refine ⟨{nd(S[0])},[{",".join(nd(v) for v in S[1:-1])}],rfl,?_,?_⟩')
print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(hs)+']')
print('  · exact '+''.join(f'.step e{i} (' for i in range(15))+'.edge e15'+')'*15)
print('''
theorem translation_chart_dyadic (c : ℤ)
    (stepA : ∀ k, A.run (phase k)=phase (k+1))
    (stepV : ∀ k, V.run (phase k)=phase (k+c))
    (sep : ∀ i j : ℤ, -3 ≤ i-j → i-j ≤ 3 → i≠j → phase i≠phase j)
    (shift : ∀ k i j, phase i=phase j → phase (k+i)=phase (k+j)) :
    FullCycle A A V 4 ∨ FullCycle A A V 8 ∨ FullCycle A A V 16 := by
  classical
  let nearSep : ∀ i j : Int, -2≤i-j → i-j≤2 → i≠j → phase i≠phase j :=
    fun i j lo hi h => sep i j (by omega) (by omega) h
  have adjust (j : ℤ) (hj : phase c=phase j) (k : ℤ) :
      V.run (phase k)=phase (k+j) := (stepV k).trans (shift k c j hj)
  by_cases far : ∀ j : ℤ, -1≤j → j≤3 → phase c≠phase j
  · exact Or.inr (Or.inr (far_translation A V phase c stepA stepV sep shift far))
  · push_neg at far
    obtain ⟨j,lo,hi,hj⟩ := far
    have H : j = -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases H with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (near_translation_m1 A V phase stepA (adjust _ hj) nearSep))
    · exact Or.inl (near_translation_0 A V phase stepA (adjust _ hj) nearSep)
    · exact Or.inl (near_translation_1 A V phase stepA (adjust _ hj) nearSep)
    · exact Or.inl (near_translation_2 A V phase stepA (adjust _ hj) nearSep)
    · exact Or.inr (Or.inl (near_translation_3 A V phase stepA (adjust _ hj) nearSep))

#print axioms far_translation
#print axioms translation_chart_dyadic
end OrderTwoFullSlits''')
