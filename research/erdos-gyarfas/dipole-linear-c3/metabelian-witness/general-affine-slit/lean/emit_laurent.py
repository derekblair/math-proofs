from pathlib import Path
# Only definitions and literal symbol traces; the generated proof is checked independently.
pre=Path('verify.py').read_text().split('S=symbolic(W)')[0]
exec(pre)
S=symbolic(W)
assert S[-1]==S[0]
def app(k,x):
 for _ in range(abs(k)):x=f'{"T" if k>0 else "T.symm"} ({x})'
 return x
def fmt(D):
 return ' + '.join(f'({v} : ℤ) • ({app(k,"ab"[i])})' for (i,k),v in sorted(D.items()) if v) or '0'
def node(i):return f'{["L","R"][S[i][0]]} {str(bool(S[i][1])).lower()} v{i}'
pure={}; mono={}; mixedpairs={}; cells={}
for i,j in combinations(range(32),2):
 l,r=i,j
 p,q=S[l],S[r]
 if p[:2]!=q[:2]:continue
 if p[2]>q[2]:l,r=r,l; p,q=q,p
 g=q[2]-p[2]
 d=difference(p[3],q[3],p[2] if g else 0)
 if not g:
  for k in set(z for _,z in dict(d)):
   d0=Dshift(k)
   for sgn in (1,-1):
    for kind in (0,1,-1):
     cand=dict(d0)
     if kind: cand.update(Dshift(k+2,kind))
     if d==tuple(sorted((z,sgn*v) for z,v in cand.items())):
      pure[i,j]=(k,kind,sgn)
  assert (i,j) in pure,(i,j,d)
 elif g<=2 and '2' not in W[i:j]:mono[i,j]=(l,r,g)
 else:
  cells.setdefault((g,d),len(cells))
  mixedpairs[i,j]=(l,r,g,d,cells[g,d])
assert len(cells)==24
ordered=list(cells)
sims='map_add,map_sub,map_zero,map_neg,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.symm_apply_apply,zero_zsmul,zero_add,add_zero'
print('''import LaurentSupport
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace OrderTwoSlit.General
open OrderTwoRecover
variable {F : Type*} [AddCommGroup F] (T : F ≃+ F) (a b : F)
''')
print('def laurentRows : List (Nat × F) := [')
for g,d in ordered:print(f'  ({g},{fmt(dict(d))})'+(',' if (g,d)!=ordered[-1] else ']'))
print('''
set_option maxHeartbeats 0 in
theorem w32_of_laurent_avoid (x : F) (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (avoid : ∀ row ∈ laurentRows T a b, gapExpr T row.1 x ≠ row.2) :
    HasCycle (affine T a) (affine T b) 32 := by
  have hnotzero : b-a ≠ 0 := by
    intro e
    apply hmove
    rw [e,map_zero]
  have hminus := square_nonfixed T anti hmove
''')
for i,(s,r,e,D) in enumerate(S): print(f'  let v{i} : F := {app(e,"x")} + ({fmt(D)})')
for i,c in enumerate(map(int,W)):
 s,r,_,_=S[i];j=i+1
 print(f'  have e{i} : Edge (affine T a) (affine T b) ({node(i)}) ({node(j)}) := by')
 if c in (0,2):
  print(f'    have h : v{j} = v{i} := rfl')
  pr=f'Edge.{"cross0" if c==2 else "idEdge _"} v{i}'
  print(f'    rw [h]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
 else:
  k,l=(i,j) if not s else (j,i);z='ab'[r]
  print(f'    have h : T v{k}+{z}=v{l} := by simp only [v{k},v{l},{sims}] <;> abel')
  pr=f'Edge.marked{r} v{k}'
  print(f'    rw [← h]\n    exact {"Edge.inv ("+pr+")" if s else pr}')
hs=[]
for B in (pure,mono,mixedpairs):
 for i,j in B:
  hs.append(f'h{i}_{j}')
  print(f'  have h{i}_{j} : v{i} ≠ v{j} := by\n    intro he')
  if B is pure:
   k,kind,sign=pure[i,j]
   z={0:'b-a',1:'T (T (b-a))+(b-a)',-1:'(b-a)-T (T (b-a))'}[kind]
   ne={0:'hnotzero',1:'(fun h => hplus (eq_neg_of_add_eq_zero_left h))',-1:'(sub_ne_zero.mpr (Ne.symm hminus))'}[kind]
   l,r=(i,j) if sign==1 else (j,i)
   print(f'    have h0 : {app(k,z)} = 0 := by')
   print(f'      calc\n        _ = v{l}-v{r} := by simp only [v{i},v{j},{sims}] <;> abel\n        _ = 0 := sub_eq_zero.mpr {"he" if sign==1 else "he.symm"}')
   w='h0'
   for q in range(abs(k)):w=f'{"T" if k>0 else "T.symm"}.injective (by simpa only [map_zero] using {w})'
   print(f'    exact {ne} ({w})')
  elif B is mono:
   l,r,g=mono[i,j];c='ab'[S[i][1]]
   op=f'(affine T {c}).run'
   print(f'    apply {"affine_neq_fixed T" if g==1 else "affine_square_neq_fixed T anti"} {c} p{c} v{l}')
   expr=f'{op} v{l}' if g==1 else f'{op} ({op} v{l})'
   print(f'    calc\n      {expr} = v{r} := by simp only [affine,v{i},v{j},{sims}] <;> abel\n      _ = _ := {"he.symm" if i==l else "he"}')
  else:
   l,r,g,d,index=mixedpairs[i,j]
   q=-S[l][2]
   cond='he' if l==i else 'he.symm'
   print(f'    have h := congrArg (fun v : F => {app(q,"v")}) (sub_eq_zero.mpr {cond})')
   print(f'    simp only [v{l},v{r},{sims}] at h')
   print(f'    have hh : ({fmt(dict(d))})-gapExpr T {g} x=0 := by')
   print('      simp [gapExpr] <;> convert h using 1 <;> abel')
   mem='List.mem_cons_self'
   for _ in range(index):mem=f'List.mem_cons_of_mem _ ({mem})'
   print(f'    exact avoid ({g},{fmt(dict(d))}) (show ({g},{fmt(dict(d))}) ∈ laurentRows T a b from {mem}) (sub_eq_zero.mp hh).symm')
print(f'  refine ⟨{node(0)},[{",".join(map(node,range(1,32)))}],rfl,?_,?_⟩')
print('  · simp [Distinct,DistinctFrom,L,R,Prod.mk.injEq,'+','.join(hs)+']')
print('  · exact '+''.join(f'.step e{i} (' for i in range(31))+'.edge e31'+')'*31)
print('#print axioms w32_of_laurent_avoid\nend OrderTwoSlit.General')
