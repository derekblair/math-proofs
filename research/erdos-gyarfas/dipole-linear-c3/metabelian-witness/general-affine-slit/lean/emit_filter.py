from pathlib import Path
exec(Path('emit_laurent.py').read_text().split("print('''import LaurentSupport")[0])
ag=[(-1,-1),(2,-3),(1,-3),(-1,-2),(-2,-1),(0,-3)]
counts=[3,1,1,2,1,1]
C=[[(g,d) for g,d in ordered if aug(d)==a] for a in ag]
assert list(map(len,C))==counts
def expr(g,d):return f'({g},{fmt(dict(d))})'
def group(k):
 if counts[k]==1:return expr(*C[k][0])
 return f'(fun j : Fin {counts[k]} => [{",".join(expr(*t) for t in C[k])}][j])'
G=' '.join(group(k) for k in range(6))
cond=['P a = -P b','P a+P a=P b+P b+P b','P a=P b+P b+P b','P a= -(P b+P b)','P b= -(P a+P a)','P b+P b+P b=0']
print('''import LaurentTape
import LaurentBudget
import Mathlib.Tactic.FinCases

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace OrderTwoSlit.General
open OrderTwoRecover
variable {F Q : Type*} [AddCommGroup F] [AddCommGroup Q]
variable (T : F ≃+ F) (P : F →+ Q) (a b : F)

noncomputable def activeLaurentRows : List (Nat × F) :=
  weightedRows (P a) (P b) TARGETS

theorem activeLaurent_good_gap (row : Nat × F)
    (h : row ∈ activeLaurentRows T P a b) : row.1=1 ∨ row.1=2 ∨ row.1=3 := by
  classical
  simp only [activeLaurentRows,weightedRows,List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
'''.replace('TARGETS',G),end='')
for k,c in enumerate(counts):
 print('  · split at h')
 proof=['Or.inr (Or.inl rfl)','Or.inl rfl','Or.inr (Or.inl rfl)','Or.inr (Or.inr rfl)','Or.inr (Or.inr rfl)','Or.inr (Or.inr rfl)'][k]
 if c==1:
  print('    · have he := List.mem_singleton.mp h; rw [he]; exact '+proof)
 else:
  print('    · obtain ⟨j,hj⟩ := List.mem_ofFn.mp h; rw [← hj]; fin_cases j <;> exact '+proof)
 print('    · exact False.elim (List.not_mem_nil h)')
print('''
theorem activeLaurent_bound
    (ha : P a≠0) (hb : P b≠0) (half : Function.Injective (fun z : Q => z+z))
    (nr : P a ≠ P b + P b) : (activeLaurentRows T P a b).length < 5 := by
  unfold activeLaurentRows
  rw [weightedRows_length]
  exact Nat.lt_succ_of_le (weighted_count_le_four _ _ ha hb half nr)

set_option maxHeartbeats 0 in
theorem collision_in_active (hP : ∀ x, P (T x)=P x)
    (ha : P a≠0) (hb : P b≠0) (half : Function.Injective (fun z : Q => z+z))
    (nr1 : P a ≠ P b + P b) (nr2 : P b ≠ P a + P a) (x : F)
    (row : Nat × F) (hm : row ∈ laurentRows T a b)
    (he : gapExpr T row.1 x = row.2) : row ∈ activeLaurentRows T P a b := by
  classical
  have hi (z : F) : P (T.symm z)=P z := ((hP (T.symm z)).symm.trans (congrArg P (T.apply_symm_apply z)))
  have hzero : P row.2 = 0 := by
    rw [← he]
    by_cases h1 : row.1=1
    · simp [gapExpr,h1,map_sub,hP]
    · by_cases h2 : row.1=2 <;> simp [gapExpr,h1,h2,map_sub,hP]
  have ha2 : P a+P a ≠ 0 := fun h => ha (half (by simpa using h))
  have hb2 : P b+P b ≠ 0 := fun h => hb (half (by simpa using h))
  simp only [laurentRows,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with BRANCHES
'''.replace('BRANCHES',' | '.join('rfl' for _ in ordered)),end='')
for g,d in ordered:
 u,v=aug(d)
 h=f'({u} : ℤ) • P a + ({v} : ℤ) • P b'
 print(f'  · have hh : {h} = 0 := by')
 print(f'      calc\n        _ = P ({fmt(dict(d))}) := by simp only [map_add,map_zsmul,map_zero,zero_zsmul,hP,hi] <;> abel\n        _ = 0 := hzero')
 if (u,v) in ag:
  k=ag.index((u,v)); m=C[k].index((g,d))
  print(f'    have h : {cond[k]} := by')
  if k!=5:
   sg=1 if k in [1,2] else -1
   y=h if sg==1 else '-('+h+')'
   print('      apply sub_eq_zero.mp')
   print(f'      calc\n        _ = {y} := by abel\n        _ = 0 := by rw [hh] <;> simp')
  else:
   print(f'      calc\n        _ = -({h}) := by simp only [zero_zsmul,zero_add] <;> abel\n        _ = 0 := by rw [hh,neg_zero]')
  print('    simp only [activeLaurentRows,weightedRows,List.mem_append,if_pos h]')
  p=(f'List.mem_ofFn.mpr ⟨⟨{m},by decide⟩,rfl⟩' if counts[k]>1 else 'List.mem_cons_self')
  print('    exact '+'Or.inl ('*(5-k)+('Or.inr (' if k else '')+p+')'*(5-k+(k>0)))
 elif (u,v) in [(1,-2),(-2,1)]:
  k=0 if u==1 else 1
  nr='nr1' if k==0 else 'nr2'
  print(f'    exfalso; apply {nr}; apply sub_eq_zero.mp')
  print(f'    calc\n      _ = {h} := by abel\n      _ = 0 := hh')
 else:
  i='a' if u else 'b';p=u or v
  print(f'    exfalso; apply h{i}'+('2' if abs(p)==2 else ''))
  print(f'    calc\n      _ = '+(h if p>0 else f'-({h})')+' := by simp only [zero_zsmul,zero_add,add_zero] <;> abel')
  print('      _ = 0 := by rw [hh] <;> simp')
print('''
theorem c32_five_third_displacements
    (anti : antiFree T)
    (pa : ∀ y, difference T y ≠ a) (pb : ∀ y, difference T y ≠ b)
    (hmove : T (b-a) ≠ b-a) (hplus : T (T (b-a)) ≠ -(b-a))
    (half : Function.Injective (fun z : F ⧸ (differenceHom T).range => z+z))
    (nr1 : qdiff T a ≠ qdiff T b + qdiff T b)
    (nr2 : qdiff T b ≠ qdiff T a + qdiff T a)
    (start : Fin 5 → F) (hinj : Function.Injective (fun i => gapExpr T 3 (start i))) :
    HasCycle (affine T a) (affine T b) 32 := by
  let P := qdiff T
  have ha := qdiff_nonzero_of_proper T a pa
  have hb := qdiff_nonzero_of_proper T b pb
  obtain ⟨i,hi⟩ := avoid_list_by_third T anti (activeLaurentRows T P a b)
    (activeLaurent_bound T P a b ha hb half nr1) (activeLaurent_good_gap T P a b) start hinj
  apply w32_of_laurent_avoid T a b (start i) anti pa pb hmove hplus
  intro row hr he
  exact hi row (collision_in_active T P a b (invariant_qdiff T) ha hb half nr1 nr2 _ row hr he) he

#print axioms collision_in_active
#print axioms c32_five_third_displacements
end OrderTwoSlit.General''')
