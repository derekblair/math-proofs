import MathProofs.TomarPencil.ColumnCases

/-! Decode the charged types on a board. The order of the three packets
and the assignment of group names are local to a test. -/
namespace TomarPencil.Board
open Finset Patterns Columns
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {T : Test}

structure Frame (B : Board P L) (T : Test) where
  h : B.Sieved
  p : Fin 3
  q : Fin 3
  r : Fin 3
  order : (p,q,r) ∈ orders
  U : Finset P
  V : Finset P
  W : Finset P
  parts : B.parts = {U,V,W}
  codes : T.codes = (B.signature (p,q,r) U,B.signature (p,q,r) V,B.signature (p,q,r) W)

namespace Frame
variable (F : B.Frame T) {x y : P} {S : Finset P}

theorem diff : F.p ≠ F.q ∧ F.p ≠ F.r ∧ F.q ≠ F.r := different _ F.order
theorem u : F.U ∈ B.parts := by simp [F.parts]
theorem v : F.V ∈ B.parts := by simp [F.parts]
theorem w : F.W ∈ B.parts := by simp [F.parts]

theorem apart : F.U ≠ F.V ∧ F.U ≠ F.W ∧ F.V ≠ F.W := by
  have t := F.h.valid.three
  rw [F.parts] at t
  refine ⟨?_,?_,?_⟩ <;> intro e <;> rw [e] at t <;> simp at t <;> grind

def idx (x : P) : ℕ := if x ∈ F.U then 0 else if x ∈ F.V then 1 else 2

def mark (x : P) : Mark := (F.idx x,weight (B.deficit F.p x) (B.deficit F.q x) (B.deficit F.r x))

theorem iu (a : x ∈ F.U) : F.idx x = 0 := by simp [idx,a]
theorem iv (a : x ∈ F.V) : F.idx x = 1 := by
  have n := disjoint_left.mp (F.h.valid.disj F.v F.u F.apart.1.symm) a
  simp [idx,n,a]
theorem iw (a : x ∈ F.W) : F.idx x = 2 := by
  have n := disjoint_left.mp (F.h.valid.disj F.w F.u F.apart.2.1.symm) a
  have t := disjoint_left.mp (F.h.valid.disj F.w F.v F.apart.2.2.symm) a
  simp [idx,n,t]

theorem constant (hs : S ∈ B.parts) (a : x ∈ S) (b : y ∈ S) : F.idx x = F.idx y := by
  rw [F.parts,mem_insert,mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl | rfl
  · exact (F.iu a).trans (F.iu b).symm
  · exact (F.iv a).trans (F.iv b).symm
  exact (F.iw a).trans (F.iw b).symm

theorem indices (a : x ∈ B.Z) (b : y ∈ B.Z) (c : B.Cross x y) : F.idx x ≠ F.idx y := by
  have split (z) (hz : z ∈ B.Z) : z ∈ F.U ∨ z ∈ F.V ∨ z ∈ F.W := by
    rw [F.h.valid.union_eq F.parts,mem_union,mem_union] at hz
    tauto
  rcases split _ a with i|i|i <;> rcases split _ b with j|j|j
  all_goals first
    | exact (c _ F.u i j).elim
    | exact (c _ F.v i j).elim
    | exact (c _ F.w i j).elim
    | simp [F.iu i,F.iv j]
    | simp [F.iu i,F.iw j]
    | simp [F.iv i,F.iu j]
    | simp [F.iv i,F.iw j]
    | simp [F.iw i,F.iu j]
    | simp [F.iw i,F.iv j]

theorem label (a : x ∈ B.Z) : (F.mark x).2 ∈ labels := by
  have s := F.h.three a
  rw [three_indices F.diff.1 F.diff.2.1 F.diff.2.2,sum_insert (by simp [F.diff.1,F.diff.2.1]),
    sum_insert (by simp [F.diff.2.2]),sum_singleton,← add_assoc] at s
  exact label_mem (F.h.bound _ a) (F.h.bound _ a) (F.h.bound _ a) s

theorem digits (a : x ∈ B.Z) : first (F.mark x) = B.deficit F.p x ∧
    second (F.mark x) = B.deficit F.q x ∧ third (F.mark x) = B.deficit F.r x := by
  have t : ∀ i j k : Fin 3, first (0,weight i j k) = i ∧
      second (0,weight i j k) = j ∧ third (0,weight i j k) = k := by decide +kernel
  exact t ⟨_,Nat.lt_succ_of_le (F.h.bound _ a)⟩ ⟨_,Nat.lt_succ_of_le (F.h.bound _ a)⟩
    ⟨_,Nat.lt_succ_of_le (F.h.bound _ a)⟩

theorem signature3 (a b c : P) (i : a ≠ b) (j : a ≠ c) (k : b ≠ c) :
    B.signature (F.p,F.q,F.r) {a,b,c} =
      (F.mark a).2 + (F.mark b).2 + (F.mark c).2 := by
  rw [signature,sum_insert (by simp [i,j]),sum_insert (by simp [k]),sum_singleton,← add_assoc]
  rfl

theorem perm {g : ℕ} (hs : S ∈ B.parts) (hg : ∀ x ∈ S, F.idx x = g) :
    (group g (B.signature (F.p,F.q,F.r) S)).Perm (S.toList.map F.mark) := by
  obtain ⟨a,b,c,i,j,k,e⟩ := card_eq_three.mp (F.h.valid.part _ hs).1
  have ha : a ∈ S := by simp [e]
  have hb : b ∈ S := by simp [e]
  have hc : c ∈ S := by simp [e]
  have sub := (F.h.valid.part _ hs).2
  have z := decode_mem _ (F.label (sub ha)) _ (F.label (sub hb)) _ (F.label (sub hc))
  have per : S.toList.Perm [a,b,c] := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) (by simp [i,j,k])).mpr
    intro x
    simp [e]
  apply List.Perm.trans _ (per.map F.mark).symm
  rw [e,F.signature3 a b c i j k]
  have ma : F.mark a = (g,(F.mark a).2) := Prod.ext (hg a ha) rfl
  have mb : F.mark b = (g,(F.mark b).2) := Prod.ext (hg b hb) rfl
  have mc : F.mark c = (g,(F.mark c).2) := Prod.ext (hg c hc) rfl
  simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at z
  simp only [List.map_cons,List.map_nil]
  conv_rhs => rw [ma,mb,mc]
  rcases z with z|z|z|z|z|z <;> simp only [group,readPart,z,List.map_cons,List.map_nil]
  · exact List.Perm.refl _
  · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · exact List.Perm.swap _ _ _
  · exact (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
  · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · exact (List.Perm.swap _ _ _).trans
      ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))

end Frame
end TomarPencil.Board
