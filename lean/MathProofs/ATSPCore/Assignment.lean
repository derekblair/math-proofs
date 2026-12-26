import MathProofs.ATSPCore.Locks
import MathProofs.ATSPCore.Machine

/-! Reduction to ordinary signed minimum-weight perfect matching.
A disabled option contributes no edge. The two cost minima in a fixed
branch use disjoint decision variables. -/
noncomputable section
namespace ATSPCore
open Finset
open scoped Classical
variable {V I : Type}

/-- Specifying charges only for the rows of the square instance avoids
a sentinel weight and places no restrictions on integers off the instance. -/
def Perfect (R U : Finset V) (price : V → V → Option ℤ) (c : ℤ) :=
  ∃ (f : V → V) (d : V → ℤ), Bij f R U ∧
    (∀ x ∈ R, price x (f x) = some (d x)) ∧ (∑ x ∈ R, d x) ≤ c

variable [Fintype I] (N : Network V I) (P : Parts V) (A : Finset I)
  (H : Finset V) (r : V → Option I) (t : V → V)

def edgeCost (x y : V) := Word.best univ fun o =>
  if Eligible N P A H r t x y o then some (N.charge x y o) else none

lemma edge_iff (x y : V) (b : ℤ) :
    Word.Le (edgeCost N P A H r t x y) b ↔
      ∃ o, Eligible N P A H r t x y o ∧ N.charge x y o ≤ b := by
  rw [edgeCost,Word.le_best]
  simp only [mem_univ,true_and]
  apply exists_congr
  intro o
  by_cases e : Eligible N P A H r t x y o <;> simp [e,Word.Le]

variable {N P A H r t} {B : Finset (V × V)} {W : Finset (I × I)}
  {S : Finset V} {E : V → V → Prop} {D w : V → V → ℤ} {L : ℕ} {c : ℤ}

theorem matching_sound (l : Locks P A W B L H r t)
    (h : Perfect P.R P.U (edgeCost N P A H r t) c) : Assigned N P A W B c := by
  obtain ⟨f,d,a,e,sum⟩ := h
  have localChoice (x : V) (hx : x ∈ P.R) :
      ∃ o, Eligible N P A H r t x (f x) o ∧ N.charge x (f x) o ≤ d x :=
    (edge_iff ..).mp ⟨d x,e _ hx,le_rfl⟩
  choose! o ok le using localChoice
  let m := fun x => if x ∈ P.R then o x else none
  have eq (x : V) (hx : x ∈ P.R) : m x = o x := ite_eq_left hx
  have valid (x : V) (hx : x ∈ P.R) : Eligible N P A H r t x (f x) (m x) := by
    rw [eq x hx]
    exact ok x hx
  obtain ⟨mat,act,forced⟩ := l.apply a (fun x hx => ite_eq_right hx) valid
  refine ⟨m,f,mat,act,forced,le_trans ?_ sum⟩
  apply sum_le_sum
  intro x hx
  rw [eq _ hx]
  exact le _ hx

variable [Fintype V]

theorem matching_iff (shape : P.Shape S L) (hd : starts E S (L+1) = ∅) :
    Assigned (N.overlay w S E D) P A W B c ↔
      ∃ H r t, Locks P A W B L H r t ∧
        Perfect P.R P.U (edgeCost (N.overlay w S E D) P A H r t) c := by
  refine ⟨?_,fun ⟨_,_,_,l,h⟩ => matching_sound l h⟩
  rintro ⟨m,f,h,a,links,sum⟩
  obtain ⟨K,l⟩ := lock_exists shape hd h a links
  let M := N.overlay w S E D
  have costs (x : V) (hx : x ∈ P.R) :
      Word.Le (edgeCost M P A K m f x (f x)) (M.charge x (f x) (m x)) := by
    apply (edge_iff ..).mpr
    exact ⟨m x,⟨h.valid x hx,h.chain x hx,fun i e => (a i).mpr ⟨x,e⟩,fun _ => ⟨rfl,rfl⟩⟩,le_rfl⟩
  unfold Word.Le at costs
  choose! d hd' le using costs
  exact ⟨K,m,f,l,f,d,h.bij,hd',(sum_le_sum le).trans sum⟩

def Hybrid (N : Network V I) (S : Finset V) (L k : ℕ) (z : ℤ) :=
  ∃ (P : Parts V), ∃ A W B H r t, P.Shape S L ∧ Branch P A W B ∧ Locks P A W B L H r t ∧
    ∃ c d, Perfect P.R P.U (edgeCost N P A H r t) c ∧
      Word.Le (Packing.solve N P B P.exits.toList k) d ∧ c+d ≤ z

theorem hybrid_split (hd : starts E S (L+1) = ∅) {k : ℕ}
    (level : ∀ P : Parts V, P.Shape S L → P.letters.card ≤ 2^k) (z : ℤ) :
    Hybrid (N.overlay w S E D) S L k z ↔ SplitCost (N.overlay w S E D) S L z := by
  have e (P : Parts V) : Word.Order P.exits P.exits.toList := ⟨nodup_toList _,by simp⟩
  constructor
  · rintro ⟨P,A,W,B,H,r,t,sh,br,l,c,d,m,p,h⟩
    exact ⟨P,A,W,B,sh,br,c,d,matching_sound l m,
      (Packing.solve_iff _ _ _ (e P) br.proper k (level P sh) d).mp p,h⟩
  rintro ⟨P,A,W,B,sh,br,c,d,m,p,h⟩
  obtain ⟨H,r,t,l,a⟩ := (matching_iff sh hd).mp m
  exact ⟨P,A,W,B,H,r,t,sh,br,l,c,d,a,
    (Packing.solve_iff _ _ _ (e P) br.proper k (level P sh) d).mpr p,h⟩

variable [Nontrivial V]

theorem hybrid_exact (hd : starts E S (L+1) = ∅)
    (big : (L+1) * (univ \ S).card < S.card)
    (hw : (N.overlay w S E D).represents w)
    {k : ℕ} (levels : (L+2) * (univ \ S).card ≤ 2^k) (z : ℤ) :
    Hybrid (N.overlay w S E D) S L k z ↔
      ∃ τ : Equiv.Perm V, Tour τ ∧ tourCost w τ ≤ z := by
  apply Iff.trans _ (split_exact hd big hw z)
  apply hybrid_split hd
  intro P sh
  rw [P.alphabet_size sh]
  have := sh.spill
  rw [Nat.succ_mul] at levels
  omega

theorem recognized_hybrid {b k : ℕ} (he : N.recognize w L b univ = some S)
    (big : (L+1) * (univ \ S).card < S.card)
    (levels : (L+2) * (univ \ S).card ≤ 2^k) (z : ℤ) :
    Hybrid (N.canonical w S) S L k z ↔
      ∃ τ : Equiv.Perm V, Tour τ ∧ tourCost w τ ≤ z := by
  obtain ⟨_,_,hd,hv⟩ := N.success w he
  exact hybrid_exact hd big hv levels z

end ATSPCore
