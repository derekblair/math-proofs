import Mathproofs.Combinatorics.FullSignatureResidualAdapter
import Mathproofs.Combinatorics.TernarySmallResidual5
namespace FullSignatureResidual
open TernaryCover TernaryContingency BalancedNine

/-- The actual residue bound, not a bound on the number of classes,
suffices for an unconditional all-row witness. -/
theorem full_signature_literal_residual_le16
    (sig : Signature m) (n : Sizes m) (k : Nat)
    (hn : total n=3*k+1) (hR : R n≤16) :
    ∃ w : Word, w.length=3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (groupedCenter sig n i) w)) := by
  have hsmall : R n/3≤5 := by omega
  obtain ⟨u,hu,hb⟩ := grouped_residual_from_literal sig (residues n) (R n/3)
    (residual_mod n k hn) (OneCenterBudget.small_residual_le5 _ hsmall)
  obtain ⟨hl,hband⟩ := lift_grouped_bands sig n k hn u hu (fun i _ d => hb i d)
  refine ⟨flatWord (lift n u),(flatWord_length n _ hl).trans hn,?_⟩
  intro i d
  rw [literal_observed sig n _ hl i d]
  exact hband i d

theorem eight_full_signatures_literal
    (hm : m≤8) (sig : Signature m) (n : Sizes m) (k : Nat) (hn : total n=3*k+1) :
    ∃ w : Word, w.length=3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (groupedCenter sig n i) w)) := by
  have hr : R n ≤ m*2 := total_bound (residues n) 2
    (fun t => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  exact full_signature_literal_residual_le16 sig n k hn (by omega)

theorem nine_full_signatures_literal
    (hm : m≤9) (sig : Signature m) (n : Sizes m) (k : Nat) (hn : total n=3*k+1) :
    ∃ w : Word, w.length=3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (groupedCenter sig n i) w)) := by
  have hbound : R n ≤ m*2 := total_bound (residues n) 2
    (fun t => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  have hmod := residual_mod n k hn
  exact full_signature_literal_residual_le16 sig n k hn (by omega)

#print axioms full_signature_literal_residual_le16
#print axioms eight_full_signatures_literal
#print axioms nine_full_signatures_literal
end FullSignatureResidual


namespace FullSignatureResidual
open TernaryCover TernaryContingency BalancedNine

/-- A column is the whole normalized center list at one coordinate;
no decidable equality of such functions is needed for permutation. -/
abbrev Column := Nat → Symbol

theorem transport_column_permutation {a b : List Column} (h : a.Perm b)
    (w : Word) (hw : w.length=a.length) :
    ∃ v : Word, v.length=b.length ∧
      ∀ i : Nat, (differenceWord (a.map (fun c => c i)) w).Perm
        (differenceWord (b.map (fun c => c i)) v) := by
  induction h generalizing w with
  | nil =>
    have h' : w=[] := List.eq_nil_of_length_eq_zero hw
    subst w
    exact ⟨[],rfl,fun _ => List.Perm.nil⟩
  | @cons c a b p ih =>
    cases w with
    | nil => simp at hw
    | cons x xs =>
      have hs : xs.length=a.length := by simpa using hw
      obtain ⟨v,hv,hvperm⟩ := ih xs hs
      exact ⟨x::v,congrArg Nat.succ hv,fun i => List.Perm.cons (diff (c i) x) (hvperm i)⟩
  | swap x y as =>
    cases w with
    | nil => simp at hw
    | cons u us =>
      cases us with
      | nil => simp at hw
      | cons v vs =>
        refine ⟨v::u::vs,?_,?_⟩
        · simpa using hw
        · intro i; exact List.Perm.swap (diff (x i) v) (diff (y i) u) _
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨v,hv,hp₁⟩ := ih₁ w hw
    obtain ⟨u,hu,hp₂⟩ := ih₂ v hv
    exact ⟨u,hu,fun i => (hp₁ i).trans (hp₂ i)⟩

def groupedColumns (sig : Signature m) (n : Sizes m) : List Column :=
  (List.ofFn (fun t : Fin m => List.replicate (n t) (fun i => sig i t))).flatten

theorem map_flatten_aux {a b : Type} (f : a → b) (l : List (List a)) :
    l.flatten.map f = (l.map (List.map f)).flatten := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [List.flatten_cons,List.map_append,ih]

theorem groupedColumns_center (sig : Signature m) (n : Sizes m) (i : Nat) :
    (groupedColumns sig n).map (fun c => c i) = groupedCenter sig n i := by
  unfold groupedColumns groupedCenter flatWord
  rw [map_flatten_aux,List.map_ofFn]
  simp [Function.comp_def,List.map_replicate]

theorem groupedColumns_length (sig : Signature m) (n : Sizes m) :
    (groupedColumns sig n).length = total n := by
  have h := congrArg List.length (groupedColumns_center sig n 0)
  rw [List.length_map] at h
  exact h.trans (flatWord_length n _ (fun _ => List.length_replicate))


/-- Permute all columns jointly. No arbitrary coordinate-stability
assumption on the witness is needed; it is transported along the
very same permutation. -/
theorem transport_literal_bands
    (sig : Signature m) (n : Sizes m) (k : Nat) (hn : total n=3*k+1)
    (cols : List Column) (hp : (groupedColumns sig n).Perm cols)
    (hex : ∃ u : Word, u.length=3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (groupedCenter sig n i) u))) :
    ∃ w : Word, w.length=3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (cols.map (fun c => c i)) w)) := by
  obtain ⟨u,hu,hb⟩ := hex
  have hl := (groupedColumns_length sig n).trans hn
  obtain ⟨w,hw,hp'⟩ := transport_column_permutation hp u (hu.trans hl.symm)
  refine ⟨w,hw.trans (hp.length_eq.symm.trans hl),?_⟩
  intro i d
  have hh := count_perm_local (fun x : Symbol => decide (x=d)) (hp' i)
  rw [groupedColumns_center] at hh
  change tally d (differenceWord (groupedCenter sig n i) u) =
    tally d (differenceWord (cols.map (fun c => c i)) w) at hh
  rw [← hh]
  exact hb i d

#print axioms transport_column_permutation
#print axioms transport_literal_bands
end FullSignatureResidual


namespace FullSignatureResidual
open TernaryCover TernaryContingency BalancedNine

/-- The residual bound also holds in the original coordinate order,
given the grouping permutation. -/
theorem permuted_signature_residual_le16
    (sig : Signature m) (n : Sizes m) (k : Nat)
    (hn : total n = 3*k+1) (hR : R n ≤ 16)
    (cols : List Column) (hp : (groupedColumns sig n).Perm cols) :
    ∃ w : Word, w.length = 3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (cols.map (fun c => c i)) w)) :=
  transport_literal_bands sig n k hn cols hp
    (full_signature_literal_residual_le16 sig n k hn hR)

theorem permuted_nine_full_signatures
    (sig : Signature m) (n : Sizes m) (k : Nat)
    (hn : total n = 3*k+1) (hm : m ≤ 9)
    (cols : List Column) (hp : (groupedColumns sig n).Perm cols) :
    ∃ w : Word, w.length = 3*k+1 ∧ ∀ i (d : Symbol),
      Band k (i+1) (tally d (differenceWord (cols.map (fun c => c i)) w)) :=
  transport_literal_bands sig n k hn cols hp
    (nine_full_signatures_literal hm sig n k hn)

#print axioms permuted_signature_residual_le16
#print axioms permuted_nine_full_signatures
end FullSignatureResidual
