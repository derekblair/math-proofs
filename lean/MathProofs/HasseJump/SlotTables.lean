import MathProofs.HasseJump.SlotTerm
import MathProofs.HasseJump.SlotCopies
import MathProofs.HasseJump.ExtremaAnswer

/-! # Counting under slot decisions using only unconditioned expression tables -/

namespace HasseJump.Clique.Slots
open Finset PrefixRank HasseTreedepth
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [Fintype V] [DecidableEq K]
  {C : V → V → Bool} {t : Term V K}

def family (C : V → V → Bool) := univ.filter (fun S => Feasible C S)

omit [DecidableEq K] in
theorem degree_le (S : V → V → Bool) (h : S ∈ family C) :
    cardRel S ≤ Fintype.card V := by
  have ok : Feasible C S := (mem_filter.mp h).2
  rw [cardRel_eq_card_tailsOf S ok.2.1]
  exact card_le_univ _

def evaluate (t : Term V K) (z : ℚ) :=
  ∑ j ∈ range (Fintype.card V+1), (Extrema.histogram t j : ℚ) * z^j

theorem evaluate_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (z : ℚ) :
    evaluate t z = value C z := by
  have maps : ∀ S ∈ family C, cardRel S ∈ range (Fintype.card V+1) :=
    fun S hS => mem_range.mpr (Nat.lt_succ_of_le (degree_le S hS))
  change _ = ∑ S ∈ family C, z ^ cardRel S
  rw [evaluate,← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro j _
  have same : (family C).filter (fun S => cardRel S = j) =
      univ.filter (fun S => Feasible C S ∧ cardRel S = j) := by
    ext S
    simp only [family,mem_filter,mem_univ,true_and]
  rw [Extrema.histogram_ranked h d hd,Int.cast_natCast,← same]
  symm
  calc
    _ = ∑ _S ∈ (family C).filter (fun S => cardRel S = j), z ^ j := by
      apply sum_congr rfl
      intro S hS
      rw [(mem_filter.mp hS).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/- The star constructor consumes the list from the right. Group the
directions so anonymous postorder code depends only on two lengths. -/
def probeLeaves {W : Type} [Fintype W] (owner : W → V × Bool) :=
  let ws := (univ : Finset W).toList
  ws.filter (fun w => !(owner w).2) ++ ws.filter (fun w => !(!(owner w).2))

omit [DecidableEq V] [Fintype V] [DecidableEq K] in
theorem probeLeaves_perm {W : Type} [Fintype W] (owner : W → V × Bool) :
    (probeLeaves owner).Perm (univ : Finset W).toList :=
  List.filter_append_perm _ _

def probe {W : Type} [Fintype W] (owner : W → V × Bool) (t : Term V K) :=
  decorate owner (probeLeaves owner) t

omit [Fintype V] in
theorem probe_ranked {W : Type} [DecidableEq W] [Fintype W] (owner : W → V × Bool)
    (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) :
    (probe owner t).Presents true (fun x y => attach owner C (fun _ => true) x y = true) ∧
    ∃ f : V ⊕ W → ℕ, ∀ x y, attach owner C (fun _ => true) x y = true → f x < f y := by
  have pm := probeLeaves_perm owner
  have pres := decorate_correct owner (pm.nodup_iff.mpr (nodup_toList _))
    (fun w => pm.mem_iff.mpr (mem_toList.mpr (mem_univ w))) h
  have oldRank : LabelOk C (fun _ _ => false) d :=
    fun x y e => ⟨fun bad => Bool.noConfusion bad,fun _ => hd x y e⟩
  have lab := extend_label oldRank owner (fun _ => false)
  refine ⟨pres,extend owner (fun _ => false) d,?_⟩
  intro a b e
  apply (lab a b e).2
  cases a <;> cases b <;> simp [attach]

theorem probe_value {W : Type} [DecidableEq W] [Fintype W] (owner : W → V × Bool)
    (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (z : ℚ) :
    evaluate (probe owner t) z = value (attach owner C (fun _ => true)) z := by
  obtain ⟨pres,f,hf⟩ := probe_ranked owner h d hd
  exact evaluate_eq pres f hf z

def observations (t : Term V K) (p : Request V) : Samples :=
  fun a b i => evaluate (probe (copyOwner (marks p false) (marks p true) a b) t) (point i)

def query (t : Term V K) (j : ℕ) (p : Request V) : ℕ :=
  if Disjoint (marks p false) (marks p true) then
    (extract (Fintype.card V) (marks p false).card (marks p true).card j
      (observations t p)).num.toNat
  else 0

def atSize (C : V → V → Bool) (j : ℕ) := (family C).filter fun S => cardRel S = j

theorem query_eq (h : t.Presents true (fun x y => C x y = true))
    (d : V → ℕ) (hd : ∀ x y, C x y = true → d x < d y) (j : ℕ) (p : Request V) :
    query t j p = (fiber bit (atSize C j) p).card := by
  by_cases dis : Disjoint (marks p false) (marks p true)
  · have obs : observations t p = sample C p := by
      funext a b i
      exact probe_value _ h d hd (point i)
    have counts := conditioned (expansion_sample C p dis) (n := Fintype.card V)
      (fun S hS => degree_le (C := C) S hS) j
    rw [query,ite_eq_left dis,obs,counts]
    simp [atSize,family]
  · rw [query,ite_eq_right dis]
    symm
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro S hS
    have ok := (mem_fiber bit _).mp hS
    apply dis
    apply disjoint_left.mpr
    intro q a b
    have f : bit q S = false := ok.2 _ (mem_marks.mp a)
    have g : bit q S = true := ok.2 _ (mem_marks.mp b)
    exact Bool.noConfusion (f.symm.trans g)

end
end HasseJump.Clique.Slots
