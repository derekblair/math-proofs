import MathProofs.HasseJump.BagSelectPass

/-! # Selected counts and random access on a supplied guide

Run a small pass and one pass per disjoint block. Every count, including
each adaptive query of the rank reader, uses only the guide tables.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Guide

variable {n k b : ℕ} {G : Graph n} {U S : Area n} {p : Query n}
    {t : GuideTree n} {L : Finset (Area n)}

theorem single_charge (apart : Apart L) (h : Prop) [Decidable h] :
    (if h ∧ S.card ≤ 3*b then 1 else 0 : ℕ) +
      (∑ C ∈ L, if h ∧ 3*b < S.card ∧ (S \ C).card ≤ b then 1 else 0) =
      if h ∧ Near L b S then 1 else 0 := by
  by_cases yes : h
  · by_cases low : S.card ≤ 3*b
    · have hit : Near L b S := .inl low
      simp [yes,low,not_lt.mpr low,hit]
    have big := Nat.lt_of_not_ge low
    simp only [yes,true_and,ite_eq_right low,zero_add,big]
    by_cases hit : Near L b S
    · obtain ⟨C,m,c⟩ := Or.resolve_left hit low
      rw [sum_eq_single_of_mem C m,ite_eq_left c,ite_eq_left hit]
      intro D md ne
      exact ite_eq_right (fun d => ne (Near.unique apart big md m d c))
    rw [ite_eq_right hit]
    exact sum_eq_zero fun D md => ite_eq_right (fun d => hit (.inr ⟨D,md,d⟩))
  simp [yes]

def count (G : Graph n) (t : GuideTree n) (L : Finset (Area n)) (b k : ℕ)
    (U : Area n) (p : Query n) : ℕ :=
  pass G U ∅ k p t (fun j _ => decide (j ≤ 3*b)) +
    ∑ C ∈ L, pass G U C k p t (fun j h => decide (3*b < j ∧ h ≤ b))

variable (sym : ∀ x y, G x y = G y x) (links : t.Linked) (all : t.names = univ)
    (cov : t.Covers G) (apart : Apart L)
include sym links all cov apart

theorem count_eq (p : Query n) :
    count G t L b k U p = (PrefixRank.fiber Index.bit (triples G L b k U) p).card := by
  classical
  unfold count
  simp only [pass_eq links all cov,decide_eq_true_eq]
  rw [sum_comm (s := L),← sum_add_distrib]
  let F := PrefixRank.fiber Index.bit (triples G L b k U) p
  have full : (cube (univ : Area n)).filter (fun z => z ∈ F) = F := by
    ext z
    simp [mem_cube]
  calc
    _ = ∑ z ∈ cube (univ : Area n), if z ∈ F then 1 else 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [single_charge apart]
      exact if_congr (ready_near_iff sym) rfl rfl
    _ = F.card := by rw [← sum_filter,full]; simp

theorem count_weight :
    count G t L b k U [] = screenWeight G L b k U := by
  rw [count_eq sym links all cov apart,PrefixRank.fiber_nil,triples_weight sym]

theorem count_bits :
    count G t L b k U p ≤ 4 ^ U.card := by
  classical
  rw [count_eq sym links all cov apart]
  refine (card_filter_le _ _).trans ?_
  rw [triples_weight sym]
  exact screenWeight_bits sym

theorem index_inverse :
    let c := count G t L b k U
    (∀ z ∈ triples G L b k U, Index.rank c z < c [] ∧
      Index.unrank c (Index.rank c z) = some z) ∧
    ∀ i, i < c [] → ∃ z ∈ triples G L b k U, Index.rank c z = i ∧
      Index.unrank c i = some z :=
  Index.inverse _ sym (count_eq sym links all cov apart)

theorem index_screen :
    Index.directory (count G t L b k U) = screen G L b k U :=
  Index.directory_eq _ sym (count_eq sym links all cov apart)

end HasseJump.Frontier.Detour.Select.Colour
