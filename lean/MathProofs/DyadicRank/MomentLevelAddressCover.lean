import MathProofs.DyadicRank.MomentLevelAddressCompare

/-! Distinct vertices cannot travel together beyond the depth
of the order. The first split separating them gives a sibling
address match in either orientation. -/
noncomputable section
namespace DyadicRank.MomentLevel
open Finset
variable {n : ℕ} {x y : Fin n}

theorem separating_level (d : ℕ) (vs : List (Fin n)) (h : vs.Nodup)
    (hs : vs.length ≤ 2^d) (hx : x ∈ vs.toFinset) (hy : y ∈ vs.toFinset) (hne : x ≠ y) :
    ∃ j < d, y ∈ opposite j vs x := by
  induction d generalizing vs with
  | zero =>
    rw [pow_zero] at hs
    exact (hne (card_le_one.mp (vs.toFinset_card_le.trans hs) x hx y hy)).elim
  | succ d ih =>
    rw [pow_succ] at hs
    obtain ⟨hl,hr,_⟩ := shores h
    rcases half_cases h hx with ⟨hu,_⟩ | ⟨hu,hv⟩
    · rcases half_cases h hy with ⟨hw,_⟩ | ⟨_,hw⟩
      · have ht : (left vs).length ≤ 2^d := by simp only [left,List.length_take]; omega
        obtain ⟨j,hj,he⟩ := ih (left vs) hl ht hu hw
        refine ⟨j+1,Nat.succ_lt_succ hj,?_⟩
        rw [opposite,ite_eq_left hu]
        exact he
      · refine ⟨0,Nat.succ_pos _,?_⟩
        rw [opposite,ite_eq_left hu]
        exact hw
    · rcases half_cases h hy with ⟨hw,_⟩ | ⟨_,hw⟩
      · refine ⟨0,Nat.succ_pos _,?_⟩
        rw [opposite,ite_eq_right hu]
        exact hw
      · have ht : (right vs).length ≤ 2^d := by simp only [right,List.length_drop]; omega
        obtain ⟨j,hj,he⟩ := ih (right vs) hr ht hv hw
        refine ⟨j+1,Nat.succ_lt_succ hj,?_⟩
        rw [opposite,ite_eq_right hu]
        exact he

theorem address_match (o : Order (Fin n)) (hne : x ≠ y) :
    ∃ j < depth o, across (address j o.vertices x) (address j o.vertices y) = true := by
  have hs : o.vertices.length ≤ 2^depth o := Nat.le_pow_clog (by decide) _
  obtain ⟨j,hj,he⟩ := separating_level (depth o) o.vertices o.nodup hs
    (List.mem_toFinset.mpr (o.mem x)) (List.mem_toFinset.mpr (o.mem y)) hne
  exact ⟨j,hj,(across_iff j o.nodup (o.mem x) (o.mem y)).mpr he⟩

end DyadicRank.MomentLevel
