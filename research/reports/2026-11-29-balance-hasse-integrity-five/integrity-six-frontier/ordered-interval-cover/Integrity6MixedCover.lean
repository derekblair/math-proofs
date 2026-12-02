import Mathlib

namespace Integrity6MixedCover

def balanced (x : ℚ) : Prop := 1/3 ≤ x ∧ x ≤ 2/3

/-- A normalized singleton support with no balanced anchor comparison
has an adjacent anchor gap crossing the open forbidden band. -/
theorem dominant_gap (n : ℕ) (F : ℕ → ℚ) (h0 : F 0 = 0) (hn : F n = 1)
    (hbad : ∀ i ≤ n, ¬ balanced (F i)) :
    ∃ j < n, F j < 1/3 ∧ 2/3 < F (j+1) := by
  have ex : ∃ i, i ≤ n ∧ 2/3 < F i := ⟨n,le_rfl,hn ▸ by norm_num⟩
  let k := Nat.find ex
  obtain ⟨hkn,hFk⟩ := Nat.find_spec ex
  change k ≤ n at hkn
  change 2/3 < F k at hFk
  have kz : k ≠ 0 := by
    intro h
    rw [h,h0] at hFk
    norm_num at hFk
  let j := k-1
  have hji : j+1 = k := by omega
  have hjn : j < n := by omega
  have hFj : F j ≤ 2/3 := by
    by_contra! h
    have := Nat.find_min' ex ⟨hjn.le,h⟩
    omega
  exact ⟨j,hjn,lt_of_not_ge (fun h => hbad j hjn.le ⟨h,hFj⟩),hji ▸ hFk⟩

theorem singleton_interval (a b : ℚ) (al : 0 ≤ a) (ah : a < 1/3)
    (bl : 2/3 < b) (bh : b ≤ 1) : balanced ((a+b)/2) := by
  constructor <;> linarith

theorem diagonal_interval (a b : ℚ) (al : 0 ≤ a) (ah : a < 1/3)
    (bl : 2/3 < b) (bh : b ≤ 1) :
    balanced ((2*a+b)/3) ∨ balanced ((a+2*b)/3) := by
  unfold balanced
  by_cases h : 1/3 ≤ (2*a+b)/3
  · exact Or.inl ⟨h,by linarith⟩
  · exact Or.inr ⟨by linarith,by linarith⟩

/-- If the singleton's support is covered by smaller singleton or diagonal
two-chain supports, an anchor or a covering component supplies a balanced
orientation. The numerical endpoint values are the expected normalized
anchor coordinates under the same full-poset extension law. -/
theorem mixed_cover (n : ℕ) (F : ℕ → ℚ) (mono : Monotone F)
    (h0 : F 0 = 0) (hn : F n = 1)
    (C : Set (ℕ × ℕ × Bool))
    (within : ∀ a b k, (a,b,k) ∈ C → b ≤ n)
    (cover : ∀ j < n, ∃ a b k, (a,b,k) ∈ C ∧ a ≤ j ∧ j < b) :
    (∃ i ≤ n, balanced (F i)) ∨
      ∃ a b k, (a,b,k) ∈ C ∧
        if k then balanced ((2*F a+F b)/3) ∨ balanced ((F a+2*F b)/3)
        else balanced ((F a+F b)/2) := by
  by_cases h : ∃ i ≤ n, balanced (F i)
  · exact Or.inl h
  · right
    push Not at h
    obtain ⟨j,hj,hl,hr⟩ := dominant_gap n F h0 hn h
    obtain ⟨a,b,k,hc,ha,hb⟩ := cover j hj
    have al : 0 ≤ F a := h0 ▸ mono (Nat.zero_le a)
    have ah : F a < 1/3 := (mono ha).trans_lt hl
    have bl : 2/3 < F b := hr.trans_le (mono hb)
    have av : F b ≤ 1 := hn ▸ mono (within a b k hc)
    refine ⟨a,b,k,hc,?_⟩
    cases k
    · exact singleton_interval _ _ al ah bl av
    · exact diagonal_interval _ _ al ah bl av

#print axioms dominant_gap
#print axioms mixed_cover
end Integrity6MixedCover
