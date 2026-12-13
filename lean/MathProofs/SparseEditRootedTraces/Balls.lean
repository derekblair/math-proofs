import MathProofs.SparseEditRootedTraces.Mixed

/-! Bidirectional edge tests. Balls are specified by reachability and can be
enumerated with immediate reversals suppressed. -/
namespace SparseEdit
open Finset
variable {V : Type*} [LinearOrder V] [Fintype V]

def ball (G : Graph V) : ℕ → V → Finset V
  | 0, x => {x}
  | k+1, x => insert x ((adj G x).biUnion (ball G k))

theorem center (G : Graph V) (k : ℕ) (x : V) : x ∈ ball G k x := by
  cases k <;> simp [ball]

theorem extend {G : Graph V} {x y z : V} {k : ℕ} (h : y ∈ adj G x) (hz : z ∈ ball G k y) :
    z ∈ ball G (k+1) x := mem_insert_of_mem (mem_biUnion.mpr ⟨y,h,hz⟩)

theorem reverse_adj {G : Graph V} {x y : V} (h : y ∈ adj G x) : x ∈ adj G y := by
  rw [mem_adj, edge_comm]; exact mem_adj.mp h

theorem extend_end {G : Graph V} {x y z : V} {k : ℕ} (h : y ∈ adj G x)
    (hz : x ∈ ball G k z) : y ∈ ball G (k+1) z := by
  induction k generalizing z with
  | zero =>
    simp only [ball, mem_singleton] at hz
    subst z
    exact extend h (center ..)
  | succ k ih =>
    rw [ball, mem_insert, mem_biUnion] at hz
    rcases hz with rfl | ⟨w,hw,he⟩
    · exact extend h (center ..)
    · exact extend hw (ih he)

theorem ball_symm {G : Graph V} {x z : V} {k : ℕ} (hz : z ∈ ball G k x) :
    x ∈ ball G k z := by
  induction k generalizing x with
  | zero => simpa [ball, eq_comm] using hz
  | succ k ih =>
    rw [ball, mem_insert, mem_biUnion] at hz
    rcases hz with rfl | ⟨w,hw,he⟩
    · exact center ..
    · exact extend_end (reverse_adj hw) (ih he)

/-- Bounded expansion excluding the predecessor at each step. -/
def branch (G : Graph V) : ℕ → V → V → Finset V
  | 0, _, x => {x}
  | k+1, p, x => insert x (((adj G x).erase p).biUnion (branch G k x))

theorem branch_mono {G : Graph V} {p x : V} {i k : ℕ} (h : i ≤ k) :
    branch G i p x ⊆ branch G k p x := by
  induction k generalizing p x i with
  | zero => rw [Nat.eq_zero_of_le_zero h]
  | succ k ih =>
    cases i with
    | zero => simp [branch]
    | succ i =>
      rw [branch, branch]
      apply insert_subset_insert
      exact biUnion_mono fun _ _ => ih (Nat.le_of_succ_le_succ h)

/-- A shortest walk cannot immediately reverse its first step. -/
theorem shortest {G : Graph V} {x z : V} {k : ℕ} (hz : z ∈ ball G k x)
    (hmin : ∀ j < k, z ∉ ball G j x) (p : V) :
    z ∈ branch G k p x ∨ ∃ j < k, z ∈ ball G j p := by
  induction k generalizing p x with
  | zero => left; simpa [ball, branch] using hz
  | succ k ih =>
    rw [ball, mem_insert, mem_biUnion] at hz
    rcases hz with rfl | ⟨w,hw,he⟩
    · exact (hmin 0 (by omega) (center ..)).elim
    by_cases h : w = p
    · subst w; exact Or.inr ⟨k, by omega, he⟩
    have hm : ∀ j < k, z ∉ ball G j w :=
      fun j hj hjw => hmin (j+1) (by omega) (extend hw hjw)
    rcases ih he hm x with hb | ⟨j,hj,hh⟩
    · exact Or.inl (mem_insert_of_mem (mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨h,hw⟩,hb⟩))
    · exact (hmin j (by omega) hh).elim

theorem ball_eq_branch (G : Graph V) (k : ℕ) (x : V) :
    ball G k x = branch G k x x := by
  apply Subset.antisymm
  · intro z hz
    have he : ∃ j, z ∈ ball G j x := ⟨k,hz⟩
    have hm : ∀ j < Nat.find he, z ∉ ball G j x := fun _ hj => Nat.find_min he hj
    rcases shortest (Nat.find_spec he) hm x with hb | ⟨j,hj,hz'⟩
    · exact branch_mono (Nat.find_min' he hz) hb
    · exact (hm j hj hz').elim
  · suffices ∀ p y, branch G k p y ⊆ ball G k y from this x x
    induction k with
    | zero => simp [branch, ball]
    | succ i ih =>
      intro p y z hz
      rw [branch, mem_insert, mem_biUnion] at hz
      rcases hz with rfl | ⟨w,hw,he⟩
      · exact center ..
      · exact extend (mem_erase.mp hw).2 (ih _ _ he)

def volume (D r : ℕ) := 3 * D^r

theorem ball_size {G : Graph V} {D : ℕ} (hd : 2 ≤ D) (hg : Bounded G (D+1))
    (k : ℕ) (x : V) : (ball G k x).card ≤ volume D k := by
  have aux : ∀ i p y, p ∈ adj G y → (branch G i p y).card + 1 ≤ 2*D^i := by
    intro i
    induction i with
    | zero => simp [branch]
    | succ i ih =>
      intro p y hp
      rw [branch]
      have ha : ((adj G y).erase p).card ≤ D := by
        rw [card_erase_of_mem hp]; exact Nat.sub_le_iff_le_add.mpr (hg _)
      have hu : (((adj G y).erase p).biUnion (branch G i y)).card ≤ D*(2*D^i-1) := by
        apply card_biUnion_le.trans
        refine (sum_le_card_nsmul _ _ (2*D^i-1) ?_).trans ?_
        · intro z hz
          have := ih y z (reverse_adj (mem_erase.mp hz).2)
          omega
        · exact Nat.mul_le_mul_right _ ha
      have hp' : 0 < D^i := Nat.pow_pos (by omega)
      rw [Nat.mul_sub, mul_one, show D * (2*D^i) = 2*D^(i+1) by ring] at hu
      have := card_insert_le y (((adj G y).erase p).biUnion (branch G i y))
      have : 2 ≤ 2*D^(i+1) := by have := Nat.pow_pos (n := i+1) (show D > 0 by omega); omega
      omega
  rw [ball_eq_branch]
  cases k with
  | zero => simp [branch, volume]
  | succ k =>
    rw [branch]
    have hu : (((adj G x).erase x).biUnion (branch G k x)).card ≤ (D+1)*(2*D^k-1) := by
      apply card_biUnion_le.trans
      refine (sum_le_card_nsmul _ _ (2*D^k-1) ?_).trans ?_
      · intro z hz
        have := aux k x z (reverse_adj (mem_erase.mp hz).2)
        omega
      · exact Nat.mul_le_mul_right _ ((card_erase_le ..).trans (hg _))
    have := card_insert_le x (((adj G x).erase x).biUnion (branch G k x))
    have hb : (D+1)*2 ≤ 3*D := by omega
    have hle := Nat.mul_le_mul_right (D^k) hb
    rw [Nat.mul_sub, mul_one, ← mul_assoc] at hu
    rw [volume, pow_succ', ← mul_assoc]
    have : 0 < D*D^k := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    rw [mul_assoc 3 D] at *
    omega

end SparseEdit
