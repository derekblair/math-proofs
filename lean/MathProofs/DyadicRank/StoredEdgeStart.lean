import MathProofs.DyadicRank.StoredEdgeScan

/-! Clear only the directory. Each write advances one word. The gap
and every input pair survive even if the old heads are all nonzero. -/
noncomputable section
namespace DyadicRank.StoredEdge
open StoredTrie (push push_spec fee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window load)
variable {A n t c : ℕ} {m : Bank}

def resetFee (A : ℕ) := fee A A + (A+1)

def clear (A : ℕ) : ℕ → ℕ → State → State
  | 0, _, s => ⟨s.mem,s.cost+1⟩
  | t+1, c, s =>
    let z := push A A 0 c s.mem
    clear A t z.2.1 ⟨z.1,s.cost+(z.2.2+(A+1))⟩

theorem clear_spec (hm : c+t*A ≤ m.size) (ha : c+t*A < 2^A) (v : ℕ) :
    let z := clear A t c ⟨m,v⟩
    Window c (c+t*A) m z.mem ∧ (∀ i < t, (load A (c+i*A) z.mem).val = 0) ∧
      z.cost = v+t*resetFee A+1 := by
  induction t generalizing c m v with
  | zero => exact ⟨Window.refl _ _ _,by simp,by simp [clear]⟩
  | succ t ih =>
    have he : c+(t+1)*A = c+A+t*A := by rw [Nat.succ_mul]; omega
    rw [he] at hm ha
    obtain ⟨hp,hw,hz,hc⟩ := push_spec (Nat.two_pow_pos A)
      (by omega : c+A ≤ m.size) (by omega : c+A < 2^A)
    obtain ⟨ht,hg,hf⟩ := ih (hm.trans_eq hw.size.symm) ha (v+resetFee A)
    simp only [clear,hp,hc,he]
    refine ⟨(hw.widen le_rfl (Nat.le_add_right _ _)).trans
      (ht.widen (Nat.le_add_right _ _) le_rfl),?_,?_⟩
    · intro i hi
      cases i with
      | zero =>
        unfold resetFee at ht
        rw [Nat.zero_mul,Nat.add_zero,ht.read (Or.inl le_rfl),hz]
      | succ i =>
        rw [Nat.succ_mul,← Nat.add_assoc,Nat.add_right_comm]
        exact hg i (Nat.lt_of_succ_lt_succ hi)
    · unfold resetFee at hf ⊢
      rw [hf,Nat.succ_mul]
      omega

def startFee (A n : ℕ) := (n+1)*resetFee A+1

theorem start_spec (hm : (n+1)*A ≤ m.size) (ha : (n+1)*A < 2^A) (p : ℕ) :
    let z := clear A (n+1) 0 ⟨m,0⟩
    Window 0 ((n+1)*A) m z.mem ∧ Slots A p z.mem (fun _ : ℕ => ([] : List (Fin n))) ∧
      z.cost = startFee A n := by
  obtain ⟨he,hz,hc⟩ := clear_spec (c := 0) (by rwa [Nat.zero_add] : 0+(n+1)*A ≤ m.size)
    (by rwa [Nat.zero_add] : 0+(n+1)*A < 2^A) 0
  simp only [Nat.zero_add] at he hz hc
  refine ⟨he,?_,hc⟩
  intro i hi
  rw [hz i (Nat.lt_succ_of_le hi)]
  exact .nil

end DyadicRank.StoredEdge
