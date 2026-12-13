import MathProofs.CompressedJump.Priority

/-!
# Existence of a priority system

A positional sum over strict successors gives one mathematical realization
of the local comparison laws. Its numerical size can be enormous. This is
an existence construction, independent of the compressed comparator.
-/
namespace CompressedJump.Priority

variable {α : Type*} [PartialOrder α] [DecidableLT α]

def mass (B : Nat) (r : α → Nat) (a : α) : List α → Nat
  | [] => 0
  | x :: s => (if a < x then B ^ r x else 0) + mass B r a s

theorem mass_congr {r t : α → Nat} (B : Nat) (a : α) (s : List α)
    (e : ∀ x ∈ s, r x = t x) : mass B r a s = mass B t a s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [mass, mass, e x (by simp), ih (fun y hy => e y (List.mem_cons_of_mem _ hy))]

/-- Process a legal word from right to left. Only ranks already fixed in
the suffix occur in the sum. -/
theorem realize (B : Nat) (key : α → Nat) (s : List α) (h : Legal s) :
    ∃ r : α → Nat, ∀ a ∈ s, r a = mass B r a s * B + key a := by
  classical
  induction s with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x s ih =>
    obtain ⟨r,hr⟩ := ih (legal_cons.mp h).2
    let t := fun a => if a = x then mass B r x s * B + key x else r a
    have eq : ∀ y ∈ s, t y = r y := by
      intro y hy
      by_cases ey : y = x
      · subst y; simpa [t] using (hr x hy).symm
      · simp [t, ey]
    refine ⟨t, fun a ha => ?_⟩
    rw [mass, mass_congr B a s eq]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp [t]
    · rw [eq a ha, hr a ha, ite_eq_right ((legal_cons.mp h).1 a ha), Nat.zero_add]

theorem mass_ge (B : Nat) (r : α → Nat) {a z : α} {s : List α} (az : a < z)
    (hz : z ∈ s) : B ^ r z ≤ mass B r a s := by
  induction s with
  | nil => simp at hz
  | cons x s ih =>
    rw [mass]
    rcases List.mem_cons.mp hz with rfl | hz
    · rw [ite_eq_left az]; omega
    · exact (ih hz).trans (Nat.le_add_left _ _)

/-- Cancel shared terms. With no adequate private successor of a, the
contribution per letter is at most one unit of the next lower place. -/
theorem mass_compare [DecidableEq α] (B : Nat) (pos : 1 < B) (r : α → Nat) (a b z : α)
    (bz : b < z) (az : ¬ a ≤ z) (s : List α)
    (low : ∀ c ∈ s, a < c → ¬ b ≤ c → r c < r z) (ab : ¬ a ≤ b) :
    mass B r a s * B + (if z ∈ s then B ^ r z * B else 0) ≤
      mass B r b s * B + s.length * B ^ r z := by
  classical
  induction s with
  | nil => simp [mass]
  | cons x s ih =>
    have prev := ih (fun c hc => low c (List.mem_cons_of_mem _ hc))
    have one :
        (if a < x then B ^ r x else 0) * B + (if z = x then B ^ r z * B else 0) ≤
          (if b < x then B ^ r x else 0) * B + B ^ r z := by
      by_cases eq : z = x
      · subst x
        simp [bz, show ¬ a < z from fun lt => az lt.le]
      rw [ite_eq_right eq, Nat.add_zero]
      by_cases ax : a < x
      · rw [ite_eq_left ax]
        by_cases bx : b < x
        · rw [ite_eq_left bx]; omega
        have nb : ¬ b ≤ x := by
          intro le
          have ne : b ≠ x := fun he => ab (he.symm ▸ ax.le)
          exact bx (lt_of_le_of_ne le ne)
        have less := low x (by simp) ax nb
        rw [ite_eq_right bx, Nat.zero_mul, Nat.zero_add, ← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by omega) less
      · rw [ite_eq_right ax, Nat.zero_mul]; omega
    rw [mass, mass, Nat.add_mul, Nat.add_mul, List.length_cons, Nat.succ_mul]
    simp only [List.mem_cons]
    have extra : (if z = x ∨ z ∈ s then B ^ r z * B else 0) ≤
        (if z = x then B ^ r z * B else 0) + (if z ∈ s then B ^ r z * B else 0) := by
      by_cases eq : z = x
      · rw [ite_eq_left (Or.inl eq), ite_eq_left eq]; omega
      · simp [eq]
    omega

theorem mass_same (B : Nat) (r : α → Nat) (x y : α) (s : List α)
    (eq : ∀ z ∈ s, x < z ↔ y < z) : mass B r x s = mass B r y s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [mass,eq a (by simp),ih (fun z hz => eq z (List.mem_cons_of_mem _ hz))]

/-- A key need only distinguish incomparable labels. It resolves equal
successor sets without ever taking precedence over a private successor. -/
theorem rank_by (s : List α) (h : Legal s) (key : α → Nat) (K : Nat)
    (bounded : ∀ x ∈ s, key x ≤ K)
    (sep : ∀ x ∈ s, ∀ y ∈ s, key x = key y → x ≤ y ∨ y ≤ x) :
    ∃ r, Ranking r s ∧ (∀ x ∈ s, ∀ y ∈ s, r x = r y → x = y) ∧
      ∀ x ∈ s, ∀ y ∈ s, (∀ z ∈ s, x < z ↔ y < z) → (r x ≤ r y ↔ key x ≤ key y) := by
  classical
  let B := s.length + K + 2
  have base : 1 < B := by unfold B; omega
  have large : s.length < B := by unfold B; omega
  obtain ⟨r,eq⟩ := realize B key s h
  have mono (x) (hx : x ∈ s) (y) (hy : y ∈ s) (le : r x ≤ r y) :
      mass B r x s ≤ mass B r y s := by
    by_contra! gt
    have e := Nat.mul_le_mul_right B (show mass B r y s + 1 ≤ mass B r x s from gt)
    rw [Nat.succ_mul] at e
    have := bounded y hy
    have : K < B := by unfold B; omega
    rw [eq x hx,eq y hy] at le
    omega
  have rev : ∀ x ∈ s, ∀ y ∈ s, x < y → r y < r x := by
    intro x hx y hy lt
    have first : r y < 2 ^ r y := Nat.lt_two_pow_self
    have second : 2 ^ r y ≤ B ^ r y := Nat.pow_le_pow_left base _
    have small := first.trans_le (second.trans (mass_ge B r lt hy))
    have mul := Nat.mul_le_mul_left (mass B r x s) base.le
    rw [Nat.mul_one] at mul
    rw [eq x hx]; omega
  refine ⟨r,⟨rev,?_⟩,?_,?_⟩
  · intro a ha b hb z hz ab _ rank bz az
    by_contra fail
    have low (c : α) (hc : c ∈ s) (ac : a < c) (bc : ¬ b ≤ c) : r c < r z :=
      Nat.lt_of_not_ge fun le => fail ⟨c,hc,ac,bc,le⟩
    have bound := mass_compare B base r a b z bz az s low ab
    rw [ite_eq_left hz,Nat.mul_comm (B ^ r z) B] at bound
    have := Nat.mul_le_mul_right B (mono b hb a ha rank)
    have := Nat.mul_lt_mul_of_pos_right large (Nat.pow_pos (n := r z) (by omega : 0 < B))
    omega
  · intro x hx y hy e
    have m := Nat.le_antisymm (mono x hx y hy e.le) (mono y hy x hx e.ge)
    have ep := e
    rw [eq x hx,eq y hy,m] at e
    rcases sep x hx y hy (Nat.add_left_cancel e) with le | le
    · exact le.eq_or_lt.resolve_right (fun lt => (rev x hx y hy lt).ne ep.symm)
    · exact (le.eq_or_lt.resolve_right (fun lt => (rev y hy x hx lt).ne ep)).symm
  · intro x hx y hy same
    rw [eq x hx,eq y hy,mass_same B r x y s same,Nat.add_le_add_iff_left]

theorem exists_injective (s : List α) (h : Legal s) :
    ∃ r, Ranking r s ∧ ∀ x ∈ s, ∀ y ∈ s, r x = r y → x = y := by
  classical
  obtain ⟨r,hr,inj,_⟩ := rank_by s h s.idxOf s.length
    (fun _ hx => (List.idxOf_lt_length_iff.mpr hx).le)
    (fun _ hx _ _ eq => Or.inl ((List.idxOf_inj hx).mp eq).le)
  exact ⟨r,hr,inj⟩

theorem exists_ranking (s : List α) (h : Legal s) : ∃ r, Ranking r s := by
  obtain ⟨r,hr,_⟩ := exists_injective s h
  exact ⟨r,hr⟩

end CompressedJump.Priority
