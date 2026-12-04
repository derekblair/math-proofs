module

public import K4D9U6.PathSpec

/-!
K4D9U6.TabSpec — soundness item S1b (LEAN_PLAN rev 16; K4D9U6 copy by nu3/mknu.py; native, Neon review pending). Core Lean only.
Meaning of the bitmask tables of `mkCtx`: a set bit in r1forb / r2bad / h7 / conf comes from a concrete C[Q]-path
(`get3 (ptab q cq)`) and a U-path entry (`badUp`), as the rules R1–R3 state.
-/

@[expose] public section
namespace K4D9U6
open K4D9C6

/-- the mask builder used inside `mkCtx` -/
def maskOf (q : Nat) (p : Nat → Bool) : Nat :=
  (List.range q).foldl (fun acc b => if p b then acc + 2 ^ b else acc) 0

theorem maskOf_succ (q : Nat) (p : Nat → Bool) :
    maskOf (q + 1) p = maskOf q p + (if p q then 2 ^ q else 0) := by
  unfold maskOf
  rw [List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  split <;> simp

theorem maskOf_lt (p : Nat → Bool) : ∀ q, maskOf q p < 2 ^ q := by
  intro q
  induction q with
  | zero => simp [maskOf]
  | succ q ih =>
    rw [maskOf_succ, Nat.pow_succ]
    split <;> omega

theorem testBit_maskOf (p : Nat → Bool) : ∀ q b, (maskOf q p).testBit b = true → b < q ∧ p b = true := by
  intro q
  induction q with
  | zero => intro b h; simp [maskOf] at h
  | succ q ih =>
    intro b h
    rw [maskOf_succ] at h
    have hl := maskOf_lt p q
    by_cases hpq : p q = true
    · rw [if_pos hpq, Nat.add_comm] at h
      rcases Nat.lt_trichotomy b q with hb | hb | hb
      · rw [Nat.testBit_two_pow_add_gt hb] at h
        exact ⟨by omega, (ih b h).2⟩
      · subst hb; exact ⟨by omega, hpq⟩
      · have : 2 ^ q + maskOf q p < 2 ^ b := by
          have : 2 ^ (q + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
          rw [Nat.pow_succ] at this; omega
        rw [Nat.testBit_lt_two_pow this] at h; exact absurd h (by decide)
    · rw [if_neg hpq, Nat.add_zero] at h
      have := ih b h; exact ⟨by omega, this.2⟩

theorem mem_maskOf {q : Nat} {p : Nat → Bool} {b : Nat} (h : mem (maskOf q p) b = true) : b < q ∧ p b = true := by
  rw [mem_iff_testBit] at h; exact testBit_maskOf p q b h

theorem getD_map_range {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) (h : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_map_range_ge {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat) (h : ¬ i < n) :
    ((List.range n).map f).getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]

/-- `badUp` of mkCtx -/
def badUpT (F : List (Nat × Nat)) (m : List Nat) (u v k s : Nat) : Bool := k ≥ 1 && getN3 (upTab F m) u v k ≥ s + 1

def pjT (q : Nat) (cq : List (Nat × Nat)) (a b j : Nat) : Bool := get3 (ptab q cq) a b j

theorem mem_zero (i : Nat) : mem 0 i = false := by rw [mem_iff_testBit]; simp

/-- r1forb -/
theorem r1forb_spec (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (a b uv : Nat)
    (h : mem (getLL (mkCtx q cq F m).r1forb a b) uv = true) :
    a < q ∧ b < q ∧ uv < 36 ∧ ∃ j, j < 8 ∧ j ≠ 0 ∧ pjT q cq a b j = true ∧ (uv / 6 ≠ uv % 6 ∨ j = 7) ∧
      badUpT F m (uv % 6) (uv / 6) (8 - j) j = true := by
  unfold getLL at h
  by_cases ha : a < q
  · by_cases hb : b < q
    · simp only [mkCtx] at h
      rw [getD_map_range _ _ _ _ ha, getD_map_range _ _ _ _ hb] at h
      have e : ∀ (r : Nat → Bool), (List.range 36).foldl (fun acc uv => if r uv then acc + 2 ^ uv else acc) 0 =
          maskOf 36 r := fun _ => rfl
      rw [e] at h
      obtain ⟨huv, hp⟩ := mem_maskOf h
      refine ⟨ha, hb, huv, ?_⟩
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
        beq_iff_eq] at hp
      obtain ⟨j, hj, ⟨⟨⟨hj0, hpj⟩, hor⟩, hbad⟩⟩ := hp
      exact ⟨j, hj, hj0, hpj, hor, by simp only [badUpT, Bool.and_eq_true]; exact hbad⟩
    · simp only [mkCtx] at h
      rw [getD_map_range _ _ _ _ ha, getD_map_range_ge _ _ _ _ hb, mem_zero] at h; exact absurd h (by decide)
  · simp only [mkCtx] at h
    rw [getD_map_range_ge _ _ _ _ ha] at h; simp [mem_zero] at h

/-- r2bad -/
theorem r2bad_spec (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (u b v a : Nat)
    (h : mem ((((mkCtx q cq F m).r2bad.getD u []).getD b []).getD v 0) a = true) :
    u < 6 ∧ b < q ∧ v < 6 ∧ a < q ∧ ∃ j, j < 7 ∧ j ≠ 0 ∧ pjT q cq a b j = true ∧ (u ≠ v ∨ j = 6) ∧
      badUpT F m v u (7 - j) (j + 1) = true := by
  by_cases hu : u < 6
  · by_cases hb : b < q
    · by_cases hv : v < 6
      · simp only [mkCtx] at h
        rw [getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hb, getD_map_range _ _ _ _ hv] at h
        obtain ⟨ha, hp⟩ := mem_maskOf (q := q) h
        refine ⟨hu, hb, hv, ha, ?_⟩
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
          beq_iff_eq] at hp
        obtain ⟨j, hj, ⟨⟨⟨hj0, hpj⟩, hor⟩, hbad⟩⟩ := hp
        exact ⟨j, hj, hj0, hpj, hor, by simp only [badUpT, Bool.and_eq_true]; exact hbad⟩
      · simp only [mkCtx] at h
        rw [getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hb, getD_map_range_ge _ _ _ _ hv, mem_zero] at h
        exact absurd h (by decide)
    · simp only [mkCtx] at h
      rw [getD_map_range _ _ _ _ hu, getD_map_range_ge _ _ _ _ hb] at h; simp [mem_zero] at h
  · simp only [mkCtx] at h
    rw [getD_map_range_ge _ _ _ _ hu] at h; simp [mem_zero] at h

/-- h7 -/
theorem h7_spec (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (a b : Nat)
    (h : mem (getL (mkCtx q cq F m).h7 a) b = true) : a < q ∧ b < q ∧ a ≠ b ∧ pjT q cq a b 7 = true := by
  unfold getL at h
  by_cases ha : a < q
  · simp only [mkCtx] at h
    rw [getD_map_range _ _ _ _ ha] at h
    obtain ⟨hb, hp⟩ := mem_maskOf (q := q) h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    exact ⟨ha, hb, hp.1, hp.2⟩
  · simp only [mkCtx] at h
    rw [getD_map_range_ge _ _ _ _ ha, mem_zero] at h; exact absurd h (by decide)

/-- conf -/
theorem conf_spec (q : Nat) (cq F : List (Nat × Nat)) (m : List Nat) (u v a b : Nat)
    (h : mem ((((mkCtx q cq F m).conf.getD u []).getD v []).getD a 0) b = true) :
    u < 6 ∧ v < 6 ∧ a < q ∧ b < q ∧ ∃ j, j < 6 ∧ j ≠ 0 ∧ pjT q cq a b j = true ∧ (u ≠ v ∨ j = 5) ∧
      badUpT F m v u (6 - j) (j + 2) = true := by
  by_cases hu : u < 6
  · by_cases hv : v < 6
    · by_cases ha : a < q
      · simp only [mkCtx] at h
        rw [getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv, getD_map_range _ _ _ _ ha] at h
        obtain ⟨hb, hp⟩ := mem_maskOf (q := q) h
        refine ⟨hu, hv, ha, hb, ?_⟩
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true,
          beq_iff_eq] at hp
        obtain ⟨j, hj, ⟨⟨⟨hj0, hpj⟩, hor⟩, hbad⟩⟩ := hp
        exact ⟨j, hj, hj0, hpj, hor, by simp only [badUpT, Bool.and_eq_true]; exact hbad⟩
      · simp only [mkCtx] at h
        rw [getD_map_range _ _ _ _ hu, getD_map_range _ _ _ _ hv, getD_map_range_ge _ _ _ _ ha, mem_zero] at h
        exact absurd h (by decide)
    · simp only [mkCtx] at h
      rw [getD_map_range _ _ _ _ hu, getD_map_range_ge _ _ _ _ hv] at h; simp [mem_zero] at h
  · simp only [mkCtx] at h
    rw [getD_map_range_ge _ _ _ _ hu] at h; simp [mem_zero] at h

end K4D9U6
end
