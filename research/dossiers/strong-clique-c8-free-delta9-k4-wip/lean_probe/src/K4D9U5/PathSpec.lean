module

public import K4D9U5.Cert

/-!
K4D9U5.PathSpec — first step of the graph-level soundness of check43 (LEAN_PLAN rev 16, item S1; native, Neon review
pending). Core Lean only. `pathEx`/`pjRaw` = true gives an explicit C[Q]-path (list of distinct Q-indices joined by
`adjQ` steps), which the rules R1–R3 turn into a C8 in G.
-/

@[expose] public section
namespace K4D9U5
open K4D9C5

/-- `walkOK R c l`: c, l₀, l₁, … is an R-walk -/
def walkOK (R : Nat → Nat → Bool) : Nat → List Nat → Prop
  | _, [] => True
  | c, w :: l => R c w = true ∧ walkOK R w l

/-- last vertex of the walk c, l -/
def lastOf : Nat → List Nat → Nat
  | c, [] => c
  | _, w :: l => lastOf w l

theorem testBit_or_shift (vis w x : Nat) :
    (vis ||| 1 <<< w).testBit x = (vis.testBit x || decide (w = x)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem mem_or_shift {vis w x : Nat} (h : mem (vis ||| 1 <<< w) x = false) : mem vis x = false ∧ x ≠ w := by
  rw [mem_iff_testBit, testBit_or_shift] at h
  rw [mem_iff_testBit]
  cases h1 : vis.testBit x <;> simp_all
  omega

theorem mem_self_shift (vis w : Nat) : mem (vis ||| 1 <<< w) w = true := by
  rw [mem_iff_testBit, testBit_or_shift]; simp

theorem pathEx_sound (q : Nat) (cq : List (Nat × Nat)) (tgt : Nat) : ∀ (len cur vis : Nat),
    pathEx q cq tgt len cur vis = true →
    ∃ l : List Nat, l.length = len ∧ walkOK (adjQ cq) cur l ∧ l.Nodup ∧ lastOf cur l = tgt ∧
      ∀ x ∈ l, x < q ∧ mem vis x = false := by
  intro len
  induction len with
  | zero =>
    intro cur vis h
    simp only [pathEx, beq_iff_eq] at h
    exact ⟨[], rfl, trivial, List.nodup_nil, h, fun x hx => by simp at hx⟩
  | succ len ih =>
    intro cur vis h
    simp only [pathEx, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨w, hwq, ⟨⟨⟨hadj, hvis⟩, _⟩, hrec⟩⟩ := h
    obtain ⟨l, hl, hwalk, hnd, hlast, hmem⟩ := ih w (vis ||| 1 <<< w) hrec
    refine ⟨w :: l, by simp [hl], ⟨hadj, hwalk⟩, ?_, hlast, ?_⟩
    · refine List.nodup_cons.2 ⟨fun hw => ?_, hnd⟩
      have := (hmem w hw).2
      rw [mem_self_shift] at this
      exact absurd this (by decide)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hwq, hvis⟩
      · exact ⟨(hmem x hx).1, (mem_or_shift (hmem x hx).2).1⟩

/-- pjRaw a b j = true: a C[Q]-path a = p₀, p₁, …, p_{j−1} = b of j distinct vertices -/
theorem pjRaw_sound (q : Nat) (cq : List (Nat × Nat)) (a b j : Nat) (h : pjRaw q cq a b j = true) :
    ∃ l : List Nat, l.length + 1 = j ∧ walkOK (adjQ cq) a l ∧ (a :: l).Nodup ∧ lastOf a l = b ∧ ∀ x ∈ l, x < q := by
  unfold pjRaw at h
  by_cases h0 : j = 0
  · subst h0; simp at h
  by_cases h1 : j = 1
  · subst h1
    have hab : a = b := by simpa using h
    exact ⟨[], rfl, trivial, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, hab, fun x hx => by simp at hx⟩
  · have e0 : (j == 0) = false := by simp [h0]
    have e1 : (j == 1) = false := by simp [h1]
    simp only [e0, e1, if_false, Bool.false_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨_, hp⟩ := h
    obtain ⟨l, hl, hwalk, hnd, hlast, hmem⟩ := pathEx_sound q cq b (j - 1) a (1 <<< a) hp
    refine ⟨l, by omega, hwalk, List.nodup_cons.2 ⟨fun ha => ?_, hnd⟩, hlast, fun x hx => (hmem x hx).1⟩
    have := (hmem a ha).2
    rw [mem_iff_testBit, Nat.one_shiftLeft, Nat.testBit_two_pow] at this
    simp at this

/-- `get3 (ptab q cq) a b j = pjRaw q cq a b j` for in-range indices -/
theorem get3_ptab (q : Nat) (cq : List (Nat × Nat)) (a b j : Nat) (ha : a < q) (hb : b < q) (hj : j < 8) :
    get3 (ptab q cq) a b j = pjRaw q cq a b j := by
  simp [get3, ptab, List.getD_eq_getElem?_getD, ha, hb, hj]

theorem get3_ptab_sound (q : Nat) (cq : List (Nat × Nat)) (a b j : Nat) (h : get3 (ptab q cq) a b j = true) :
    a < q ∧ b < q ∧ j < 8 ∧ pjRaw q cq a b j = true := by
  by_cases ha : a < q
  · by_cases hb : b < q
    · by_cases hj : j < 8
      · exact ⟨ha, hb, hj, by rwa [← get3_ptab q cq a b j ha hb hj]⟩
      · simp [get3, ptab, List.getD_eq_getElem?_getD, ha, hb, hj] at h
    · simp [get3, ptab, List.getD_eq_getElem?_getD, ha, hb] at h
  · simp [get3, ptab, List.getD_eq_getElem?_getD, ha] at h

end K4D9U5
end
