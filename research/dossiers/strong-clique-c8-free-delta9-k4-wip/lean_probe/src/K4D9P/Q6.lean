module

public import K4D9P.QGlue
public import K4D9P.QTree

/-!
K4D9P.Q6 — the 6-vertex Q case of the (4,3) cell (bridge item B4, LEAN_PLAN rev 17; Δ = 9 port of K4D10G.Q6 for phase B1; native, Neon review pending).
`qm6Of C e` is the 15-bit C[Q]-mask over the pairs of {0..5} (`pr6 p = pr (p + 6)`), `cq6Of` its edge list.
`go6 E L` is a count-pruned exhaustive enumeration of 15-bit masks; `go6_sound`: every mask with E bits is in L.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V}

def pr6 (p : Nat) : Nat × Nat := pr (p + 6)

def qm6Of (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) : Nat :=
  maskOf 15 fun p => decide (C.Adj (e (pr6 p).1) (e (pr6 p).2))

def cq6Of (qm : Nat) : List (Nat × Nat) := (List.range 15).filterMap fun p => if mem qm p then some (pr6 p) else none

omit [Fintype V] [DecidableEq V] in
theorem pr6_lt : ∀ p < 15, (pr6 p).1 < (pr6 p).2 ∧ (pr6 p).2 < 6 := by decide

omit [Fintype V] [DecidableEq V] in
theorem pr6_cover : ∀ a < 6, ∀ b < 6, a < b → ∃ p < 15, pr6 p = (a, b) := by decide

omit [Fintype V] [DecidableEq V] in
theorem mem_cq6Of {qm : Nat} {x : Nat × Nat} : x ∈ cq6Of qm ↔ ∃ p < 15, mem qm p = true ∧ pr6 p = x := by
  unfold cq6Of
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hm : mem qm p = true
    · rw [if_pos hm] at h; exact ⟨p, hp, hm, Option.some.inj h⟩
    · rw [if_neg hm] at h; exact absurd h (by simp)
  · rintro ⟨p, hp, hm, rfl⟩
    exact ⟨p, hp, by rw [if_pos hm]⟩

omit [Fintype V] in
theorem mem_qm6Of (p : Nat) : mem (qm6Of C e) p = true ↔ p < 15 ∧ C.Adj (e (pr6 p).1) (e (pr6 p).2) := by
  rw [mem_iff_testBit, qm6Of, testBit_maskOf_iff]
  simp

omit [Fintype V] in
theorem cQ_qm6Of (a b : Nat) (ha : a < 6) (hb : b < 6) :
    C.Adj (e a) (e b) ↔ adjQ (cq6Of (qm6Of C e)) a b = true := by
  rw [adjQ_iff, mem_cq6Of, mem_cq6Of]
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨p, hp, hpr⟩ := pr6_cover a ha b hb hab
      exact Or.inl ⟨p, hp, (mem_qm6Of p).2 ⟨hp, by rw [hpr]; exact h⟩, hpr⟩
    · exact absurd h (C.loopless.irrefl _)
    · obtain ⟨p, hp, hpr⟩ := pr6_cover b hb a ha hab
      exact Or.inr ⟨p, hp, (mem_qm6Of p).2 ⟨hp, by rw [hpr]; exact h.symm⟩, hpr⟩
  · rintro (⟨p, hp, hm, hpr⟩ | ⟨p, hp, hm, hpr⟩)
    · have := ((mem_qm6Of p).1 hm).2; rw [hpr] at this; exact this
    · have := ((mem_qm6Of p).1 hm).2; rw [hpr] at this; exact this.symm

omit [Fintype V] [DecidableEq V] in
theorem cq6Of_lt (qm : Nat) : ∀ x ∈ cq6Of qm, x.1 < 6 ∧ x.2 < 6 := by
  intro x hx
  obtain ⟨p, hp, _, rfl⟩ := mem_cq6Of.1 hx
  have := pr6_lt p hp
  omega

omit [Fintype V] in
theorem qm6Of_lt : qm6Of C e < 2 ^ 15 := maskOf_lt _ _

/-- count-pruned enumeration of the 15-bit masks with E bits -/
def go6 (E : Nat) (L : List Nat) : Nat → Nat → Nat → Bool
  | 0, k, inc => decide (popc k inc ≠ E) || L.contains inc
  | n + 1, k, inc => (decide (popc k inc + (n + 1) < E) || decide (E < popc k inc)) ||
      (go6 E L n (k + 1) inc && go6 E L n (k + 1) (inc ||| 2 ^ k))

omit [Fintype V] [DecidableEq V] in
theorem go6_sound (E : Nat) (L : List Nat) : ∀ n k inc, k + n = 15 → inc < 2 ^ k → go6 E L n k inc = true →
    ∀ qm, qm < 2 ^ 15 → (∀ p < k, mem qm p = mem inc p) → popc 15 qm = E → qm ∈ L := by
  intro n
  induction n with
  | zero =>
    intro k inc hk hinc h qm hqm hmat hE
    simp only [go6] at h
    have hk' : k = 15 := by omega
    subst hk'
    have : qm = inc := by
      apply Nat.eq_of_testBit_eq
      intro p
      rcases Nat.lt_or_ge p 15 with hp | hp
      · have := hmat p hp
        rwa [mem_iff_testBit, mem_iff_testBit] at this
      · have h1 := mem_ge hqm hp
        have h2 := mem_ge hinc hp
        rw [mem_iff_testBit] at h1 h2
        rw [h1, h2]
    subst this
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact absurd hE h
    · simpa using h
  | succ n ih =>
    intro k inc hk hinc h qm hqm hmat hE
    simp only [go6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨h0, h1⟩
    · exfalso
      rw [popc_cntR] at h hE
      have hc : cntR (fun p => mem qm p) k = cntR (fun p => mem inc p) k := cntR_congr _ _ k hmat
      have h1 := cntR_split (fun p => mem qm p) k 15 (by omega)
      have h2 := cntR_tail (fun p => mem qm p) k 15
      have h3 := cntR_mono_n (fun p => mem qm p) k (15 - k)
      rw [show k + (15 - k) = 15 by omega] at h3
      omega
    · cases hb : mem qm k
      · refine ih (k + 1) inc (by omega) (Nat.lt_of_lt_of_le hinc (Nat.pow_le_pow_right (by omega) (by omega))) h0
          qm hqm ?_ hE
        intro p hp
        rcases Nat.lt_or_ge p k with h | h
        · exact hmat p h
        · have : p = k := by omega
          subst this; rw [hb, mem_ge hinc (Nat.le_refl _)]
      · refine ih (k + 1) (inc ||| 2 ^ k) (by omega) (Nat.or_lt_two_pow (Nat.lt_of_lt_of_le hinc
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_lt_pow_right (by omega) (by omega))) h1 qm hqm ?_ hE
        intro p hp
        rw [mem_or, mem_two_pow]
        rcases Nat.lt_or_ge p k with h | h
        · rw [hmat p h]; simp [Nat.ne_of_lt h]
        · have : p = k := by omega
          subst this; simp [hb]

omit [Fintype V] in
theorem q6_enum {E : Nat} {L : List Nat} (hg : go6 E L 15 0 0 = true) (hE : popc 15 (qm6Of C e) = E) :
    qm6Of C e ∈ L :=
  go6_sound E L 15 0 0 rfl (by decide) hg _ qm6Of_lt (fun p hp => absurd hp (by omega)) hE

/-- replace the Q-edge list by any list describing the same C[Q] -/
theorem HypJ.withCq {q : Nat} {cq F : List (Nat × Nat)} {need : Nat} (H : HypJ G C uu e q cq F need)
    (cq' : List (Nat × Nat)) (hc : ∀ a < q, ∀ b < q, (C.Adj (e a) (e b) ↔ adjQ cq' a b = true))
    (hlt : ∀ p ∈ cq', p.1 < q ∧ p.2 < q) : HypJ G C uu e q cq' F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, H.einj, H.ue, H.gU, hc, hlt, H.Fdeg, H.big⟩

/-- the canonical 6-vertex form -/
theorem HypJ.to6 {cq F : List (Nat × Nat)} {need : Nat} (H : HypJ G C uu e 6 cq F need) :
    HypJ G C uu e 6 (cq6Of (qm6Of C e)) F need :=
  H.withCq _ (fun a ha b hb => cQ_qm6Of a b ha hb) (cq6Of_lt _)

end K4D9P
end
