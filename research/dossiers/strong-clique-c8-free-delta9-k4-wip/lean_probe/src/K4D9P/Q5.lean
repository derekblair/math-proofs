module

public import K4D9P.QGlue
public import K4D9P.QTree

/-!
K4D9P.Q5 — the 5-vertex Q case of the (4,3) cell at Δ = 9 (phase B1 link; copy of K4D9P.Q6 with 5 labels; native, Neon review
pending). `qm5Of C e` is the 10-bit C[Q]-mask over the pairs of {0..4} (`pr5 p = pr (p + 11)`), `cq5Of` its edge list.
`HypJ.to5`: canonical 5-vertex form. With e(Q) = 10 the mask is full (`full5`), i.e. Q = K₅.
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V}

def pr5 (p : Nat) : Nat × Nat := pr (p + 11)

def qm5Of (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) : Nat :=
  maskOf 10 fun p => decide (C.Adj (e (pr5 p).1) (e (pr5 p).2))

def cq5Of (qm : Nat) : List (Nat × Nat) := (List.range 10).filterMap fun p => if mem qm p then some (pr5 p) else none

omit [Fintype V] [DecidableEq V] in
theorem pr5_lt : ∀ p < 10, (pr5 p).1 < (pr5 p).2 ∧ (pr5 p).2 < 5 := by decide

omit [Fintype V] [DecidableEq V] in
theorem pr5_cover : ∀ a < 5, ∀ b < 5, a < b → ∃ p < 10, pr5 p = (a, b) := by decide

omit [Fintype V] [DecidableEq V] in
theorem mem_cq5Of {qm : Nat} {x : Nat × Nat} : x ∈ cq5Of qm ↔ ∃ p < 10, mem qm p = true ∧ pr5 p = x := by
  unfold cq5Of
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hm : mem qm p = true
    · rw [if_pos hm] at h; exact ⟨p, hp, hm, Option.some.inj h⟩
    · rw [if_neg hm] at h; exact absurd h (by simp)
  · rintro ⟨p, hp, hm, rfl⟩
    exact ⟨p, hp, by rw [if_pos hm]⟩

omit [Fintype V] in
theorem mem_qm5Of (p : Nat) : mem (qm5Of C e) p = true ↔ p < 10 ∧ C.Adj (e (pr5 p).1) (e (pr5 p).2) := by
  rw [mem_iff_testBit, qm5Of, testBit_maskOf_iff]
  simp

omit [Fintype V] in
theorem cQ_qm5Of (a b : Nat) (ha : a < 5) (hb : b < 5) :
    C.Adj (e a) (e b) ↔ adjQ (cq5Of (qm5Of C e)) a b = true := by
  rw [adjQ_iff, mem_cq5Of, mem_cq5Of]
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · obtain ⟨p, hp, hpr⟩ := pr5_cover a ha b hb hab
      exact Or.inl ⟨p, hp, (mem_qm5Of p).2 ⟨hp, by rw [hpr]; exact h⟩, hpr⟩
    · exact absurd h (C.loopless.irrefl _)
    · obtain ⟨p, hp, hpr⟩ := pr5_cover b hb a ha hab
      exact Or.inr ⟨p, hp, (mem_qm5Of p).2 ⟨hp, by rw [hpr]; exact h.symm⟩, hpr⟩
  · rintro (⟨p, hp, hm, hpr⟩ | ⟨p, hp, hm, hpr⟩)
    · have := ((mem_qm5Of p).1 hm).2; rw [hpr] at this; exact this
    · have := ((mem_qm5Of p).1 hm).2; rw [hpr] at this; exact this.symm

omit [Fintype V] [DecidableEq V] in
theorem cq5Of_lt (qm : Nat) : ∀ x ∈ cq5Of qm, x.1 < 5 ∧ x.2 < 5 := by
  intro x hx
  obtain ⟨p, hp, _, rfl⟩ := mem_cq5Of.1 hx
  have := pr5_lt p hp
  omega

omit [Fintype V] in
theorem qm5Of_lt : qm5Of C e < 2 ^ 10 := maskOf_lt _ _


/-- the canonical 5-vertex form -/
theorem HypJ.to5 {cq F : List (Nat × Nat)} {need : Nat} (H : HypJ G C uu e 5 cq F need) :
    HypJ G C uu e 5 (cq5Of (qm5Of C e)) F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, H.einj, H.ue, H.gU, fun a ha b hb => cQ_qm5Of a b ha hb, cq5Of_lt _, H.Fdeg, H.big⟩


end K4D9P
end
