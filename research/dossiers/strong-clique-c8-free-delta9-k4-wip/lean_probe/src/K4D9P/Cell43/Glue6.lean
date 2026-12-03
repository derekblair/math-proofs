module

public import K4D9P.Cell43.BadQ
public import K4D9P.Q6

/-!
K4D9P.Cell43.Glue6 — generic glue for the 6-vertex Q case of the (4,3) link at Δ = 9 (phase B1; native, Neon review
pending). `close6_of`: from `PQ6 E 0 0` — a split of the 15-bit masks by their low bits into subtrees, each closed by an exhaustive
`go6` enumeration of its masks (`PQ6_leaf`) — and a survivor lemma `Surv6 E qm` for each mask (a `BadQ` job by relabelling, or an isolated label contradicting `hiso`).
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D9P.Cell43

universe u

def Surv6 (E qm : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (uu e : Nat → V) (r : Nat), r < 11 →
    HypJ G C uu e 6 (cq6Of qm) (REPS.getD r []) (37 + (REPS.getD r []).length - E) → qm6Of C e = qm →
    (∀ a < 6, ∃ b < 6, C.Adj (e a) (e b)) → False

theorem Surv6.ofBad {E qm : Nat} (h : BadQ.{u} 6 (cq6Of qm) E) : Surv6.{u} E qm :=
  fun V _ _ G C _ _ uu e r hr H _ _ => h V G C uu e r hr H

theorem Surv6.ofIso {E qm : Nat} (a : Nat) (ha : a < 6) (hno : ∀ b < 6, adjQ (cq6Of qm) a b = false) :
    Surv6.{u} E qm := by
  intro _ _ _ _ C _ _ _ e _ _ _ hq hiso
  obtain ⟨b, hb, h⟩ := hiso a ha
  have := (cQ_qm6Of (C := C) (e := e) a b ha hb).1 h
  rw [hq, hno b hb] at this
  exact absurd this (by decide)

/-- every 15-bit mask with E bits extending inc (first k bits) is a survivor -/
def PQ6 (E k inc : Nat) : Prop :=
  ∀ qm, qm < 2 ^ 15 → (∀ p < k, mem qm p = mem inc p) → popc 15 qm = E → Surv6.{u} E qm

theorem PQ6_leaf {E k inc : Nat} {L : List Nat} (hk : k ≤ 15) (hinc : inc < 2 ^ k) (hg : go6 E L (15 - k) k inc = true)
    (hL : ∀ qm ∈ L, Surv6.{u} E qm) : PQ6.{u} E k inc :=
  fun qm hqm hmat hE => hL _ (go6_sound E L (15 - k) k inc (by omega) hinc hg qm hqm hmat hE)

theorem PQ6_node {E k inc : Nat} (hinc : inc < 2 ^ k) (h0 : PQ6.{u} E (k + 1) inc) (h1 : PQ6.{u} E (k + 1) (inc ||| 2 ^ k)) :
    PQ6.{u} E k inc := by
  intro qm hqm hmat hE
  cases hb : mem qm k
  · refine h0 qm hqm ?_ hE
    intro p hp
    rcases Nat.lt_or_ge p k with h | h
    · exact hmat p h
    · have : p = k := by omega
      subst this; rw [hb, mem_ge hinc (Nat.le_refl _)]
  · refine h1 qm hqm ?_ hE
    intro p hp
    rw [mem_or, mem_two_pow]
    rcases Nat.lt_or_ge p k with h | h
    · rw [hmat p h]; simp [Nat.ne_of_lt h]
    · have : p = k := by omega
      subst this; simp [hb]

theorem close6_of {E : Nat} (hroot : PQ6.{u} E 0 0)
    {V : Type u} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} {cq : List (Nat × Nat)} (r : Nat) (hr : r < 11)
    (H : HypJ G C uu e 6 cq (REPS.getD r []) (37 + (REPS.getD r []).length - E)) (hE : popc 15 (qm6Of C e) = E)
    (hiso : ∀ a < 6, ∃ b < 6, C.Adj (e a) (e b)) : False :=
  hroot _ qm6Of_lt (fun _ hp => absurd hp (Nat.not_lt_zero _)) hE V G C uu e r hr H.to6 rfl hiso

end K4D9P
end
