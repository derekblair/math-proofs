module

public import K4D9P.Cell43.BadQ
public import K4D9P.Cell43.Count
public import K4D9P.GoN

/-!
K4D9P.Cell43.Glue8 — the 5 + 3 Q case of the (4,3) link at Δ = 9 (phase B1; native, Neon review pending).
Labels 0..4 = A, 5..7 = B, no C-edge between A and B (`hcross`). `qm8Of C e` is the 13-bit mask over the 10 pairs inside A
and the 3 pairs inside B (`pp8`); `cQ_qm8Of` reads C[Q] off it; `count_genC` counts the U-avoiding edges of C through a
labelling covering every such edge (pairs need only cover C-edges). `close8_of`: `PQ8 E 0 0` (low-bit split of the 13-bit masks with E
bits, each subtree closed by a `go6` enumeration, `goN_sound` at width 13) and a survivor lemma `Surv8 E qm` for each (a `BadQ` job by relabelling, or an isolated label contradicting `hiso`).
-/

@[expose] public section
namespace K4D9P
open SimpleGraph K4D9C K4D9P.Cell43

universe u

section
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V}

def pp8 (p : Nat) : Nat × Nat := if p < 10 then pr (p + 11) else ((pr (p + 8)).1 + 5, (pr (p + 8)).2 + 5)

def qm8Of (C : SimpleGraph V) [DecidableRel C.Adj] (e : Nat → V) : Nat :=
  maskOf 13 fun p => decide (C.Adj (e (pp8 p).1) (e (pp8 p).2))

def cq8Of (qm : Nat) : List (Nat × Nat) := (List.range 13).filterMap fun p => if mem qm p then some (pp8 p) else none

omit [Fintype V] [DecidableEq V] in
theorem pp8_lt : ∀ p < 13, (pp8 p).1 < (pp8 p).2 ∧ (pp8 p).2 < 8 := by decide

omit [Fintype V] [DecidableEq V] in
theorem pp8_inj : ∀ p < 13, ∀ p' < 13, pp8 p = pp8 p' → p = p' := by decide

omit [Fintype V] [DecidableEq V] in
theorem pp8_coverA : ∀ a < 5, ∀ b < 5, a < b → ∃ p < 13, pp8 p = (a, b) := by decide

omit [Fintype V] [DecidableEq V] in
theorem pp8_coverB : ∀ a < 3, ∀ b < 3, a < b → ∃ p < 13, pp8 p = (a + 5, b + 5) := by decide

omit [Fintype V] [DecidableEq V] in
theorem pp8_cover (a b : Nat) (hb : b < 8) (hab : a < b) (hs : b < 5 ∨ 5 ≤ a) : ∃ p < 13, pp8 p = (a, b) := by
  rcases hs with hs | hs
  · exact pp8_coverA a (by omega) b hs hab
  · obtain ⟨p, hp, h⟩ := pp8_coverB (a - 5) (by omega) (b - 5) (by omega) (by omega)
    refine ⟨p, hp, ?_⟩
    rw [h]; congr 1 <;> omega

omit [Fintype V] [DecidableEq V] in
theorem mem_cq8Of {qm : Nat} {x : Nat × Nat} : x ∈ cq8Of qm ↔ ∃ p < 13, mem qm p = true ∧ pp8 p = x := by
  unfold cq8Of
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨p, hp, h⟩
    by_cases hm : mem qm p = true
    · rw [if_pos hm] at h; exact ⟨p, hp, hm, Option.some.inj h⟩
    · rw [if_neg hm] at h; exact absurd h (by simp)
  · rintro ⟨p, hp, hm, rfl⟩
    exact ⟨p, hp, by rw [if_pos hm]⟩

omit [Fintype V] [DecidableEq V] in
theorem mem_qm8Of (p : Nat) : mem (qm8Of C e) p = true ↔ p < 13 ∧ C.Adj (e (pp8 p).1) (e (pp8 p).2) := by
  rw [mem_iff_testBit, qm8Of, testBit_maskOf_iff]
  simp

omit [Fintype V] [DecidableEq V] in
theorem cQ_qm8Of (hcross : ∀ a < 5, ∀ b < 8, 5 ≤ b → ¬ C.Adj (e a) (e b)) (a b : Nat) (ha : a < 8) (hb : b < 8) :
    C.Adj (e a) (e b) ↔ adjQ (cq8Of (qm8Of C e)) a b = true := by
  rw [adjQ_iff, mem_cq8Of, mem_cq8Of]
  constructor
  · intro h
    rcases Nat.lt_trichotomy a b with hab | rfl | hab
    · have hs : b < 5 ∨ 5 ≤ a := by
        by_contra hn
        push Not at hn
        exact hcross a hn.2 b hb hn.1 h
      obtain ⟨p, hp, hpr⟩ := pp8_cover a b hb hab hs
      exact Or.inl ⟨p, hp, (mem_qm8Of p).2 ⟨hp, by rw [hpr]; exact h⟩, hpr⟩
    · exact absurd h (C.loopless.irrefl _)
    · have hs : a < 5 ∨ 5 ≤ b := by
        by_contra hn
        push Not at hn
        exact hcross b hn.2 a ha hn.1 h.symm
      obtain ⟨p, hp, hpr⟩ := pp8_cover b a ha hab hs
      exact Or.inr ⟨p, hp, (mem_qm8Of p).2 ⟨hp, by rw [hpr]; exact h.symm⟩, hpr⟩
  · rintro (⟨p, hp, hm, hpr⟩ | ⟨p, hp, hm, hpr⟩)
    · have := ((mem_qm8Of p).1 hm).2; rw [hpr] at this; exact this
    · have := ((mem_qm8Of p).1 hm).2; rw [hpr] at this; exact this.symm

omit [Fintype V] [DecidableEq V] in
theorem cq8Of_lt (qm : Nat) : ∀ x ∈ cq8Of qm, x.1 < 8 ∧ x.2 < 8 := by
  intro x hx
  obtain ⟨p, hp, _, rfl⟩ := mem_cq8Of.1 hx
  have := pp8_lt p hp
  omega

omit [Fintype V] [DecidableEq V] in
theorem qm8Of_lt : qm8Of C e < 2 ^ 13 := maskOf_lt _ _

/-- the canonical 5 + 3 form -/
theorem HypJ.to8 {cq F : List (Nat × Nat)} {need : Nat} (H : HypJ G C uu e 8 cq F need)
    (hcross : ∀ a < 5, ∀ b < 8, 5 ≤ b → ¬ C.Adj (e a) (e b)) :
    HypJ G C uu e 8 (cq8Of (qm8Of C e)) F need :=
  ⟨H.sc, H.free, H.deg, H.uinj, H.einj, H.ue, H.gU, fun a ha b hb => cQ_qm8Of hcross a b ha hb, cq8Of_lt _, H.Fdeg, H.big⟩

/-- `count_gen` with a pair list that only needs to cover the C-edges among the labels -/
theorem count_genC {C : Finset (Sym2 V)} {U : Finset V} (e : Nat → V) (q n : Nat) (pp : Nat → Nat × Nat)
    (hlt : ∀ p < n, (pp p).1 < (pp p).2 ∧ (pp p).2 < q) (hpinj : ∀ p < n, ∀ p' < n, pp p = pp p' → p = p')
    (hcov : ∀ a < q, ∀ b < q, a < b → s(e a, e b) ∈ C → ∃ p < n, pp p = (a, b)) (hloop : ∀ v, s(v, v) ∉ C)
    (einj : ∀ a < q, ∀ b < q, e a = e b → a = b)
    (hW : ∀ v w, s(v, w) ∈ C → v ∉ U → w ∉ U → ∃ a < q, e a = v) (heU : ∀ a < q, e a ∉ U) (m : Nat)
    (hm : ∀ p, mem m p = true ↔ p < n ∧ s(e (pp p).1, e (pp p).2) ∈ C) :
    (C.filter fun e => ∀ v ∈ e, v ∉ U).card = popc n m := by
  rw [popc_card]
  symm
  refine Finset.card_bij (fun p _ => s(e (pp p).1, e (pp p).2)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpn, hpC⟩ := (hm p).1 (Finset.mem_filter.1 hp).2
    have := hlt p hpn
    refine Finset.mem_filter.2 ⟨hpC, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact heU _ (by omega)
    · exact heU _ (by omega)
  · intro p hp p' hp' h
    have hpn := Finset.mem_range.1 (Finset.mem_filter.1 hp).1
    have hpn' := Finset.mem_range.1 (Finset.mem_filter.1 hp').1
    have l1 := hlt p hpn; have l2 := hlt p' hpn'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a1 := einj _ (by omega) _ (by omega) h1
      have a2 := einj _ (by omega) _ (by omega) h2
      exact hpinj p hpn p' hpn' (Prod.ext a1 a2)
    · have a1 := einj _ (by omega) _ (by omega) h1
      have a2 := einj _ (by omega) _ (by omega) h2
      omega
  · intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      have hv := hall v (Sym2.mem_mk_left v w)
      have hw := hall w (Sym2.mem_mk_right v w)
      obtain ⟨a, ha, rfl⟩ := hW v w hxC hv hw
      obtain ⟨b, hb, rfl⟩ := hW w (e a) (by rw [Sym2.eq_swap]; exact hxC) hw hv
      have hab : a ≠ b := fun h => by
        subst h; exact hloop _ hxC
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · obtain ⟨p, hp, hpe⟩ := hcov a ha b hb h hxC
        refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, (hm p).2 ⟨hp, by rw [hpe]; exact hxC⟩⟩, by rw [hpe]⟩
      · obtain ⟨p, hp, hpe⟩ := hcov b hb a ha h (by rw [Sym2.eq_swap]; exact hxC)
        refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 hp, (hm p).2 ⟨hp, by rw [hpe, Sym2.eq_swap]; exact hxC⟩⟩,
          by rw [hpe, Sym2.eq_swap]⟩

end

def Surv8 (E qm : Nat) : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (G C : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (uu e : Nat → V) (r : Nat), r < 11 →
    HypJ G C uu e 8 (cq8Of qm) (REPS.getD r []) (37 + (REPS.getD r []).length - E) → qm8Of C e = qm →
    (∀ a < 8, ∃ b < 8, C.Adj (e a) (e b)) → False

theorem Surv8.ofBad {E qm : Nat} (h : BadQ.{u} 8 (cq8Of qm) E) : Surv8.{u} E qm :=
  fun V _ _ G C _ _ uu e r hr H _ _ => h V G C uu e r hr H

theorem Surv8.ofIso {E qm : Nat} (a : Nat) (ha : a < 8) (hno : ∀ b < 8, adjQ (cq8Of qm) a b = false) :
    Surv8.{u} E qm := by
  intro _ _ _ _ C _ _ _ e _ _ H hq hiso
  obtain ⟨b, hb, h⟩ := hiso a ha
  have := (H.cQ a ha b hb).1 h
  rw [hno b hb] at this
  exact absurd this (by decide)

/-- every 13-bit mask with E bits extending inc (first k bits) is a survivor -/
def PQ8 (E k inc : Nat) : Prop :=
  ∀ qm, qm < 2 ^ 13 → (∀ p < k, mem qm p = mem inc p) → popc 13 qm = E → Surv8.{u} E qm

theorem PQ8_leaf {E k inc : Nat} {L : List Nat} (hk : k ≤ 13) (hinc : inc < 2 ^ k) (hg : go6 E L (13 - k) k inc = true)
    (hL : ∀ qm ∈ L, Surv8.{u} E qm) : PQ8.{u} E k inc :=
  fun qm hqm hmat hE => hL _ (goN_sound 13 E L (13 - k) k inc (by omega) hinc hg qm hqm hmat hE)

theorem PQ8_node {E k inc : Nat} (hinc : inc < 2 ^ k) (h0 : PQ8.{u} E (k + 1) inc) (h1 : PQ8.{u} E (k + 1) (inc ||| 2 ^ k)) :
    PQ8.{u} E k inc := by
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

theorem close8_of {E : Nat} (hroot : PQ8.{u} E 0 0)
    {V : Type u} [Fintype V] [DecidableEq V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj]
    {uu e : Nat → V} {cq : List (Nat × Nat)} (r : Nat) (hr : r < 11)
    (H : HypJ G C uu e 8 cq (REPS.getD r []) (37 + (REPS.getD r []).length - E))
    (hcross : ∀ a < 5, ∀ b < 8, 5 ≤ b → ¬ C.Adj (e a) (e b)) (hE : popc 13 (qm8Of C e) = E)
    (hiso : ∀ a < 8, ∃ b < 8, C.Adj (e a) (e b)) : False :=
  hroot _ qm8Of_lt (fun _ hp => absurd hp (Nat.not_lt_zero _)) hE V G C uu e r hr (H.to8 hcross) rfl hiso

end K4D9P
end
