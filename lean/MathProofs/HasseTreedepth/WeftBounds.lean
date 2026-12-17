import MathProofs.HasseTreedepth.WeftOne

/-!
# Profiles of circuits of depth at most two are narrow

The graph construction of `WeftClique.lean` handles a **narrow** normal form: every large-gate
leaf has rows of at most two literals. This file shows that the normal form of a well-formed
circuit of weft at most one and depth at most two is narrow, with a bound on the number of rows.

* `maxIn C`: the largest number of inputs of a gate of `C`.
* `BigOK B w`: a leaf whose large gate, if it is one, has width at most `w` and at most `B`
  rows.
* `prof_one_big`: a profile with flag true at budget one has large-gate leaves of width at most
  one, with at most `maxIn C` rows: a gate whose inputs are all circuit inputs, with at least
  three of them, gives a product or a sum of single literals.
* `prof_two_big`: a profile with flag true at budget two has large-gate leaves of width at most
  two, with at most `4 * maxIn C` rows. The width is the clause bound at budget one.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-- The largest number of inputs of a gate of `C`. -/
def maxIn (C : Circuit) : ℕ := (C.gates.map fun g => g.ins.length).foldr max 0

theorem ins_length_le_maxIn (C : Circuit) {i : ℕ} (h : i < C.gates.length) :
    (C.gates.getD i Gate.dflt).ins.length ≤ maxIn C := by
  simp only [maxIn]
  exact List.foldr_max_ge (f := fun g : Gate => g.ins.length) (List.mem_of_getD C.gates Gate.dflt h)

/-- A leaf whose large gate, if it is one, has width at most `w` and at most `B` rows. -/
def BigOK (B w : ℕ) : Leaf → Prop := fun z => z.isBig = true → z.g.width ≤ w ∧ z.g.lits.length ≤ B

theorem BigOK.mono {B B' w w' : ℕ} (hB : B ≤ B') (hw : w ≤ w') {z : Leaf} (h : BigOK B w z) :
    BigOK B' w' z := fun hb => ⟨(h hb).1.trans hw, (h hb).2.trans hB⟩

theorem litP_bigOK {B w : ℕ} (l : Lit) : (Prof.litP l).Leaves (BigOK B w) := by
  have h : ∀ t ∈ ([[Leaf.lit l]] : List (List Leaf)), ∀ z ∈ t, BigOK B w z := by
    intro t ht z hz
    simp only [List.mem_singleton] at ht hz
    rw [ht] at hz
    simp only [List.mem_singleton] at hz
    rw [hz]
    intro hb
    simp [Leaf.isBig_lit] at hb
  exact ⟨h, h⟩

theorem BigOK_neg {B w : ℕ} {z : Leaf} (h : BigOK B w z) : BigOK B w z.neg := by
  intro hb
  have h1 := h (z.isBig_neg ▸ hb)
  refine ⟨?_, ?_⟩
  · rw [Leaf.g_neg, Big.width_dual]
    exact h1.1
  · rw [Leaf.g_neg]
    show (z.g.lits.map _).length ≤ B
    rw [List.length_map]
    exact h1.2

theorem andP_bigOK {B w : ℕ} {p q : Prof} (hp : p.Leaves (BigOK B w)) (hq : q.Leaves (BigOK B w)) :
    (Prof.andP p q).Leaves (BigOK B w) := Prof.leaves_andP hp hq

theorem orP_bigOK {B w : ℕ} {p q : Prof} (hp : p.Leaves (BigOK B w)) (hq : q.Leaves (BigOK B w)) :
    (Prof.orP p q).Leaves (BigOK B w) := Prof.leaves_orP hp hq

theorem negP_bigOK {B w : ℕ} {p : Prof} (hp : p.Leaves (BigOK B w)) :
    (Prof.negP p).Leaves (BigOK B w) := Prof.leaves_negP (fun _ hz => BigOK_neg hz) hp

theorem bigP_bigOK {B w : ℕ} {b : Big} (hw : b.width ≤ w) (hb : b.lits.length ≤ B) :
    (Prof.bigP b).Leaves (BigOK B w) := by
  have h : ∀ t ∈ ([[Leaf.gate b]] : List (List Leaf)), ∀ z ∈ t, BigOK B w z := by
    intro t ht z hz
    simp only [List.mem_singleton] at ht hz
    rw [ht] at hz
    simp only [List.mem_singleton] at hz
    rw [hz]
    exact fun _ => ⟨hw, hb⟩
  exact ⟨h, h⟩

theorem flatMap_cnf_length {ps : List Prof} {B : ℕ} (h : ∀ q ∈ ps, q.cnf.length ≤ B) :
    (ps.flatMap fun q => q.cnf.map fun cl => cl.map Leaf.l).length ≤ ps.length * B := by
  rw [List.length_flatMap]
  calc (ps.map fun q => (q.cnf.map fun cl => cl.map Leaf.l).length).sum
      ≤ (ps.map fun q => B).sum := List.sum_le_sum (fun q hq => by rw [List.length_map]; exact h q hq)
    _ = ps.length * B := by simp

theorem flatMap_dnf_length {ps : List Prof} {B : ℕ} (h : ∀ q ∈ ps, q.dnf.length ≤ B) :
    (ps.flatMap fun q => q.dnf.map fun t => t.map Leaf.l).length ≤ ps.length * B := by
  rw [List.length_flatMap]
  calc (ps.map fun q => (q.dnf.map fun t => t.map Leaf.l).length).sum
      ≤ (ps.map fun q => B).sum := List.sum_le_sum (fun q hq => by rw [List.length_map]; exact h q hq)
    _ = ps.length * B := by simp

theorem bigAnd_width {ps : List Prof} {w : ℕ} (h : ∀ q ∈ ps, ∀ cl ∈ q.cnf, cl.length ≤ w) :
    (Prof.bigAnd ps).width ≤ w := by
  refine List.le_foldr_max ?_
  intro s hs
  obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.1 hs
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hs'
  rw [List.length_map]
  exact h q hq cl hcl

theorem bigOr_width {ps : List Prof} {w : ℕ} (h : ∀ q ∈ ps, ∀ t ∈ q.dnf, t.length ≤ w) :
    (Prof.bigOr ps).width ≤ w := by
  refine List.le_foldr_max ?_
  intro s hs
  obtain ⟨q, hq, hs'⟩ := List.mem_flatMap.1 hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs'
  rw [List.length_map]
  exact h q hq t ht

/-! ### Budget zero -/

theorem prof_zero_of_gate (C : Circuit) {v : ℕ} (h : ¬ v < C.n) :
    prof 0 C v = (Prof.dflt, false) := by simp [prof, h]

/-- From a budget-zero profile with flag true. -/
theorem prof_zero_of_flag {C : Circuit} {v : ℕ} {q : Prof} (h : prof 0 C v = (q, true)) :
    v < C.n ∧ q = Prof.litP ⟨v, true⟩ := by
  by_cases hv : v < C.n
  · have h' := h.symm.trans (prof_zero_input C hv)
    simp only [Prod.mk.injEq, and_true] at h'
    exact ⟨hv, h'⟩
  · rw [prof_zero_of_gate C hv] at h
    exact absurd h (by simp)

theorem all_map_flag {α : Type} {l : List α} {f : α → Bool} (h : (l.map f).all id = true) {a : α}
    (ha : a ∈ l) : f a = true := (List.all_eq_true.1 h) _ (List.mem_map_of_mem ha)

/-- A flag-true profile of a pair-valued function, paired with its flag. -/
theorem pair_of_flag {α : Type} {f : α → Prof × Bool} {a : α} (h : (f a).2 = true) :
    f a = ((f a).1, true) := by rw [Prod.mk.injEq]; exact ⟨rfl, h⟩

/-- Destructure a flag-true profile of a gate at budget `d + 1`. -/
theorem prof_gate_of_flag (d : ℕ) (C : Circuit) {v : ℕ} {q : Prof} (hv : ¬ v < C.n)
    (h : prof (d + 1) C v = (q, true)) :
    ∃ i g, v = C.n + i ∧ i < C.gates.length ∧ C.gates.getD i Gate.dflt = g ∧
      gateOK C.n i g = true ∧
      profGate g (g.ins.map fun j => (prof d C j).1) = (q, true) ∧
      (g.ins.map fun j => (prof d C j).2).all id = true := by
  rw [prof_succ_gate d C hv] at h
  split at h
  · next hok =>
    obtain ⟨i, rfl⟩ : ∃ i, v = C.n + i := ⟨v - C.n, by omega⟩
    rw [Nat.add_sub_cancel_left] at h hok
    obtain ⟨g, hg⟩ : ∃ g, C.gates.getD i Gate.dflt = g := ⟨_, rfl⟩
    rw [hg] at h hok
    have hgok := (gateOK_iff C.n i g).1 hok
    have hilen : i < C.gates.length := by
      by_contra hc
      have hd : g = Gate.dflt := by rw [← hg]; exact List.getD_eq_default Gate.dflt (by omega)
      rw [hd] at hgok
      exact absurd hgok.2.1 (by simp [Gate.dflt])
    have hprof : profGate g (g.ins.map fun j => (prof d C j).1) = (q, true) := by
      rw [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2⟩ := h
      simp only [Bool.and_eq_true] at h2
      exact ⟨h1, h2.2⟩
    exact ⟨i, g, rfl, hilen, hg, hok, hprof, by
      rw [Prod.mk.injEq] at h
      simp only [Bool.and_eq_true] at h
      exact h.2.1⟩
  · exact absurd h (by simp)

/-! ### Budget one -/

/-- A profile with flag true at budget one has large-gate leaves of width at most two, with at
most `maxIn C` rows: a gate whose inputs are all circuit inputs gives a product or a sum of
single literals, one per input. -/
theorem prof_one_big {C : Circuit} {j : ℕ} {q : Prof} (h : prof 1 C j = (q, true)) :
    q.Leaves (BigOK (maxIn C) 2) := by
  by_cases hj : j < C.n
  · rw [prof_succ_input 0 C hj] at h
    cases congrArg Prod.fst h
    exact litP_bigOK _
  · obtain ⟨i, g, -, hi, -, hok, hprof, hflag⟩ := prof_gate_of_flag (d := 0) C hj h
    have hgok := (gateOK_iff C.n i g).1 hok
    -- every input is a circuit input, profiled by its literal
    have hin : ∀ j' ∈ g.ins, prof 0 C j' = (Prof.litP ⟨j', true⟩, true) := by
      intro j' hj'
      obtain ⟨hjv, hq⟩ := prof_zero_of_flag (pair_of_flag (all_map_flag hflag hj'))
      rw [hq]
      exact prof_zero_input C hjv
    have hps : g.ins.map (fun j' => (prof 0 C j').1) = g.ins.map fun j' => Prof.litP ⟨j', true⟩ :=
      List.map_congr_left fun j' hj' => congrArg Prod.fst (hin j' hj')
    rw [hps] at hprof
    -- the profiles of the inputs
    have hlit : ∀ x ∈ g.ins.map (fun j' : ℕ => Prof.litP ⟨j', true⟩),
        x.Leaves (BigOK (maxIn C) 2) ∧ x.cnf.length ≤ 1 ∧ ∀ cl ∈ x.cnf, cl.length ≤ 2 ∧
          x.dnf.length ≤ 1 ∧ ∀ t ∈ x.dnf, t.length ≤ 2 := by
      intro x hx
      obtain ⟨j', -, rfl⟩ := List.mem_map.1 hx
      refine ⟨litP_bigOK _, ?_, ?_, ?_, ?_⟩ <;> simp [Prof.litP]
    have hlen : (g.ins.map (fun j' : ℕ => Prof.litP ⟨j', true⟩)).length ≤ maxIn C := by
      rw [List.length_map]
      exact ins_length_le_maxIn C hi
    -- the gate
    have key : ∀ k : GateKind, (profGate ⟨k, []⟩ (g.ins.map (fun j' : ℕ => Prof.litP ⟨j', true⟩))).2 = true →
        (profGate ⟨k, []⟩ (g.ins.map (fun j' : ℕ => Prof.litP ⟨j', true⟩))).1 =
          (profGate g (g.ins.map fun j' => (prof 0 C j').1)).1 := by
      intro k _
      rw [← hps]
      rw [profGate_kind]
    clear hps
    rw [profGate_kind g.kind g.ins] at hprof
    have hprof2 := hprof
    obtain ⟨hprof1, hprof2'⟩ := Prod.mk.inj hprof
    -- by the kind of the gate
    rcases g.kind with ⟨_, hk | hk | hk⟩ <;> rw [hk] at hprof1 hprof2' ⊢ <;>
      [skip; skip; skip]
    all_goals
      first
      | exact absurd hprof2' (by rw [profGate_nil]; simp)
      | skip
    cases hk : g.kind
    · exact absurd hprof2' (by rw [profGate_nil] at hk; simp)
    · rename_i k
      cases k
      · -- and
        rcases profGate_inv_and _ hprof2' with ⟨p, hp, h1⟩ | ⟨p, r, hp, h1⟩ | ⟨p, r, s, rest, hp, hpure, h1⟩
        · rw [h1]; have := (hlt _ (hp ▸ List.mem_singleton.2 rfl)).1; rw [← hprof1]; exact this
        · rw [h1]; rw [← hprof1]
          exact andP_bigOK (hlt _ (by rw [hp]; simp)).1 (hlt _ (by rw [hp]; simp)).1
        · rw [h1]; rw [← hprof1]
          exact bigP_bigOK (bigAnd_width fun q hq => (hlt q hq).2.1)
            ((flatMap_cnf_length fun q hq => (hlt q hq).1).trans (by rw [hlen]; omega))
      · -- or
        rcases profGate_inv_or _ hprof2' with ⟨p, hp, h1⟩ | ⟨p, r, hp, h1⟩ | ⟨p, r, s, rest, hp, hpure, h1⟩
        · rw [h1]; have := (hlt _ (hp ▸ List.mem_singleton.2 rfl)).1; rw [← hprof1]; exact this
        · rw [h1]; rw [← hprof1]
          exact orP_bigOK (hlt _ (by rw [hp]; simp)).1 (hlt _ (by rw [hp]; simp)).1
        · rw [h1]; rw [← hprof1]
          exact bigP_bigOK (bigOr_width fun q hq => (hlt q hq).2.2.2)
            ((flatMap_dnf_length fun q hq => (hlt q hq).2.1).trans (by rw [hlen]; omega))
      · -- not
        obtain ⟨p, hp, h1⟩ := profGate_inv_not _ hprof2'
        rw [h1]; rw [← hprof1]
        exact negP_bigOK (hlt _ (by rw [hp]; simp)).1

/-! ### Budget two -/

/-- A profile with flag true at budget two has large-gate leaves of width at most two, with at
most `4 * maxIn C` rows. -/
theorem prof_two_big {C : Circuit} {v : ℕ} {p : Prof} (h : prof 2 C v = (p, true)) :
    p.Leaves (BigOK (4 * maxIn C) 2) := by
  by_cases hv : v < C.n
  · rw [prof_succ_input 1 C hv] at h
    cases congrArg Prod.fst h
    exact litP_bigOK _
  · obtain ⟨i, g, -, hi, -, hok, hprof, hflag⟩ := prof_gate_of_flag (d := 1) C hv h
    -- the facts about the inputs
    have hin : ∀ j ∈ g.ins, ((prof 1 C j).1).Leaves (BigOK (maxIn C) 2) ∧
        ((prof 1 C j).1).NodeOK 1 C.n := by
      intro j hj
      have hp := pair_of_flag (all_map_flag hflag hj)
      obtain ⟨-, -, -, -, -, -, hnode⟩ := prof_ok 1 C j _ (List.replicate C.n false) (by simp) hp
      exact ⟨prof_one_big hp, hnode⟩
    have hps : ∀ x ∈ g.ins.map (fun j => (prof 1 C j).1), x.Leaves (BigOK (maxIn C) 2) ∧
        x.cnf.length ≤ 4 ∧ ∀ cl ∈ x.cnf, cl.length ≤ 2 ∧ x.dnf.length ≤ 4 ∧
        ∀ t ∈ x.dnf, t.length ≤ 2 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2, -, -⟩ := (hin j hj).2
      exact ⟨(hin j hj).1, h2.1, fun cl hcl => h2.2.1 (Or.inl hcl), h2.2.1,
        fun t ht => h2.2.1 (Or.inr ht)⟩
    have hlen : (g.ins.map (fun j => (prof 1 C j).1)).length ≤ maxIn C := by
      rw [List.length_map]
      exact ins_length_le_maxIn C hi
    rw [profGate_kind g.kind g.ins] at hprof
    obtain ⟨hprof1, hprof2'⟩ := Prod.mk.inj hprof
    cases hk : g.kind
    · exact absurd hprof2' (by rw [profGate_nil] at hk; simp)
    · rename_i k
      cases k
      · rcases profGate_inv_and _ hprof2' with ⟨p, hp, h1⟩ | ⟨p, r, hp, h1⟩ |
          ⟨p, r, s, rest, hp, hpure, h1⟩
        · rw [h1]; have := (hps _ (hp ▸ List.mem_singleton.2 rfl)).1; rw [← hprof1]
          exact this.mono (by omega) le_rfl
        · rw [h1]; rw [← hprof1]
          exact andP_bigOK ((hps _ (by rw [hp]; simp)).1.mono (by omega) le_rfl)
            ((hps _ (by rw [hp]; simp)).1.mono (by omega) le_rfl)
        · rw [h1]; rw [← hprof1]
          exact bigP_bigOK (bigAnd_width fun q hq => (hps q hq).2.1)
            ((flatMap_cnf_length fun q hq => (hps q hq).1).trans (by rw [hlen]; omega))
      · rcases profGate_inv_or _ hprof2' with ⟨p, hp, h1⟩ | ⟨p, r, hp, h1⟩ |
          ⟨p, r, s, rest, hp, hpure, h1⟩
        · rw [h1]; have := (hps _ (hp ▸ List.mem_singleton.2 rfl)).1; rw [← hprof1]
          exact this.mono (by omega) le_rfl
        · rw [h1]; rw [← hprof1]
          exact orP_bigOK ((hps _ (by rw [hp]; simp)).1.mono (by omega) le_rfl)
            ((hps _ (by rw [hp]; simp)).1.mono (by omega) le_rfl)
        · rw [h1]; rw [← hprof1]
          exact bigP_bigOK (bigOr_width fun q hq => (hps q hq).2.2.2.2)
            ((flatMap_dnf_length fun q hq => (hps q hq).2.2.1).trans (by rw [hlen]; omega))
      · obtain ⟨p, hp, h1⟩ := profGate_inv_not _ hprof2'
        rw [h1]; rw [← hprof1]
        exact negP_bigOK ((hps _ (by rw [hp]; simp)).1.mono (by omega) le_rfl)

end Param

end HasseTreedepth
