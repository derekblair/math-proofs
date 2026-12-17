import MathProofs.HasseTreedepth.WeftOne

/-!
# Profiles of circuits of depth at most two are narrow

The graph construction of `WeftClique.lean` handles a **narrow** normal form: every large-gate
leaf has rows of at most two literals. This file shows that the profile of a well-formed circuit of
weft at most one and depth at most two is narrow, with a bound on the number of rows.

* `maxIn C`: the largest number of inputs of a gate of `C`.
* `BigOK B w`: a leaf whose large gate has width at most `w` and at most `B` rows.
* `prof_one_big`: a profile with flag true at budget one has large-gate leaves of width at most
  two and at most `maxIn C` rows. The gate reads circuit inputs only, whose profiles are single
  literals; a large gate of three or more of them is a product or a sum of single literals.
* `prof_two_big`: a profile with flag true at budget two has large-gate leaves of width at most
  two and at most `4 * maxIn C` rows. The width is the clause bound at budget one, and the number
  of rows four times the number of inputs.
* `prof_le_two_output`: the profile of the output of a well-formed weft-one circuit of depth at
  most two, taken at its budget, with all the bounds that `wcGraph_iff` asks for.
-/

namespace HasseTreedepth

namespace Param

open Finset

/-! ### Leaves of bounded size -/

/-- The largest number of inputs of a gate of `C`. -/
def maxIn (C : Circuit) : ℕ := (C.gates.map fun g => g.ins.length).foldr max 0

theorem ins_length_le_maxIn (C : Circuit) {i : ℕ} (h : i < C.gates.length) :
    (C.gates.getD i Gate.dflt).ins.length ≤ maxIn C :=
  List.foldr_max_ge (f := fun g : Gate => g.ins.length) (List.mem_of_getD C.gates Gate.dflt h)

/-- A leaf whose large gate has width at most `w` and at most `B` rows. A literal leaf has the
empty gate, so it satisfies every bound. -/
def BigOK (B w : ℕ) : Leaf → Prop := fun z => z.g.width ≤ w ∧ z.g.lits.length ≤ B

theorem BigOK.mono {B B' w w' : ℕ} (hB : B ≤ B') (hw : w ≤ w') {z : Leaf} (h : BigOK B w z) :
    BigOK B' w' z := ⟨h.1.trans hw, h.2.trans hB⟩

/-- The leaves of the profile of a literal. -/
theorem leaves_litP {P : Leaf → Prop} (l : Lit) (h : P (Leaf.lit l)) : (Prof.litP l).Leaves P :=
  ⟨fun t ht z hz => by
    have h1 : t = [Leaf.lit l] := List.mem_singleton.1 ht
    subst h1
    have h2 : z = Leaf.lit l := List.mem_singleton.1 hz
    subst h2
    exact h,
   fun t ht z hz => by
    have h1 : t = [Leaf.lit l] := List.mem_singleton.1 ht
    subst h1
    have h2 : z = Leaf.lit l := List.mem_singleton.1 hz
    subst h2
    exact h⟩

/-- The leaves of the profile of a large gate. -/
theorem leaves_bigP {P : Leaf → Prop} (b : Big) (h : P (Leaf.gate b)) : (Prof.bigP b).Leaves P :=
  ⟨fun t ht z hz => by
    have h1 : t = [Leaf.gate b] := List.mem_singleton.1 ht
    subst h1
    have h2 : z = Leaf.gate b := List.mem_singleton.1 hz
    subst h2
    exact h,
   fun t ht z hz => by
    have h1 : t = [Leaf.gate b] := List.mem_singleton.1 ht
    subst h1
    have h2 : z = Leaf.gate b := List.mem_singleton.1 hz
    subst h2
    exact h⟩

theorem litP_bigOK {B w : ℕ} (l : Lit) : (Prof.litP l).Leaves (BigOK B w) :=
  leaves_litP l ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem BigOK_neg {B w : ℕ} {z : Leaf} (h : BigOK B w z) : BigOK B w z.neg := by
  refine ⟨?_, ?_⟩
  · rw [Leaf.g_neg, Big.width_dual]
    exact h.1
  · rw [Leaf.g_neg]
    show (z.g.lits.map _).length ≤ B
    rw [List.length_map]
    exact h.2

theorem andP_bigOK {B w : ℕ} {p q : Prof} (hp : p.Leaves (BigOK B w)) (hq : q.Leaves (BigOK B w)) :
    (Prof.andP p q).Leaves (BigOK B w) := Prof.leaves_andP hp hq

theorem orP_bigOK {B w : ℕ} {p q : Prof} (hp : p.Leaves (BigOK B w)) (hq : q.Leaves (BigOK B w)) :
    (Prof.orP p q).Leaves (BigOK B w) := Prof.leaves_orP hp hq

theorem negP_bigOK {B w : ℕ} {p : Prof} (hp : p.Leaves (BigOK B w)) :
    (Prof.negP p).Leaves (BigOK B w) := Prof.leaves_negP (fun _ hz => BigOK_neg hz) hp

theorem bigP_bigOK {B w : ℕ} {b : Big} (hw : b.width ≤ w) (hb : b.lits.length ≤ B) :
    (Prof.bigP b).Leaves (BigOK B w) :=
  leaves_bigP b ⟨hw, hb⟩

theorem Prof.Leaves.mono {B B' w w' : ℕ} (hB : B ≤ B') (hw : w ≤ w') {p : Prof}
    (h : p.Leaves (BigOK B w)) : p.Leaves (BigOK B' w') :=
  ⟨fun t ht z hz => (h.1 t ht z hz).mono hB hw, fun t ht z hz => (h.2 t ht z hz).mono hB hw⟩


/-- The largest of a list is at most `w` iff all its elements are. -/
theorem List.foldr_max_le_iff {α : Type} (f : α → ℕ) (l : List α) (w : ℕ) :
    l.foldr (fun a b => max (f a) b) 0 ≤ w ↔ ∀ a ∈ l, f a ≤ w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, max_le_iff]
    constructor
    · rintro ⟨h1, h2⟩ b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1
      · exact ih.1 h2 b hb
    · intro h
      exact ⟨h a List.mem_cons_self, ih.2 fun b hb => h b (List.mem_cons_of_mem _ hb)⟩

/-- The rows of a large gate of width at most `w` have at most `w` literals. -/
theorem Big.length_le_of_width_le {b : Big} {w : ℕ} (h : b.width ≤ w) {ρ : List Lit}
    (hρ : ρ ∈ b.lits) : ρ.length ≤ w := by
  rw [Big.width, List.foldr_map] at h
  exact (List.foldr_max_le_iff _ _ _).1 h ρ hρ

theorem flatMap_cnf_length {ps : List Prof} {B : ℕ} (h : ∀ q ∈ ps, q.cnf.length ≤ B) :
    (ps.flatMap fun q => q.cnf.map fun cl => cl.map Leaf.l).length ≤ ps.length * B := by
  rw [List.length_flatMap]
  calc (ps.map fun q => (q.cnf.map fun cl => cl.map Leaf.l).length).sum
      ≤ (ps.map fun q => B).sum := List.sum_le_sum fun q hq => by
        rw [List.length_map]
        exact h q hq
    _ = ps.length * B := by simp

theorem flatMap_dnf_length {ps : List Prof} {B : ℕ} (h : ∀ q ∈ ps, q.dnf.length ≤ B) :
    (ps.flatMap fun q => q.dnf.map fun t => t.map Leaf.l).length ≤ ps.length * B := by
  rw [List.length_flatMap]
  calc (ps.map fun q => (q.dnf.map fun t => t.map Leaf.l).length).sum
      ≤ (ps.map fun q => B).sum := List.sum_le_sum fun q hq => by
        rw [List.length_map]
        exact h q hq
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

/-! ### Flags -/

/-- A flag-true profile of a pair-valued function, paired with its flag. -/
theorem pair_of_flag {α : Type} {f : α → Prof × Bool} {a : α} (h : (f a).2 = true) :
    f a = ((f a).1, true) := by rw [Prod.mk.injEq]; exact ⟨rfl, h⟩

theorem all_map_flag {α : Type} {l : List α} {f : α → Bool} (h : (l.map f).all id = true) {a : α}
    (ha : a ∈ l) : f a = true := (List.all_eq_true.1 h) _ (List.mem_map_of_mem ha)

/-- The budget-zero profile of a gate is false. -/
theorem prof_zero_of_gate (C : Circuit) {v : ℕ} (h : ¬ v < C.n) :
    prof 0 C v = (Prof.dflt, false) := by
  simp [prof, h]

/-- From a budget-zero profile with flag true. -/
theorem prof_zero_of_flag {C : Circuit} {v : ℕ} {q : Prof} (h : prof 0 C v = (q, true)) :
    v < C.n ∧ q = Prof.litP ⟨v, true⟩ := by
  by_cases hv : v < C.n
  · have h' := h.symm.trans (prof_zero_input C hv)
    simp only [Prod.mk.injEq, and_true] at h'
    exact ⟨hv, h'⟩
  · rw [prof_zero_of_gate C hv] at h
    exact absurd h (by simp)

/-- Destructure a flag-true profile of a gate at budget `d + 1`. -/
theorem prof_gate_of_flag (d : ℕ) (C : Circuit) {v : ℕ} {q : Prof} (hv : ¬ v < C.n)
    (h : prof (d + 1) C v = (q, true)) :
    ∃ i g, i < C.gates.length ∧ C.gates.getD i Gate.dflt = g ∧ gateOK C.n i g = true ∧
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
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    simp only [Bool.and_eq_true] at h2
    exact ⟨i, g, hilen, hg, hok, Prod.ext h1 h2.2, h2.1⟩
  · exact absurd h (by simp)

/-! ### Budget one -/

/-- A gate of literal profiles with flag true has a profile whose large-gate leaves have width at
most two and at most `B` rows, when it reads at most `B` nodes: a large gate is a product or a sum
of single literals, one per input. -/
theorem profGate_litP {B : ℕ} (k : GateKind) (js : List ℕ) (hB : js.length ≤ B)
    (h : (profGate ⟨k, []⟩ (js.map fun j => Prof.litP ⟨j, true⟩)).2 = true) :
    ((profGate ⟨k, []⟩ (js.map fun j => Prof.litP ⟨j, true⟩)).1).Leaves (BigOK B 2) := by
  have hl : ∀ q ∈ js.map (fun j => Prof.litP ⟨j, true⟩),
      q.Leaves (BigOK B 2) ∧ q.cnf.length ≤ 1 ∧ (∀ cl ∈ q.cnf, cl.length ≤ 1) ∧
        q.dnf.length ≤ 1 ∧ (∀ t ∈ q.dnf, t.length ≤ 1) := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hq
    refine ⟨litP_bigOK _, by simp [Prof.litP], fun cl hcl => ?_, by simp [Prof.litP],
      fun t ht => ?_⟩
    · simp only [Prof.litP, List.mem_singleton] at hcl
      rw [hcl]
      simp
    · simp only [Prof.litP, List.mem_singleton] at ht
      rw [ht]
      simp
  cases k
  · rcases profGate_inv_and _ h with ⟨q, hq1, hq2⟩ | ⟨q, r, hq1, hq2⟩ |
      ⟨q, r, s, rest, hq1, hpure, hq2⟩
    · rw [hq2]
      exact (hl q (hq1 ▸ List.mem_singleton.2 rfl)).1
    · rw [hq2]
      exact andP_bigOK (hl q (by rw [hq1]; simp)).1 (hl r (by rw [hq1]; simp)).1
    · rw [hq2]
      exact bigP_bigOK (bigAnd_width fun q hq cl hcl => ((hl q hq).2.2.1 cl hcl).trans (by omega))
        ((flatMap_cnf_length fun q hq => (hl q hq).2.1).trans (by rw [List.length_map]; omega))
  · rcases profGate_inv_or _ h with ⟨q, hq1, hq2⟩ | ⟨q, r, hq1, hq2⟩ |
      ⟨q, r, s, rest, hq1, hpure, hq2⟩
    · rw [hq2]
      exact (hl q (hq1 ▸ List.mem_singleton.2 rfl)).1
    · rw [hq2]
      exact orP_bigOK (hl q (by rw [hq1]; simp)).1 (hl r (by rw [hq1]; simp)).1
    · rw [hq2]
      exact bigP_bigOK (bigOr_width fun q hq t ht => ((hl q hq).2.2.2.2 t ht).trans (by omega))
        ((flatMap_dnf_length fun q hq => (hl q hq).2.2.2.1).trans (by rw [List.length_map]; omega))
  · obtain ⟨q, hq1, hq2⟩ := profGate_inv_not _ h
    rw [hq2]
    exact negP_bigOK (hl q (by rw [hq1]; simp)).1

/-- **A profile with flag true at budget one is narrow**, with at most `maxIn C` rows: the gate
reads circuit inputs only. -/
theorem prof_one_big {C : Circuit} {j : ℕ} {q : Prof} (h : prof 1 C j = (q, true)) :
    q.Leaves (BigOK (maxIn C) 2) := by
  by_cases hj : j < C.n
  · rw [prof_succ_input 0 C hj] at h
    cases congrArg Prod.fst h
    exact litP_bigOK _
  · obtain ⟨i, g, hi, hg, -, hprof, hflag⟩ := prof_gate_of_flag 0 C hj h
    have hps : g.ins.map (fun j' => (prof 0 C j').1) = g.ins.map fun j' => Prof.litP ⟨j', true⟩ :=
      List.map_congr_left fun j' hj' =>
        (prof_zero_of_flag (pair_of_flag (all_map_flag hflag hj'))).2
    rw [profGate_kind g.kind g.ins, hps] at hprof
    have h2 : (profGate ⟨g.kind, []⟩ (g.ins.map fun j' => Prof.litP ⟨j', true⟩)).2 = true :=
      by simpa using congrArg Prod.snd hprof
    have h1 : (profGate ⟨g.kind, []⟩ (g.ins.map fun j' => Prof.litP ⟨j', true⟩)).1 = q :=
      by simpa using congrArg Prod.fst hprof
    rw [← h1]
    have hlen : g.ins.length ≤ maxIn C := by
      rw [← hg]
      exact ins_length_le_maxIn C hi
    exact profGate_litP g.kind g.ins hlen h2

/-! ### Budget two -/

/-- A gate whose inputs have narrow profiles with the clause bound two and at most four clauses and
terms has a narrow profile with four times as many rows. -/
theorem profGate_two {B : ℕ} (k : GateKind) (ps : List Prof) (hB : ps.length ≤ B)
    (h : (profGate ⟨k, []⟩ ps).2 = true)
    (hl : ∀ q ∈ ps, q.Leaves (BigOK B 2) ∧ q.cnf.length ≤ 4 ∧ (∀ cl ∈ q.cnf, cl.length ≤ 2) ∧
      q.dnf.length ≤ 4 ∧ (∀ t ∈ q.dnf, t.length ≤ 2)) :
    ((profGate ⟨k, []⟩ ps).1).Leaves (BigOK (4 * B) 2) := by
  cases k
  · rcases profGate_inv_and ps h with ⟨q, hq1, hq2⟩ | ⟨q, r, hq1, hq2⟩ |
      ⟨q, r, s, rest, hq1, hpure, hq2⟩
    · rw [hq2]
      exact ((hl q (hq1 ▸ List.mem_singleton.2 rfl)).1).mono (by omega) le_rfl
    · rw [hq2]
      exact andP_bigOK ((hl q (by rw [hq1]; simp)).1.mono (by omega) le_rfl)
        ((hl r (by rw [hq1]; simp)).1.mono (by omega) le_rfl)
    · rw [hq2]
      exact bigP_bigOK (bigAnd_width fun q hq => (hl q hq).2.2.1)
        ((flatMap_cnf_length fun q hq => (hl q hq).2.1).trans (by omega))
  · rcases profGate_inv_or ps h with ⟨q, hq1, hq2⟩ | ⟨q, r, hq1, hq2⟩ |
      ⟨q, r, s, rest, hq1, hpure, hq2⟩
    · rw [hq2]
      exact ((hl q (hq1 ▸ List.mem_singleton.2 rfl)).1).mono (by omega) le_rfl
    · rw [hq2]
      exact orP_bigOK ((hl q (by rw [hq1]; simp)).1.mono (by omega) le_rfl)
        ((hl r (by rw [hq1]; simp)).1.mono (by omega) le_rfl)
    · rw [hq2]
      exact bigP_bigOK (bigOr_width fun q hq => (hl q hq).2.2.2.2)
        ((flatMap_dnf_length fun q hq => (hl q hq).2.2.2.1).trans (by omega))
  · obtain ⟨q, hq1, hq2⟩ := profGate_inv_not ps h
    rw [hq2]
    exact negP_bigOK ((hl q (by rw [hq1]; simp)).1.mono (by omega) le_rfl)

/-- **A profile with flag true at budget two is narrow**, with at most `4 * maxIn C` rows. -/
theorem prof_two_big {C : Circuit} {v : ℕ} {p : Prof} (h : prof 2 C v = (p, true)) :
    p.Leaves (BigOK (4 * maxIn C) 2) := by
  by_cases hv : v < C.n
  · rw [prof_succ_input 1 C hv] at h
    cases congrArg Prod.fst h
    exact litP_bigOK _
  · obtain ⟨i, g, hi, hg, -, hprof, hflag⟩ := prof_gate_of_flag 1 C hv h
    have hin : ∀ j ∈ g.ins, ((prof 1 C j).1).Leaves (BigOK (maxIn C) 2) ∧
        ((prof 1 C j).1).cnf.length ≤ 4 ∧ (∀ cl ∈ ((prof 1 C j).1).cnf, cl.length ≤ 2) ∧
        ((prof 1 C j).1).dnf.length ≤ 4 ∧ ∀ t ∈ ((prof 1 C j).1).dnf, t.length ≤ 2 := by
      intro j hj
      have hp := pair_of_flag (all_map_flag hflag hj)
      obtain ⟨-, -, -, -, -, -, hnode⟩ :=
        prof_ok 1 C j _ (List.replicate C.n false) List.length_replicate hp
      obtain ⟨-, hgood, -, -⟩ := hnode
      have hc4 : ((prof 1 C j).1).cnf.length ≤ 4 := by
        have h4 := hgood.1
        norm_num at h4
        exact h4
      have hd4 : ((prof 1 C j).1).dnf.length ≤ 4 := by
        have h4 := hgood.2.1
        norm_num at h4
        exact h4
      exact ⟨prof_one_big hp, hc4, fun cl hcl => hgood.2.2.1 cl (List.mem_append.2 (Or.inl hcl)),
        hd4, fun t ht => hgood.2.2.1 t (List.mem_append.2 (Or.inr ht))⟩
    have hl : ∀ q ∈ g.ins.map (fun j => (prof 1 C j).1),
        q.Leaves (BigOK (maxIn C) 2) ∧ q.cnf.length ≤ 4 ∧ (∀ cl ∈ q.cnf, cl.length ≤ 2) ∧
          q.dnf.length ≤ 4 ∧ (∀ t ∈ q.dnf, t.length ≤ 2) := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hq
      exact hin j hj
    rw [profGate_kind g.kind g.ins] at hprof
    have h2 : (profGate ⟨g.kind, []⟩ (g.ins.map fun j => (prof 1 C j).1)).2 = true :=
      by simpa using congrArg Prod.snd hprof
    have h1 : (profGate ⟨g.kind, []⟩ (g.ins.map fun j => (prof 1 C j).1)).1 = p :=
      by simpa using congrArg Prod.fst hprof
    rw [← h1]
    have hlen : (g.ins.map fun j => (prof 1 C j).1).length ≤ maxIn C := by
      rw [List.length_map, ← hg]
      exact ins_length_le_maxIn C hi
    exact profGate_two g.kind _ hlen h2 hl

/-! ### The output -/

theorem cnfEval_ofFn_eq {C : Circuit} {p : Prof} {d : ℕ}
    (hp : prof d C (C.n + C.gates.length - 1) = (p, true)) (hne : 0 < C.gates.length) (x : Fin C.n → Bool) :
    cnfEval (fun a => (List.ofFn x).getD a false) p.cnf = C.output x := by
  obtain ⟨-, -, -, -, -, hval, hnode⟩ :=
    prof_ok d C (C.n + C.gates.length - 1) p (List.ofFn x) List.length_ofFn hp
  have hag : p.Agrees C.n := Prof.agrees_of_below hnode.2.2.2
  have hagree : p.eval (fun a => (List.ofFn x).getD a false) =
      p.eval (fun j => (C.values (List.ofFn x)).getD j false) :=
    hag _ _ fun v hv => (Circuit.values_prefix C _ (by simpa using hv)).symm
  rw [Circuit.output_eq_getD C x hne]
  exact hagree.trans hval.symm

/-- The variables of the leaves of a profile that is below `n`. -/
theorem below_leaves {n : ℕ} {p : Prof} (hbelow : p.Below n) :
    ∀ cl ∈ p.cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < n) ∧
      ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < n := by
  intro cl hcl z hz
  refine ⟨fun hb => ?_, fun ρ hρ l hl => ((hbelow.1 cl hcl z hz).2 ρ hρ) l hl⟩
  by_cases hb' : z.isBig = true
  · exact absurd hb' (by rw [hb] at hb'; exact Bool.noConfusion hb')
  · exact ((hbelow.1 cl hcl z hz).1).resolve_left hb'

/-- **The profile of the output at a budget below three.** For a well-formed weft-one circuit of
depth at most `d ≤ 2`, the output has a flag-true profile at budget `d` with at most `2 ^ 4`
clauses of at most four leaves, whose large gates have rows of at most two literals and at most
`4 * maxIn C` rows, with all variables below `n`; it has the value of the output under every
assignment. A budget-zero profile of a well-formed circuit is never true. -/
theorem prof_le_two_output {d : ℕ} (hd : d ≤ 2) (C : Circuit) (hne : 0 < C.gates.length)
    (hall : ∀ i (_hi : i < C.gates.length), gateOK C.n i (C.gates.getD i Gate.dflt) = true)
    (hw : C.weft ≤ 1) (hdep : C.depth ≤ d) :
    ∃ p : Prof, prof d C (C.n + C.gates.length - 1) = (p, true) ∧ p.cnf.length ≤ 2 ^ 4 ∧
      (∀ cl ∈ p.cnf, cl.length ≤ 4) ∧ (∀ cl ∈ p.cnf, ∀ z ∈ cl, z.g.width ≤ 2) ∧
      (∀ cl ∈ p.cnf, ∀ z ∈ cl, z.g.lits.length ≤ 4 * maxIn C) ∧
      (∀ cl ∈ p.cnf, ∀ z ∈ cl, (z.isBig = false → z.l.v < C.n) ∧
        ∀ ρ ∈ z.g.lits, ∀ l ∈ ρ, l.v < C.n) ∧
      ∀ x : Fin C.n → Bool, cnfEval (fun a => (List.ofFn x).getD a false) p.cnf = C.output x := by
  have h123 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases h123 with rfl | rfl | rfl
  · exfalso
    obtain ⟨p, hp, -⟩ := prof_output 0 C hne hall hw hdep
    rw [prof_zero_of_gate C (by omega)] at hp
    exact Bool.noConfusion (Prod.mk.inj hp).2.symm
  · obtain ⟨p, hp, hnode, -⟩ := prof_output 1 C hne hall hw hdep
    obtain ⟨-, hgood, -, hbelow⟩ := hnode
    have hbig : ∀ cl ∈ p.cnf, ∀ z ∈ cl, z.g.width ≤ 2 ∧ z.g.lits.length ≤ 4 * maxIn C :=
      fun cl hcl z hz => ((prof_one_big hp).1 cl hcl z hz).mono (by omega) le_rfl
    have hexp1 : (2 : ℕ) ^ 2 ^ 1 = 4 := by decide
    have hexp2 : (2 : ℕ) ^ 1 = 2 := by decide
    have hlen : p.cnf.length ≤ 2 ^ 4 := by
      have h4 := hgood.1
      rw [hexp1] at h4
      omega
    have hcl4 : ∀ cl ∈ p.cnf, cl.length ≤ 4 := by
      intro cl hcl
      have h4 := hgood.2.2.1 cl (List.mem_append.2 (Or.inl hcl))
      rw [hexp2] at h4
      omega
    refine ⟨p, hp, hlen, hcl4, fun cl hcl z hz => (hbig cl hcl z hz).1,
      fun cl hcl z hz => (hbig cl hcl z hz).2, below_leaves hbelow,
      fun x => cnfEval_ofFn_eq hp hne x⟩
  · obtain ⟨p, hp, hnode, -⟩ := prof_output 2 C hne hall hw hdep
    obtain ⟨-, hgood, -, hbelow⟩ := hnode
    have hexp : (2 : ℕ) ^ 2 ^ 2 = 16 := by decide
    have hlen : p.cnf.length ≤ 2 ^ 4 := by
      have h4 := hgood.1
      rw [hexp] at h4
      omega
    refine ⟨p, hp, hlen, fun cl hcl => hgood.2.2.1 cl (List.mem_append.2 (Or.inl hcl)),
      fun cl hcl z hz => ((prof_two_big hp).1 cl hcl z hz).1,
      fun cl hcl z hz => ((prof_two_big hp).1 cl hcl z hz).2, below_leaves hbelow,
      fun x => cnfEval_ofFn_eq hp hne x⟩

end Param

end HasseTreedepth
