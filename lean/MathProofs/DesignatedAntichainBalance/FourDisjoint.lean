import MathProofs.DesignatedAntichainBalance.FourDisjointCert
import MathProofs.DesignatedAntichainBalance.MarkedGap
import MathProofs.DesignatedAntichainBalance.Perimeter
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Unconditional Four-Label Designated Balance for Disjoint Omission Types and Overlap Budgets

Formalizes `balance-four-disjoint-full.md` and `balance-overlap-thresholds.md` unconditionally on
arbitrary finite posets (no restriction on neutral relations, outsider multiplicities, or
incomparabilities between `lowerDist` and `upperDist`):
- `four_disjoint_omissions_balance`: every designated antichain `T` with `4 ≤ T.card` and
  `HasDisjointOmissions T` satisfies
  `HasBalanceMargin T (1 / 3 + 1 / (18 * C(n, 4) * C(n - 4, ⌊(n - 4)/2⌋)))`,
- `four_disjoint_omissions_strict_balance`: strict `1 / 3` balance corollary,
- `flaggedGraph`, `hasDisjointOmissions_of_indep_flagged`: exact overlap-graph transfer for
  `HasSideCaps T 2 2`,
- `overlap_budget_balance` and `conflict_count_balance`: vertex-cover budget `k` with
  `k + 4 ≤ T.card` yields the same universal margin.
-/

namespace DesignatedAntichainBalance

open Finset PosetSharedMiddle FourDisjointCert

/-! ### Section 1: Finite Permutations of `Fin 4` and Matching Cohort Extraction -/

section Perm4Matchings

private def permToList (π : Equiv.Perm (Fin 4)) : List Nat :=
  [(π 0).val, (π 1).val, (π 2).val, (π 3).val]

private lemma permToList_injective : Function.Injective permToList := by
  intro π₁ π₂ h
  simp only [permToList, List.cons.injEq, and_true] at h
  apply Equiv.ext; intro k
  fin_cases k <;> exact Fin.ext (by tauto)

private def fin4OfNat (k : Nat) : Fin 4 := ⟨k % 4, Nat.mod_lt _ (by decide)⟩

private noncomputable def listToPerm (o : List Nat) (ho : o ∈ extOrders) : Equiv.Perm (Fin 4) := by
  have hlen : o.length = 4 := by
    have hall : extOrders.all (fun l => l.length == 4) = true := by decide
    have := (List.all_eq_true.1 hall) o ho
    simpa using this
  have hlt4 : ∀ x ∈ o, x < 4 := by
    have hall : extOrders.all (fun l => l.all (· < 4)) = true := by decide
    have := (List.all_eq_true.1 hall) o ho
    intro x hx; simpa using (List.all_eq_true.1 this) x hx
  have hnodup : o.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    have hchk : ∀ l ∈ extOrders,
        ((List.range 4).all fun i => (List.range 4).all fun j =>
          i == j || l[i]?.getD 99 != l[j]?.getD 99) = true := by
      have hall2 : extOrders.all (fun l =>
          (List.range 4).all fun i => (List.range 4).all fun j =>
            i == j || l[i]?.getD 99 != l[j]?.getD 99) = true := by decide
      exact fun l hl => (List.all_eq_true.1 hall2) l hl
    intro i j hij
    have hi4 : i.val < 4 := by omega
    have hj4 : j.val < 4 := by omega
    have h2 := List.all_eq_true.1 (hchk o ho) i.val (List.mem_range.2 hi4)
    have h3 := List.all_eq_true.1 h2 j.val (List.mem_range.2 hj4)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h3
    rcases h3 with hEq | hNe
    · exact Fin.ext hEq
    · exfalso; apply hNe
      rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
      simp [hij]
  have hk_lt : ∀ k : Fin 4, k.val < o.length := fun k => by have := k.isLt; omega
  let f : Fin 4 → Fin 4 := fun k => ⟨o[k.val]'(hk_lt k), hlt4 _ (List.getElem_mem _)⟩
  have hfinj : Function.Injective f := by
    intro k₁ k₂ hEq
    have hval : o[k₁.val]'(hk_lt k₁) = o[k₂.val]'(hk_lt k₂) := congrArg Fin.val hEq
    have := (List.nodup_iff_injective_getElem.1 hnodup)
      (a₁ := ⟨k₁.val, hk_lt k₁⟩) (a₂ := ⟨k₂.val, hk_lt k₂⟩) hval
    exact Fin.ext (congrArg (Fin.val : Fin o.length → Nat) this)
  exact Equiv.ofBijective f ((Finite.injective_iff_bijective).1 hfinj)

private lemma permToList_listToPerm (o : List Nat) (ho : o ∈ extOrders) :
    permToList (listToPerm o ho) = o := by
  have hlen : o.length = 4 := by
    have hall : extOrders.all (fun l => l.length == 4) = true := by decide
    simpa using (List.all_eq_true.1 hall) o ho
  rcases o with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at hlen
  simp [permToList, listToPerm]

private lemma permToList_mem_extOrders (π : Equiv.Perm (Fin 4)) : permToList π ∈ extOrders := by
  classical
  let s : Finset (Equiv.Perm (Fin 4)) := extOrders.attach.toFinset.image fun o => listToPerm o.1 o.2
  have hcard_s : s.card = 24 := by
    rw [Finset.card_image_of_injective]
    · have hnd : extOrders.Nodup := by decide
      have hlen : extOrders.length = 24 := by decide
      rw [List.toFinset_card_of_nodup (hnd.attach), List.length_attach, hlen]
    · intro ⟨o₁, h1⟩ ⟨o₂, h2⟩ hEq
      have := congrArg permToList hEq
      rw [permToList_listToPerm o₁ h1, permToList_listToPerm o₂ h2] at this
      exact Subtype.ext this
  have hsu : s = Finset.univ :=
    Finset.eq_univ_of_card s (by rw [hcard_s, Fintype.card_perm, Fintype.card_fin]; decide)
  have hmem : π ∈ s := by rw [hsu]; exact Finset.mem_univ _
  obtain ⟨⟨o, ho⟩, _, hEq⟩ := Finset.mem_image.1 hmem
  rw [← hEq, permToList_listToPerm o ho]; exact ho

private lemma before_permToList (π : Equiv.Perm (Fin 4)) (a b : Fin 4) (hab : a ≠ b) :
    before a.val b.val (permToList π) = decide (π.symm a < π.symm b) := by
  have hiff : ∀ k x : Fin 4, (π k).val = x.val ↔ π.symm x = k := fun k x =>
    ⟨fun h => by rw [← Fin.ext h, Equiv.symm_apply_apply],
     fun h => by rw [← h, Equiv.apply_symm_apply]⟩
  have hne : π.symm a ≠ π.symm b := fun h => hab (π.symm.injective h)
  have h0a := hiff 0 a; have h1a := hiff 1 a; have h2a := hiff 2 a
  have h0b := hiff 0 b; have h1b := hiff 1 b; have h2b := hiff 2 b
  unfold permToList
  generalize hka : π.symm a = ka at *
  generalize hkb : π.symm b = kb at *
  fin_cases ka <;> fin_cases kb <;>
    simp [before, h0a, h1a, h2a, h0b, h1b, h2b] at hne ⊢

private lemma extractMatchingIdx (E : Fin 4 → Fin 4 → Prop) [DecidableRel E]
    (hdisj : ∀ a b c d : Fin 4, a < b → c < d → E a b → E c d → (a, b) ≠ (c, d) →
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    ∃ idx : Fin 10, ∀ a b : Fin 4, a < b → ((a.val, b.val) ∈ getMatch idx.val ↔ E a b) := by
  have hstep : ∀ (idx : Fin 10),
      (((0, 1) ∈ getMatch idx.val ↔ E 0 1) ∧ ((0, 2) ∈ getMatch idx.val ↔ E 0 2) ∧
       ((0, 3) ∈ getMatch idx.val ↔ E 0 3) ∧ ((1, 2) ∈ getMatch idx.val ↔ E 1 2) ∧
       ((1, 3) ∈ getMatch idx.val ↔ E 1 3) ∧ ((2, 3) ∈ getMatch idx.val ↔ E 2 3)) →
      ∀ a b : Fin 4, a < b → ((a.val, b.val) ∈ getMatch idx.val ↔ E a b) := by
    intro idx ⟨h01, h02, h03, h12, h13, h23⟩ a b hab
    fin_cases a <;> fin_cases b
    · exact False.elim (lt_irrefl _ hab)
    · exact h01
    · exact h02
    · exact h03
    · exact False.elim ((by decide : ¬ (1 : Fin 4) < 0) hab)
    · exact False.elim (lt_irrefl _ hab)
    · exact h12
    · exact h13
    · exact False.elim ((by decide : ¬ (2 : Fin 4) < 0) hab)
    · exact False.elim ((by decide : ¬ (2 : Fin 4) < 1) hab)
    · exact False.elim (lt_irrefl _ hab)
    · exact h23
    · exact False.elim ((by decide : ¬ (3 : Fin 4) < 0) hab)
    · exact False.elim ((by decide : ¬ (3 : Fin 4) < 1) hab)
    · exact False.elim ((by decide : ¬ (3 : Fin 4) < 2) hab)
    · exact False.elim (lt_irrefl _ hab)
  by_cases h01 : E 0 1
  · have h02 : ¬ E 0 2 := fun h => (hdisj 0 1 0 2 (by decide) (by decide) h01 h (by decide)).1 rfl
    have h03 : ¬ E 0 3 := fun h => (hdisj 0 1 0 3 (by decide) (by decide) h01 h (by decide)).1 rfl
    have h12 : ¬ E 1 2 :=
      fun h => (hdisj 0 1 1 2 (by decide) (by decide) h01 h (by decide)).2.2.1 rfl
    have h13 : ¬ E 1 3 :=
      fun h => (hdisj 0 1 1 3 (by decide) (by decide) h01 h (by decide)).2.2.1 rfl
    by_cases h23 : E 2 3
    · exact ⟨5, hstep 5 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
    · exact ⟨4, hstep 4 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
  · by_cases h02 : E 0 2
    · have h03 : ¬ E 0 3 := fun h => (hdisj 0 2 0 3 (by decide) (by decide) h02 h (by decide)).1 rfl
      have h12 : ¬ E 1 2 :=
        fun h => (hdisj 0 2 1 2 (by decide) (by decide) h02 h (by decide)).2.2.2 rfl
      have h23 : ¬ E 2 3 :=
        fun h => (hdisj 0 2 2 3 (by decide) (by decide) h02 h (by decide)).2.2.1 rfl
      by_cases h13 : E 1 3
      · exact ⟨7, hstep 7 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
      · exact ⟨6, hstep 6 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
    · by_cases h03 : E 0 3
      · have h13 : ¬ E 1 3 :=
          fun h => (hdisj 0 3 1 3 (by decide) (by decide) h03 h (by decide)).2.2.2 rfl
        have h23 : ¬ E 2 3 :=
          fun h => (hdisj 0 3 2 3 (by decide) (by decide) h03 h (by decide)).2.2.2 rfl
        by_cases h12 : E 1 2
        · exact ⟨9, hstep 9 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
        · exact ⟨8, hstep 8 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
      · by_cases h12 : E 1 2
        · have h13 : ¬ E 1 3 :=
            fun h => (hdisj 1 2 1 3 (by decide) (by decide) h12 h (by decide)).1 rfl
          have h23 : ¬ E 2 3 :=
            fun h => (hdisj 1 2 2 3 (by decide) (by decide) h12 h (by decide)).2.2.1 rfl
          exact ⟨2, hstep 2 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
        · by_cases h13 : E 1 3
          · have h23 : ¬ E 2 3 :=
              fun h => (hdisj 1 3 2 3 (by decide) (by decide) h13 h (by decide)).2.2.2 rfl
            exact ⟨3, hstep 3 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
          · by_cases h23 : E 2 3
            · exact ⟨1, hstep 1 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩
            · exact ⟨0, hstep 0 (by simp [getMatch, matchList, h01, h02, h03, h12, h13, h23])⟩

private def grpOf (idx : Fin 10) (k : Fin 4) : Nat :=
  let g := groups (getMatch idx.val)
  (List.range g.length).find? (fun i => (g[i]?.getD []).contains k.val) |>.getD 0

private lemma grpOf_spec (idx : Fin 10) (k : Fin 4) :
    grpOf idx k < (groups (getMatch idx.val)).length ∧
    k.val ∈ (groups (getMatch idx.val))[grpOf idx k]?.getD [] ∧
    ∀ i < (groups (getMatch idx.val)).length,
      k.val ∈ (groups (getMatch idx.val))[i]?.getD [] → i = grpOf idx k := by
  have h1 : ∀ idx : Fin 10, ∀ k : Fin 4,
      (grpOf idx k < (groups (getMatch idx.val)).length ∧
       ((groups (getMatch idx.val))[grpOf idx k]?.getD []).contains k.val = true ∧
       (List.range (groups (getMatch idx.val)).length).all
         (fun i => !((groups (getMatch idx.val))[i]?.getD []).contains k.val || i == grpOf idx k) =
         true) := by
    intro idx' k'; fin_cases idx' <;> fin_cases k' <;> decide
  obtain ⟨hlt, hmem, hall⟩ := h1 idx k
  refine ⟨hlt, List.contains_iff_mem.1 hmem, fun i hi hmi => ?_⟩
  have h := (List.all_eq_true.1 hall) i (List.mem_range.2 hi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with hnot | hEq
  · exact False.elim (by
      have hct : ((groups (getMatch idx.val))[i]?.getD []).contains k.val = true :=
        List.contains_iff_mem.2 hmi
      rw [hct] at hnot; cases hnot)
  · exact hEq

private lemma groups_elem_spec (idx : Fin 10) :
    ∀ c < (groups (getMatch idx.val)).length,
      (∃ a b : Fin 4, a < b ∧ (a.val, b.val) ∈ getMatch idx.val ∧
        (groups (getMatch idx.val))[c]?.getD [] = [a.val, b.val]) ∨
      (∃ a : Fin 4, (∀ b : Fin 4, (a.val, b.val) ∉ getMatch idx.val ∧
        (b.val, a.val) ∉ getMatch idx.val) ∧
        (groups (getMatch idx.val))[c]?.getD [] = [a.val]) := by
  have hall : ∀ idx : Fin 10,
      ((List.range (groups (getMatch idx.val)).length).all fun c =>
        let gr := (groups (getMatch idx.val))[c]?.getD []
        (gr.length == 2 &&
          match gr with
          | [x, y] => x < y && y < 4 && (getMatch idx.val).contains (x, y)
          | _ => false) ||
        (gr.length == 1 &&
          match gr with
          | [x] => x < 4 && !((getMatch idx.val).any fun p => p.1 == x || p.2 == x)
          | _ => false)) = true := by
    intro idx'; fin_cases idx' <;> decide
  intro c hc
  have h := (List.all_eq_true.1 (hall idx)) c (List.mem_range.2 hc)
  set gr := (groups (getMatch idx.val))[c]?.getD []
  rcases Bool.or_eq_true_iff.1 h with h2 | h1
  · left
    rcases gr with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at h2
    obtain ⟨⟨hxy, hy4⟩, hmem⟩ := h2
    exact ⟨⟨x, by omega⟩, ⟨y, hy4⟩, Fin.lt_def.2 hxy, hmem, rfl⟩
  · right
    rcases gr with _ | ⟨x, _ | _⟩ <;> simp at h1
    obtain ⟨hx4, hnot⟩ := h1
    refine ⟨⟨x, hx4⟩, fun b => ⟨fun hm => (hnot x b.val hm).1 rfl,
      fun hm => (hnot b.val x hm).2 rfl⟩, rfl⟩

private lemma groups_len_le_two (idx : Fin 10) (c : Nat) :
    ((groups (getMatch idx.val))[c]?.getD []).length ≤ 2 := by
  by_cases hc : c < (groups (getMatch idx.val)).length
  · rcases groups_elem_spec idx c hc with ⟨_, _, _, _, hEq⟩ | ⟨_, _, hEq⟩ <;> simp [hEq]
  · simp [List.getElem?_eq_none (not_lt.1 hc)]

private lemma mem_localModes_iff (idx : Fin 10) (u : LocalMode) :
    u ∈ localModes (groups (getMatch idx.val)) ↔
      u = (99, 0) ∨ (u.1 < (groups (getMatch idx.val)).length ∧
        1 ≤ u.2 ∧ u.2 ≤ ((groups (getMatch idx.val))[u.1]?.getD []).length) := by
  unfold localModes
  simp only [List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (rfl | ⟨i, hi, r, hr, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hi, by dsimp; omega, by dsimp; omega⟩
  · rintro (rfl | ⟨hi, h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u.1, hi, u.2 - 1, by omega, by cases u; simp; omega⟩

private lemma localModes_nodup (idx : Fin 10) :
    (localModes (groups (getMatch idx.val))).Nodup := by
  fin_cases idx <;> decide

private lemma cellRows_map_fst_nodup (aIdx bIdx : Fin 10) :
    ((cellRows (getMatch aIdx.val) (getMatch bIdx.val)).map (·.1)).Nodup := by
  unfold cellRows
  let la := localModes (groups (getMatch aIdx.val))
  let lb := localModes (groups (getMatch bIdx.val))
  have ha : la.Nodup := localModes_nodup aIdx
  have hb : lb.Nodup := localModes_nodup bIdx
  let mkEntry (u v : LocalMode) : (LocalMode × LocalMode) × Nat × List Int :=
    let fs := extOrders.filter fun o => acceptsLocal (groups (getMatch aIdx.val)) u o &&
      acceptsLocal (groups (getMatch bIdx.val)) v o.reverse
    ((u, v), fs.length, pairs.map fun (i, j) =>
      (fs.map fun o => if before i j o then (1 : Int) else -1).sum)
  have hsub : List.Sublist
      (((la.flatMap fun u => lb.map fun v => mkEntry u v).filter fun x =>
        decide (x.2.1 > 0)).map (·.1))
      (la.flatMap fun u => lb.map fun v => (u, v)) := by
    have h1 := (List.filter_sublist (l := la.flatMap fun u => lb.map fun v => mkEntry u v)
      (p := fun x => decide (x.2.1 > 0))).map (·.1)
    simpa [mkEntry, List.map_flatMap, List.map_map, Function.comp_def] using h1
  have hnd : (la.flatMap fun u => lb.map fun v => (u, v)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => hb.map fun v₁ v₂ h => (Prod.mk.inj h).2, ?_⟩
    exact ha.imp fun {u₁ u₂} hne x hx₁ hx₂ => by
      simp only [List.mem_map] at hx₁ hx₂
      obtain ⟨_, _, rfl⟩ := hx₁; obtain ⟨_, _, hEq⟩ := hx₂
      exact hne (Prod.mk.inj hEq).1.symm
  exact hnd.sublist hsub

private lemma mem_cellRows_modes (a b : Matching)
    {c : (LocalMode × LocalMode) × Nat × List Int} (hc : c ∈ cellRows a b) :
    c.1.1 ∈ localModes (groups a) ∧ c.1.2 ∈ localModes (groups b) ∧
    0 < (extOrders.filter fun o => acceptsLocal (groups a) c.1.1 o &&
      acceptsLocal (groups b) c.1.2 o.reverse).length := by
  unfold cellRows at hc
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at hc
  obtain ⟨⟨u, hu, v, hv, rfl⟩, hpos⟩ := hc
  exact ⟨hu, hv, hpos⟩

private lemma mem_cellRows_spec (a b : Matching)
    {entry : (LocalMode × LocalMode) × Nat × List Int} (h : entry ∈ cellRows a b) :
    let u := entry.1.1; let v := entry.1.2
    let fs := extOrders.filter (fun o =>
      acceptsLocal (groups a) u o && acceptsLocal (groups b) v o.reverse)
    u ∈ localModes (groups a) ∧ v ∈ localModes (groups b) ∧
    entry.2.1 = fs.length ∧
    entry.2.2 = pairs.map (fun (i, j) =>
      (fs.map fun o => if before i j o then (1 : Int) else -1).sum) := by
  unfold cellRows at h
  simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨u, hu, v, hv, rfl⟩, _⟩ := h
  exact ⟨hu, hv, rfl, rfl⟩

private lemma exists_mem_cellRows_of_perm (a b : Matching) {u v : LocalMode}
    (hu : u ∈ localModes (groups a)) (hv : v ∈ localModes (groups b))
    {π : Equiv.Perm (Fin 4)}
    (haccL : acceptsLocal (groups a) u (permToList π) = true)
    (haccR : acceptsLocal (groups b) v (permToList π).reverse = true) :
    ∃ n s, ((u, v), n, s) ∈ cellRows a b := by
  let fs := extOrders.filter fun o =>
    acceptsLocal (groups a) u o && acceptsLocal (groups b) v o.reverse
  have hpos : 0 < fs.length :=
    List.length_pos_of_mem (List.mem_filter.2 ⟨permToList_mem_extOrders π, by simp [haccL, haccR]⟩)
  refine ⟨fs.length, pairs.map (fun (i, j) =>
    (fs.map fun o => if before i j o then (1 : Int) else -1).sum), ?_⟩
  unfold cellRows
  refine List.mem_filter.2 ⟨?_, decide_eq_true hpos⟩
  exact List.mem_flatMap.2 ⟨u, hu, List.mem_map.2 ⟨v, hv, rfl⟩⟩

private lemma cellRows_head_eq (a b : Matching) :
    (cellRows a b).head? = some (((99, 0), (99, 0)), 24, [0, 0, 0, 0, 0, 0]) := by
  unfold cellRows localModes
  have hfs : extOrders.filter (fun o => acceptsLocal (groups a) (99, 0) o &&
      acceptsLocal (groups b) (99, 0) o.reverse) = extOrders := by
    have hacc : ∀ (g : List (List Nat)) (o : List Nat), acceptsLocal g (99, 0) o = true := by
      intro g o; simp [acceptsLocal]
    simp [hacc]
  have hlen : extOrders.length = 24 := by decide
  have hsum : pairs.map (fun (i, j) =>
      (extOrders.map (fun o => if before i j o then (1 : Int) else -1)).sum) =
      [0, 0, 0, 0, 0, 0] := by decide
  simp only [List.flatMap_cons, List.map_cons, List.cons_append, List.filter_cons,
    hfs, hlen, hsum, show decide (24 > 0) = true by decide, ↓reduceIte, List.head?_cons]

end Perm4Matchings

/-! ### Section 2: Positional Cell Decomposition and Exact Cell Symmetry -/

section PositionalCells

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

private noncomputable def ordOf4 {S : Finset α} (f : Fin 4 ≃ S) (L : LinExt α) :
    Equiv.Perm (Fin 4) := by
  classical
  let vals : Finset (Fin (Fintype.card α)) := Finset.univ.image fun i : Fin 4 => L.1 (f i).1
  have hcard_v : vals.card = 4 := by
    rw [Finset.card_image_of_injective _ (fun i j h => f.injective (Subtype.ext (L.1.injective h))),
      Finset.card_univ, Fintype.card_fin]
  let emb := vals.orderEmbOfFin hcard_v
  exact Equiv.ofBijective
    (fun k : Fin 4 =>
      let p := emb k
      f.symm ⟨L.1.symm p, by
        have hp : p ∈ vals := Finset.orderEmbOfFin_mem vals hcard_v k
        obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hp
        have : L.1.symm p = (f i).1 := by rw [← hi, Equiv.symm_apply_apply]
        rw [this]; exact (f i).2⟩)
    ((Finite.injective_iff_bijective).1 fun k₁ k₂ h => by
      have h1 : (⟨L.1.symm (emb k₁), _⟩ : S) = ⟨L.1.symm (emb k₂), _⟩ := f.symm.injective h
      exact emb.injective (L.1.symm.injective (congrArg Subtype.val h1)))

omit [DecidableEq α] in
private lemma ordOf4_spec {S : Finset α} (f : Fin 4 ≃ S) (L : LinExt α) (π : Equiv.Perm (Fin 4)) :
    ordOf4 f L = π ↔ ∀ k m : Fin 4, k < m → L.Before (f (π k)).1 (f (π m)).1 := by
  classical
  have hord_mono : ∀ k m : Fin 4, k < m → L.Before (f (ordOf4 f L k)).1 (f (ordOf4 f L m)).1 := by
    intro k m hkm
    change L.1 (f (ordOf4 f L k)).1 < L.1 (f (ordOf4 f L m)).1
    simp only [ordOf4, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    exact (Finset.orderEmbOfFin _ _).strictMono hkm
  constructor
  · rintro rfl; exact hord_mono
  · intro hπ; apply Equiv.ext; intro k; by_contra hne
    have hcard_lt : ∀ (σ : Equiv.Perm (Fin 4)),
        (∀ a b : Fin 4, a < b → L.Before (f (σ a)).1 (f (σ b)).1) →
        ∀ a : Fin 4, (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (σ a)).1).card =
          a.val := by
      intro σ hσ a
      have heq : (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (σ a)).1) =
          (Finset.univ.filter fun b : Fin 4 => b < a).image σ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt
          refine ⟨σ.symm j, ?_, Equiv.apply_symm_apply σ j⟩
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with hEq | hgt
          · rw [hEq, Equiv.apply_symm_apply] at hlt; exact lt_irrefl _ hlt
          · have h1 := hσ a (σ.symm j) hgt
            rw [Equiv.apply_symm_apply] at h1; exact lt_asymm hlt h1
        · rintro ⟨b, hba, rfl⟩; exact hσ b a hba
      rw [heq, Finset.card_image_of_injective _ σ.injective]
      fin_cases a <;> decide
    have h1 := hcard_lt (ordOf4 f L) hord_mono k
    have h2 := hcard_lt π hπ k
    have hne_pos : L.1 (f (ordOf4 f L k)).1 ≠ L.1 (f (π k)).1 := fun hEq =>
      hne (f.injective (Subtype.ext (L.1.injective hEq)))
    rcases lt_or_gt_of_ne hne_pos with hlt | hgt
    · have hss : (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (ordOf4 f L k)).1) ⊂
          (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (π k)).1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hlt,
          fun hEq => ?_⟩
        have hm : ordOf4 f L k ∈
            Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (π k)).1 := by simp [hlt]
        rw [← hEq] at hm; simp at hm
      have := Finset.card_lt_card hss; omega
    · have hss : (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (π k)).1) ⊂
          (Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (ordOf4 f L k)).1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hgt,
          fun hEq => ?_⟩
        have hm : π k ∈
            Finset.univ.filter fun j : Fin 4 => L.1 (f j).1 < L.1 (f (ordOf4 f L k)).1 := by
          simp [hgt]
        rw [← hEq] at hm; simp at hm
      have := Finset.card_lt_card hss; omega

/-- Bundled matching-profile specification for a 4-element designated antichain `S` with disjoint
cap-2 omissions and labeling `f : Fin 4 ≃ S`. -/
private structure DisjProfile4 (S : Finset α) (f : Fin 4 ≃ S) where
  hS : IsDesignatedAntichain S
  hdisj : HasDisjointOmissions S
  hcaps : HasSideCaps S 2 2
  aIdx : Fin 10
  bIdx : Fin 10
  hL_pair : ∀ a b : Fin 4, a < b →
    ((a.val, b.val) ∈ getMatch aIdx.val ↔ ∃ d ∈ lowerDist S, omissionSet S d = {(f a).1, (f b).1})
  hR_pair : ∀ a b : Fin 4, a < b →
    ((a.val, b.val) ∈ getMatch bIdx.val ↔ ∃ u ∈ upperDist S, omissionSet S u = {(f a).1, (f b).1})

private noncomputable def mkDisjProfile4 {S : Finset α} (hS : IsDesignatedAntichain S)
    (hdisj : HasDisjointOmissions S) (hcaps : HasSideCaps S 2 2) (f : Fin 4 ≃ S) :
    DisjProfile4 S f := by
  classical
  have hEL : ∀ a b c d : Fin 4, a < b → c < d →
      (∃ x ∈ lowerDist S, omissionSet S x = {(f a).1, (f b).1}) →
      (∃ y ∈ lowerDist S, omissionSet S y = {(f c).1, (f d).1}) →
      (a, b) ≠ (c, d) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro a b c d hab hcd ⟨x, hxD, hx⟩ ⟨y, hyD, hy⟩ hne
    have hne_set : omissionSet S x ≠ omissionSet S y := by
      rw [hx, hy]; intro hEq
      have ha : (f a).1 ∈ ({(f c).1, (f d).1} : Finset α) := hEq ▸ Finset.mem_insert_self _ _
      have hb : (f b).1 ∈ ({(f c).1, (f d).1} : Finset α) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have h1 : a = c := f.injective (Subtype.ext ha)
        have h2 : b = c := f.injective (Subtype.ext hb); exact hab.ne (h1.trans h2.symm)
      · exact hne (Prod.ext (f.injective (Subtype.ext ha)) (f.injective (Subtype.ext hb)))
      · have h1 : a = d := f.injective (Subtype.ext ha)
        have h2 : b = c := f.injective (Subtype.ext hb); omega
      · have h1 : a = d := f.injective (Subtype.ext ha)
        have h2 : b = d := f.injective (Subtype.ext hb); exact hab.ne (h1.trans h2.symm)
    have hd := hdisj.1 x hxD y hyD hne_set
    rw [hx, hy, Finset.disjoint_left] at hd
    refine ⟨fun h => hd (Finset.mem_insert_self _ _) (by rw [h]; simp),
            fun h => hd (Finset.mem_insert_self _ _) (by rw [h]; simp),
            fun h => hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; simp),
            fun h => hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; simp)⟩
  have hER : ∀ a b c d : Fin 4, a < b → c < d →
      (∃ x ∈ upperDist S, omissionSet S x = {(f a).1, (f b).1}) →
      (∃ y ∈ upperDist S, omissionSet S y = {(f c).1, (f d).1}) →
      (a, b) ≠ (c, d) → a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    intro a b c d hab hcd ⟨x, hxU, hx⟩ ⟨y, hyU, hy⟩ hne
    have hne_set : omissionSet S x ≠ omissionSet S y := by
      rw [hx, hy]; intro hEq
      have ha : (f a).1 ∈ ({(f c).1, (f d).1} : Finset α) := hEq ▸ Finset.mem_insert_self _ _
      have hb : (f b).1 ∈ ({(f c).1, (f d).1} : Finset α) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · have h1 : a = c := f.injective (Subtype.ext ha)
        have h2 : b = c := f.injective (Subtype.ext hb); exact hab.ne (h1.trans h2.symm)
      · exact hne (Prod.ext (f.injective (Subtype.ext ha)) (f.injective (Subtype.ext hb)))
      · have h1 : a = d := f.injective (Subtype.ext ha)
        have h2 : b = c := f.injective (Subtype.ext hb); omega
      · have h1 : a = d := f.injective (Subtype.ext ha)
        have h2 : b = d := f.injective (Subtype.ext hb); exact hab.ne (h1.trans h2.symm)
    have hd := hdisj.2 x hxU y hyU hne_set
    rw [hx, hy, Finset.disjoint_left] at hd
    refine ⟨fun h => hd (Finset.mem_insert_self _ _) (by rw [h]; simp),
            fun h => hd (Finset.mem_insert_self _ _) (by rw [h]; simp),
            fun h => hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; simp),
            fun h => hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (by rw [h]; simp)⟩
  have haEx := extractMatchingIdx _ hEL
  have hbEx := extractMatchingIdx _ hER
  exact ⟨hS, hdisj, hcaps, haEx.choose, hbEx.choose, haEx.choose_spec, hbEx.choose_spec⟩

/-- Every lower distinguisher omitting `(f k).1` has omission set equal to the exact cohort
`(groups (getMatch P.aIdx.val))[grpOf P.aIdx k]`. -/
private lemma lowerDist_omission_eq_cohort {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {d : α} (hd : d ∈ lowerDist S) {k : Fin 4} (hk : (f k).1 ∈ omissionSet S d) :
    ∀ j : Fin 4, (f j).1 ∈ omissionSet S d ↔
      j.val ∈ (groups (getMatch P.aIdx.val))[grpOf P.aIdx k]?.getD [] := by
  have hspec := grpOf_spec P.aIdx k
  rcases groups_elem_spec P.aIdx (grpOf P.aIdx k) hspec.1 with
      ⟨a, b, hab, hmem, hgr⟩ | ⟨a, hnone, hgr⟩
  · obtain ⟨d', hd'D, hd'eq⟩ := (P.hL_pair a b hab).1 hmem
    have hkeq : k = a ∨ k = b := by
      have hk' := hspec.2.1; rw [hgr] at hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)
    have hkd' : (f k).1 ∈ omissionSet S d' := by
      rw [hd'eq]; rcases hkeq with rfl | rfl <;> simp
    have hEq : omissionSet S d = omissionSet S d' := by
      by_contra hne
      exact Finset.disjoint_left.1 (P.hdisj.1 d hd d' hd'D hne) hk hkd'
    intro j; rw [hEq, hd'eq, hgr]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Fin.val (f.injective (Subtype.ext h)))
      · exact Or.inr (congrArg Fin.val (f.injective (Subtype.ext h)))
    · rintro (h | h)
      · exact Or.inl (by rw [Fin.ext h])
      · exact Or.inr (by rw [Fin.ext h])
  · have hka : k = a := by
      have hk' := hspec.2.1; rw [hgr] at hk'; simp only [List.mem_singleton] at hk'
      exact Fin.ext hk'
    subst hka
    have hcard_le : (omissionSet S d).card ≤ 2 := P.hcaps.1 d hd
    have hnot2 : (omissionSet S d).card ≠ 2 := by
      intro h2
      obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.1 h2
      have hxS : x ∈ S := (mem_omissionSet.1 (hEq ▸ Finset.mem_insert_self _ _)).1
      have hyS : y ∈ S :=
        (mem_omissionSet.1 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      let ix := f.symm ⟨x, hxS⟩; let iy := f.symm ⟨y, hyS⟩
      have hne_i : ix ≠ iy := fun h => hxy (congrArg Subtype.val (f.symm.injective h))
      have hx_eq : (f ix).1 = x := by simp [ix]
      have hy_eq : (f iy).1 = y := by simp [iy]
      have hk_in : k = ix ∨ k = iy := by
        rw [hEq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h
        · exact Or.inl (f.injective (Subtype.ext (h.trans hx_eq.symm)))
        · exact Or.inr (f.injective (Subtype.ext (h.trans hy_eq.symm)))
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have hpair : (ix.val, iy.val) ∈ getMatch P.aIdx.val :=
          (P.hL_pair ix iy hlt).2 ⟨d, hd, by rw [hEq, hx_eq, hy_eq]⟩
        rcases hk_in with rfl | rfl
        · exact (hnone iy).1 hpair
        · exact (hnone ix).2 hpair
      · have hpair : (iy.val, ix.val) ∈ getMatch P.aIdx.val :=
          (P.hL_pair iy ix hgt).2 ⟨d, hd, by rw [hEq, hx_eq, hy_eq, Finset.pair_comm]⟩
        rcases hk_in with rfl | rfl
        · exact (hnone iy).2 hpair
        · exact (hnone ix).1 hpair
    have hcard1 : (omissionSet S d).card = 1 := by
      have hpos : 0 < (omissionSet S d).card := Finset.card_pos.2 ⟨_, hk⟩; omega
    have hsing : omissionSet S d = {(f k).1} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      have : (f k).1 = x := Finset.mem_singleton.1 (hx ▸ hk)
      rw [hx, this]
    intro j; rw [hsing, hgr]
    simp only [Finset.mem_singleton, List.mem_singleton]
    exact ⟨fun h => congrArg Fin.val (f.injective (Subtype.ext h)), fun h => by rw [Fin.ext h]⟩

private lemma upperDist_omission_eq_cohort {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {u : α} (hu : u ∈ upperDist S) {k : Fin 4} (hk : (f k).1 ∈ omissionSet S u) :
    ∀ j : Fin 4, (f j).1 ∈ omissionSet S u ↔
      j.val ∈ (groups (getMatch P.bIdx.val))[grpOf P.bIdx k]?.getD [] := by
  have hspec := grpOf_spec P.bIdx k
  rcases groups_elem_spec P.bIdx (grpOf P.bIdx k) hspec.1 with
      ⟨a, b, hab, hmem, hgr⟩ | ⟨a, hnone, hgr⟩
  · obtain ⟨u', hu'U, hu'eq⟩ := (P.hR_pair a b hab).1 hmem
    have hkeq : k = a ∨ k = b := by
      have hk' := hspec.2.1; rw [hgr] at hk'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk'
      rcases hk' with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)
    have hku' : (f k).1 ∈ omissionSet S u' := by
      rw [hu'eq]; rcases hkeq with rfl | rfl <;> simp
    have hEq : omissionSet S u = omissionSet S u' := by
      by_contra hne
      exact Finset.disjoint_left.1 (P.hdisj.2 u hu u' hu'U hne) hk hku'
    intro j; rw [hEq, hu'eq, hgr]
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (h | h)
      · exact Or.inl (congrArg Fin.val (f.injective (Subtype.ext h)))
      · exact Or.inr (congrArg Fin.val (f.injective (Subtype.ext h)))
    · rintro (h | h)
      · exact Or.inl (by rw [Fin.ext h])
      · exact Or.inr (by rw [Fin.ext h])
  · have hka : k = a := by
      have hk' := hspec.2.1; rw [hgr] at hk'; simp only [List.mem_singleton] at hk'
      exact Fin.ext hk'
    subst hka
    have hcard_le : (omissionSet S u).card ≤ 2 := P.hcaps.2 u hu
    have hnot2 : (omissionSet S u).card ≠ 2 := by
      intro h2
      obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.1 h2
      have hxS : x ∈ S := (mem_omissionSet.1 (hEq ▸ Finset.mem_insert_self _ _)).1
      have hyS : y ∈ S :=
        (mem_omissionSet.1 (hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
      let ix := f.symm ⟨x, hxS⟩; let iy := f.symm ⟨y, hyS⟩
      have hne_i : ix ≠ iy := fun h => hxy (congrArg Subtype.val (f.symm.injective h))
      have hx_eq : (f ix).1 = x := by simp [ix]
      have hy_eq : (f iy).1 = y := by simp [iy]
      have hk_in : k = ix ∨ k = iy := by
        rw [hEq] at hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with h | h
        · exact Or.inl (f.injective (Subtype.ext (h.trans hx_eq.symm)))
        · exact Or.inr (f.injective (Subtype.ext (h.trans hy_eq.symm)))
      rcases lt_or_gt_of_ne hne_i with hlt | hgt
      · have hpair : (ix.val, iy.val) ∈ getMatch P.bIdx.val :=
          (P.hR_pair ix iy hlt).2 ⟨u, hu, by rw [hEq, hx_eq, hy_eq]⟩
        rcases hk_in with rfl | rfl
        · exact (hnone iy).1 hpair
        · exact (hnone ix).2 hpair
      · have hpair : (iy.val, ix.val) ∈ getMatch P.bIdx.val :=
          (P.hR_pair iy ix hgt).2 ⟨u, hu, by rw [hEq, hx_eq, hy_eq, Finset.pair_comm]⟩
        rcases hk_in with rfl | rfl
        · exact (hnone iy).2 hpair
        · exact (hnone ix).1 hpair
    have hcard1 : (omissionSet S u).card = 1 := by
      have hpos : 0 < (omissionSet S u).card := Finset.card_pos.2 ⟨_, hk⟩; omega
    have hsing : omissionSet S u = {(f k).1} := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      have : (f k).1 = x := Finset.mem_singleton.1 (hx ▸ hk)
      rw [hx, this]
    intro j; rw [hsing, hgr]
    simp only [Finset.mem_singleton, List.mem_singleton]
    exact ⟨fun h => congrArg Fin.val (f.injective (Subtype.ext h)), fun h => by rw [Fin.ext h]⟩

/-- Lower distinguishers whose omission set is cohort `c`. -/
private noncomputable def cohortSetL {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (c : Nat) : Finset α := by
  classical
  exact (lowerDist S).filter fun d =>
    (omissionSet S d).Nonempty ∧
    ∀ j : Fin 4, (f j).1 ∈ omissionSet S d ↔ j.val ∈ (groups (getMatch P.aIdx.val))[c]?.getD []

/-- Upper distinguishers whose omission set is cohort `c`. -/
private noncomputable def cohortSetR {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (c : Nat) : Finset α := by
  classical
  exact (upperDist S).filter fun u =>
    (omissionSet S u).Nonempty ∧
    ∀ j : Fin 4, (f j).1 ∈ omissionSet S u ↔ j.val ∈ (groups (getMatch P.bIdx.val))[c]?.getD []

private lemma mem_cohortSetL_of_omission {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {d : α} (hd : d ∈ lowerDist S) {k : Fin 4} (hk : (f k).1 ∈ omissionSet S d) :
    d ∈ cohortSetL P (grpOf P.aIdx k) := by
  classical
  exact Finset.mem_filter.2 ⟨hd, ⟨_, hk⟩, lowerDist_omission_eq_cohort P hd hk⟩

private lemma mem_cohortSetR_of_omission {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {u : α} (hu : u ∈ upperDist S) {k : Fin 4} (hk : (f k).1 ∈ omissionSet S u) :
    u ∈ cohortSetR P (grpOf P.bIdx k) := by
  classical
  exact Finset.mem_filter.2 ⟨hu, ⟨_, hk⟩, upperDist_omission_eq_cohort P hu hk⟩

private lemma cohortSetL_disj {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {c₁ c₂ : Nat} (hne : c₁ ≠ c₂)
    (hc₁ : c₁ < (groups (getMatch P.aIdx.val)).length)
    (hc₂ : c₂ < (groups (getMatch P.aIdx.val)).length) :
    Disjoint (cohortSetL P c₁) (cohortSetL P c₂) := by
  classical
  rw [Finset.disjoint_left]; intro d h1 h2
  obtain ⟨_, ⟨t, ht⟩, heq1⟩ := Finset.mem_filter.1 h1
  obtain ⟨_, _, heq2⟩ := Finset.mem_filter.1 h2
  have htS : t ∈ S := (mem_omissionSet.1 ht).1
  let k := f.symm ⟨t, htS⟩
  have hkt : (f k).1 ∈ omissionSet S d := by simpa [k] using ht
  have hi1 := (grpOf_spec P.aIdx k).2.2 c₁ hc₁ ((heq1 k).1 hkt)
  have hi2 := (grpOf_spec P.aIdx k).2.2 c₂ hc₂ ((heq2 k).1 hkt)
  exact hne (hi1.trans hi2.symm)

private lemma cohortSetR_downward {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) (c : Nat)
    {y z : α} (hy : y ∈ upperDist S) (hz : z ∈ cohortSetR P c) (hyz : y < z) :
    y ∈ cohortSetR P c := by
  classical
  obtain ⟨hzU, ⟨t, ht⟩, heq⟩ := Finset.mem_filter.1 hz
  have hsub : omissionSet S z ⊆ omissionSet S y := by
    intro s hs
    obtain ⟨hsS, hinc⟩ := mem_omissionSet.1 hs
    refine mem_omissionSet.2 ⟨hsS, fun hle => ?_, fun hle => hinc.2 (hle.trans hyz.le)⟩
    obtain ⟨_, t', ht', ht'y⟩ := mem_upperDist.1 hy
    have hlt' : t' < s := lt_of_lt_of_le ht'y hle
    exact P.hS.not_le ht' hsS hlt'.ne hlt'.le
  have hEq_om : omissionSet S y = omissionSet S z := by
    by_contra hne
    exact Finset.disjoint_left.1 (P.hdisj.2 y hy z hzU hne) (hsub ht) ht
  exact Finset.mem_filter.2 ⟨hy, ⟨t, hsub ht⟩, fun j => by rw [hEq_om]; exact heq j⟩

private lemma cohortSetL_upward {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) (c : Nat)
    {x y : α} (hx : x ∈ cohortSetL P c) (hy : y ∈ lowerDist S) (hxy : x < y) :
    y ∈ cohortSetL P c := by
  classical
  obtain ⟨hxD, ⟨t, ht⟩, heq⟩ := Finset.mem_filter.1 hx
  have hsub : omissionSet S x ⊆ omissionSet S y := by
    intro s hs
    obtain ⟨hsS, hinc⟩ := mem_omissionSet.1 hs
    refine mem_omissionSet.2 ⟨hsS, fun hle => hinc.1 (hxy.le.trans hle), fun hle => ?_⟩
    obtain ⟨_, t', ht', hyt'⟩ := mem_lowerDist.1 hy
    have hlt' : s < t' := lt_of_le_of_lt hle hyt'
    exact P.hS.not_le hsS ht' hlt'.ne hlt'.le
  have hEq_om : omissionSet S y = omissionSet S x := by
    by_contra hne
    exact Finset.disjoint_left.1 (P.hdisj.1 y hy x hxD hne) (hsub ht) ht
  exact Finset.mem_filter.2 ⟨hy, ⟨t, hsub ht⟩, fun j => by rw [hEq_om]; exact heq j⟩

/-- Left positional mode of a linear extension `L`: `(99, 0)` if all `lowerDist S` precede `s₀`,
else `(cohort(s₀), 2)` if some `d ∈ lowerDist S` follows `s₁`, else `(cohort(s₀), 1)`. -/
private noncomputable def leftModeOf {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (L : LinExt α) : LocalMode := by
  classical
  let π := ordOf4 f L
  exact if ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d then
    if ∃ d ∈ lowerDist S, L.Before (f (π 1)).1 d then (grpOf P.aIdx (π 0), 2)
    else (grpOf P.aIdx (π 0), 1)
  else (99, 0)

/-- Right positional mode of a linear extension `L`: `(99, 0)` if all `upperDist S` follow `s₃`,
else `(cohort(s₃), 2)` if some `u ∈ upperDist S` precedes `s₂`, else `(cohort(s₃), 1)`. -/
private noncomputable def rightModeOf {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (L : LinExt α) : LocalMode := by
  classical
  let π := ordOf4 f L
  exact if ∃ u ∈ upperDist S, L.Before u (f (π 3)).1 then
    if ∃ u ∈ upperDist S, L.Before u (f (π 2)).1 then (grpOf P.bIdx (π 3), 2)
    else (grpOf P.bIdx (π 3), 1)
  else (99, 0)

private lemma lowerDist_before_slot2 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (L : LinExt α) {d : α} (hd : d ∈ lowerDist S) :
    L.Before d (f (ordOf4 f L 2)).1 := by
  let π := ordOf4 f L
  by_contra hnot
  have hne2 : d ≠ (f (π 2)).1 := fun h => (mem_lowerDist.1 hd).1 (h ▸ (f (π 2)).2)
  have hgt2 : L.Before (f (π 2)).1 d := (L.before_or_before hne2).resolve_left hnot
  have hord := (ordOf4_spec f L π).1 rfl
  have hgt1 : L.Before (f (π 1)).1 d := L.before_trans (hord 1 2 (by decide)) hgt2
  have hgt0 : L.Before (f (π 0)).1 d := L.before_trans (hord 0 1 (by decide)) hgt1
  have hom : ∀ k : Fin 3, (f (π ⟨k.val, by omega⟩)).1 ∈ omissionSet S d := by
    intro k
    by_contra hno
    have hlt : d < (f (π ⟨k.val, by omega⟩)).1 :=
      lt_of_mem_lowerDist_not_mem_omission P.hS hd (f _).2 hno
    have hbef : L.Before d (f (π ⟨k.val, by omega⟩)).1 := L.2 hlt
    fin_cases k
    · exact L.before_asymm hgt0 hbef
    · exact L.before_asymm hgt1 hbef
    · exact L.before_asymm hgt2 hbef
  have h3le : 3 ≤ (omissionSet S d).card := by
    have hsub : ({(f (π 0)).1, (f (π 1)).1, (f (π 2)).1} : Finset α) ⊆ omissionSet S d := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hom 0
      · exact hom 1
      · exact hom 2
    have h01 : (f (π 0)).1 ≠ (f (π 1)).1 := fun h =>
      (by decide : (0 : Fin 4) ≠ 1) (π.injective (f.injective (Subtype.ext h)))
    have h02 : (f (π 0)).1 ≠ (f (π 2)).1 := fun h =>
      (by decide : (0 : Fin 4) ≠ 2) (π.injective (f.injective (Subtype.ext h)))
    have h12 : (f (π 1)).1 ≠ (f (π 2)).1 := fun h =>
      (by decide : (1 : Fin 4) ≠ 2) (π.injective (f.injective (Subtype.ext h)))
    have hc3 : ({(f (π 0)).1, (f (π 1)).1, (f (π 2)).1} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h12]; simp [h01, h02]
    exact hc3 ▸ Finset.card_le_card hsub
  have := P.hcaps.1 d hd; omega

private lemma upperDist_after_slot1 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (L : LinExt α) {u : α} (hu : u ∈ upperDist S) :
    L.Before (f (ordOf4 f L 1)).1 u := by
  let π := ordOf4 f L
  by_contra hnot
  have hne1 : (f (π 1)).1 ≠ u := fun h => (mem_upperDist.1 hu).1 (h ▸ (f (π 1)).2)
  have hlt1 : L.Before u (f (π 1)).1 := (L.before_or_before hne1).resolve_left hnot
  have hord := (ordOf4_spec f L π).1 rfl
  have hlt2 : L.Before u (f (π 2)).1 := L.before_trans hlt1 (hord 1 2 (by decide))
  have hlt3 : L.Before u (f (π 3)).1 := L.before_trans hlt2 (hord 2 3 (by decide))
  have hom : ∀ k : Fin 3, (f (π ⟨k.val + 1, by omega⟩)).1 ∈ omissionSet S u := by
    intro k
    by_contra hno
    have hlt : (f (π ⟨k.val + 1, by omega⟩)).1 < u :=
      lt_of_mem_upperDist_not_mem_omission P.hS hu (f _).2 hno
    have hbef : L.Before (f (π ⟨k.val + 1, by omega⟩)).1 u := L.2 hlt
    fin_cases k
    · exact L.before_asymm hlt1 hbef
    · exact L.before_asymm hlt2 hbef
    · exact L.before_asymm hlt3 hbef
  have h3le : 3 ≤ (omissionSet S u).card := by
    have hsub : ({(f (π 1)).1, (f (π 2)).1, (f (π 3)).1} : Finset α) ⊆ omissionSet S u := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hom 0
      · exact hom 1
      · exact hom 2
    have h12 : (f (π 1)).1 ≠ (f (π 2)).1 := fun h =>
      (by decide : (1 : Fin 4) ≠ 2) (π.injective (f.injective (Subtype.ext h)))
    have h13 : (f (π 1)).1 ≠ (f (π 3)).1 := fun h =>
      (by decide : (1 : Fin 4) ≠ 3) (π.injective (f.injective (Subtype.ext h)))
    have h23 : (f (π 2)).1 ≠ (f (π 3)).1 := fun h =>
      (by decide : (2 : Fin 4) ≠ 3) (π.injective (f.injective (Subtype.ext h)))
    have hc3 : ({(f (π 1)).1, (f (π 2)).1, (f (π 3)).1} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]; simp [h12, h13]
    exact hc3 ▸ Finset.card_le_card hsub
  have := P.hcaps.2 u hu; omega

private lemma leftModeOf_props {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (L : LinExt α) :
    let u := leftModeOf P L
    let π := ordOf4 f L
    u ∈ localModes (groups (getMatch P.aIdx.val)) ∧
    acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
    (∀ d ∈ lowerDist S, ∀ hu : u.2 ≤ 2, L.Before d (f (π ⟨u.2, by omega⟩)).1) ∧
    (∀ d ∈ lowerDist S, L.Before (f (π 0)).1 d → d ∈ cohortSetL P u.1) := by
  classical
  dsimp only [leftModeOf]
  have hord := (ordOf4_spec f L (ordOf4 f L)).1 rfl
  by_cases h0 : ∃ d ∈ lowerDist S, L.Before (f (ordOf4 f L 0)).1 d
  · simp only [h0, ↓reduceIte]
    have hgrp0 := grpOf_spec P.aIdx (ordOf4 f L 0)
    have hcoh : ∀ d ∈ lowerDist S, L.Before (f (ordOf4 f L 0)).1 d →
        d ∈ cohortSetL P (grpOf P.aIdx (ordOf4 f L 0)) := by
      intro d hd hlt
      have hom0 : (f (ordOf4 f L 0)).1 ∈ omissionSet S d := by
        by_contra hno
        exact L.before_asymm hlt (L.2 (lt_of_mem_lowerDist_not_mem_omission P.hS hd (f _).2 hno))
      exact mem_cohortSetL_of_omission P hd hom0
    by_cases h1 : ∃ d ∈ lowerDist S, L.Before (f (ordOf4 f L 1)).1 d
    · simp only [h1, ↓reduceIte]
      obtain ⟨d₁, hd₁D, hd₁gt⟩ := h1
      have hd₁gt0 : L.Before (f (ordOf4 f L 0)).1 d₁ := L.before_trans (hord 0 1 (by decide)) hd₁gt
      have hom0 : (f (ordOf4 f L 0)).1 ∈ omissionSet S d₁ := by
        by_contra hno
        exact L.before_asymm hd₁gt0 (L.2 (lt_of_mem_lowerDist_not_mem_omission P.hS hd₁D (f _).2
          hno))
      have hom1 : (f (ordOf4 f L 1)).1 ∈ omissionSet S d₁ := by
        by_contra hno
        exact L.before_asymm hd₁gt (L.2 (lt_of_mem_lowerDist_not_mem_omission P.hS hd₁D (f _).2
          hno))
      have h1in : (ordOf4 f L 1).val ∈
        (groups (getMatch P.aIdx.val))[grpOf P.aIdx (ordOf4 f L 0)]?.getD [] :=
        (lowerDist_omission_eq_cohort P hd₁D hom0 (ordOf4 f L 1)).1 hom1
      have hne01 : (ordOf4 f L 0).val ≠ (ordOf4 f L 1).val := fun h =>
        (by decide : (0 : Fin 4) ≠ 1) ((ordOf4 f L).injective (Fin.ext h))
      have hlen2 : 2 ≤
        ((groups (getMatch P.aIdx.val))[grpOf P.aIdx (ordOf4 f L 0)]?.getD []).length := by
        rcases groups_elem_spec P.aIdx (grpOf P.aIdx (ordOf4 f L 0)) hgrp0.1 with
            ⟨_, _, _, _, hEq⟩ | ⟨a, _, hEq⟩
        · simp [hEq]
        · rw [hEq] at h1in
          have h0in := hgrp0.2.1; rw [hEq] at h0in
          simp only [List.mem_singleton] at h0in h1in
          exact False.elim (hne01 (h0in.trans h1in.symm))
      refine ⟨(mem_localModes_iff P.aIdx _).2 (Or.inr ⟨hgrp0.1, by omega, hlen2⟩), ?_, ?_, hcoh⟩
      · unfold acceptsLocal permToList
        simpa using ⟨hgrp0.2.1, h1in⟩
      · intro d hd _; exact lowerDist_before_slot2 P L hd
    · simp only [h1, ↓reduceIte]
      have hlen1 : 1 ≤
        ((groups (getMatch P.aIdx.val))[grpOf P.aIdx (ordOf4 f L 0)]?.getD []).length := by
        cases hl : (groups (getMatch P.aIdx.val))[grpOf P.aIdx (ordOf4 f L 0)]?.getD [] with
        | nil => have := hgrp0.2.1; rw [hl] at this; cases this
        | cons _ _ => simp
      refine ⟨(mem_localModes_iff P.aIdx _).2 (Or.inr ⟨hgrp0.1, le_rfl, hlen1⟩), ?_, ?_, hcoh⟩
      · unfold acceptsLocal permToList; simpa using hgrp0.2.1
      · intro d hd _
        have hnot : ¬ L.Before (f (ordOf4 f L 1)).1 d := fun h => h1 ⟨d, hd, h⟩
        have hne : d ≠ (f (ordOf4 f L 1)).1 :=
          fun h => (mem_lowerDist.1 hd).1 (h ▸ (f (ordOf4 f L 1)).2)
        exact (L.before_or_before hne).resolve_right hnot
  · simp only [h0, ↓reduceIte]
    refine ⟨(mem_localModes_iff P.aIdx _).2 (Or.inl rfl), by simp [acceptsLocal], ?_, ?_⟩
    · intro d hd _
      have hnot : ¬ L.Before (f (ordOf4 f L 0)).1 d := fun h => h0 ⟨d, hd, h⟩
      have hne : d ≠ (f (ordOf4 f L 0)).1 :=
        fun h => (mem_lowerDist.1 hd).1 (h ▸ (f (ordOf4 f L 0)).2)
      exact (L.before_or_before hne).resolve_right hnot
    · intro d hd hlt; exact False.elim (h0 ⟨d, hd, hlt⟩)

private lemma rightModeOf_props {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (L : LinExt α) :
    let v := rightModeOf P L
    let π := ordOf4 f L
    v ∈ localModes (groups (getMatch P.bIdx.val)) ∧
    acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true ∧
    (∀ u ∈ upperDist S, ∀ hv : v.2 ≤ 2, L.Before (f (π ⟨3 - v.2, by omega⟩)).1 u) ∧
    (∀ u ∈ upperDist S, L.Before u (f (π 3)).1 → u ∈ cohortSetR P v.1) := by
  classical
  dsimp only [rightModeOf]
  have hord := (ordOf4_spec f L (ordOf4 f L)).1 rfl
  by_cases h0 : ∃ u ∈ upperDist S, L.Before u (f (ordOf4 f L 3)).1
  · simp only [h0, ↓reduceIte]
    have hgrp3 := grpOf_spec P.bIdx (ordOf4 f L 3)
    have hcoh : ∀ u ∈ upperDist S, L.Before u (f (ordOf4 f L 3)).1 →
        u ∈ cohortSetR P (grpOf P.bIdx (ordOf4 f L 3)) := by
      intro u hu hlt
      have hom3 : (f (ordOf4 f L 3)).1 ∈ omissionSet S u := by
        by_contra hno
        exact L.before_asymm hlt (L.2 (lt_of_mem_upperDist_not_mem_omission P.hS hu (f _).2 hno))
      exact mem_cohortSetR_of_omission P hu hom3
    by_cases h1 : ∃ u ∈ upperDist S, L.Before u (f (ordOf4 f L 2)).1
    · simp only [h1, ↓reduceIte]
      obtain ⟨u₁, hu₁U, hu₁lt⟩ := h1
      have hu₁lt3 : L.Before u₁ (f (ordOf4 f L 3)).1 := L.before_trans hu₁lt (hord 2 3 (by decide))
      have hom3 : (f (ordOf4 f L 3)).1 ∈ omissionSet S u₁ := by
        by_contra hno
        exact L.before_asymm hu₁lt3 (L.2 (lt_of_mem_upperDist_not_mem_omission P.hS hu₁U (f _).2
          hno))
      have hom2 : (f (ordOf4 f L 2)).1 ∈ omissionSet S u₁ := by
        by_contra hno
        exact L.before_asymm hu₁lt (L.2 (lt_of_mem_upperDist_not_mem_omission P.hS hu₁U (f _).2
          hno))
      have h2in : (ordOf4 f L 2).val ∈
        (groups (getMatch P.bIdx.val))[grpOf P.bIdx (ordOf4 f L 3)]?.getD [] :=
        (upperDist_omission_eq_cohort P hu₁U hom3 (ordOf4 f L 2)).1 hom2
      have hne32 : (ordOf4 f L 3).val ≠ (ordOf4 f L 2).val := fun h =>
        (by decide : (3 : Fin 4) ≠ 2) ((ordOf4 f L).injective (Fin.ext h))
      have hlen2 : 2 ≤
        ((groups (getMatch P.bIdx.val))[grpOf P.bIdx (ordOf4 f L 3)]?.getD []).length := by
        rcases groups_elem_spec P.bIdx (grpOf P.bIdx (ordOf4 f L 3)) hgrp3.1 with
            ⟨_, _, _, _, hEq⟩ | ⟨a, _, hEq⟩
        · simp [hEq]
        · rw [hEq] at h2in
          have h3in := hgrp3.2.1; rw [hEq] at h3in
          simp only [List.mem_singleton] at h3in h2in
          exact False.elim (hne32 (h3in.trans h2in.symm))
      refine ⟨(mem_localModes_iff P.bIdx _).2 (Or.inr ⟨hgrp3.1, by omega, hlen2⟩), ?_, ?_, hcoh⟩
      · unfold acceptsLocal permToList
        simpa using ⟨hgrp3.2.1, h2in⟩
      · intro u hu _; exact upperDist_after_slot1 P L hu
    · simp only [h1, ↓reduceIte]
      have hlen1 : 1 ≤
        ((groups (getMatch P.bIdx.val))[grpOf P.bIdx (ordOf4 f L 3)]?.getD []).length := by
        cases hl : (groups (getMatch P.bIdx.val))[grpOf P.bIdx (ordOf4 f L 3)]?.getD [] with
        | nil => have := hgrp3.2.1; rw [hl] at this; cases this
        | cons _ _ => simp
      refine ⟨(mem_localModes_iff P.bIdx _).2 (Or.inr ⟨hgrp3.1, le_rfl, hlen1⟩), ?_, ?_, hcoh⟩
      · unfold acceptsLocal permToList; simpa using hgrp3.2.1
      · intro u hu _
        have hnot : ¬ L.Before u (f (ordOf4 f L 2)).1 := fun h => h1 ⟨u, hu, h⟩
        have hne : (f (ordOf4 f L 2)).1 ≠ u :=
          fun h => (mem_upperDist.1 hu).1 (h ▸ (f (ordOf4 f L 2)).2)
        exact (L.before_or_before hne).resolve_right hnot
  · simp only [h0, ↓reduceIte]
    refine ⟨(mem_localModes_iff P.bIdx _).2 (Or.inl rfl), by simp [acceptsLocal], ?_, ?_⟩
    · intro u hu _
      have hnot : ¬ L.Before u (f (ordOf4 f L 3)).1 := fun h => h0 ⟨u, hu, h⟩
      have hne : (f (ordOf4 f L 3)).1 ≠ u :=
        fun h => (mem_upperDist.1 hu).1 (h ▸ (f (ordOf4 f L 3)).2)
      exact (L.before_or_before hne).resolve_right hnot
    · intro u hu hlt; exact False.elim (h0 ⟨u, hu, hlt⟩)

/-- **Exact Positional Cell Symmetry**: for any positional cell `(u, v)` and any two permutations
`π₁, π₂ : Equiv.Perm (Fin 4)` both accepted by `(u, v)`, relabeling `S` via `f (π₁ k) ↦ f (π₂ k)`
gives a bijection between the two fibers. -/
private lemma cell_perm_card_eq {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {u v : LocalMode} {π₁ π₂ : Equiv.Perm (Fin 4)}
    (hu : u ∈ localModes (groups (getMatch P.aIdx.val)))
    (hv : v ∈ localModes (groups (getMatch P.bIdx.val)))
    (h1 : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π₁) = true ∧
          acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π₁).reverse = true)
    (h2 : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π₂) = true ∧
          acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π₂).reverse = true) :
    Nat.card {L : LinExt α // ordOf4 f L = π₁ ∧ leftModeOf P L = u ∧ rightModeOf P L = v} =
      Nat.card {L : LinExt α // ordOf4 f L = π₂ ∧ leftModeOf P L = u ∧ rightModeOf P L = v} := by
  classical
  have hu2 : u.2 ≤ 2 := by
    rcases (mem_localModes_iff P.aIdx u).1 hu with rfl | ⟨_, _, hle⟩
    · decide
    · exact hle.trans (groups_len_le_two P.aIdx u.1)
  have hv2 : v.2 ≤ 2 := by
    rcases (mem_localModes_iff P.bIdx v).1 hv with rfl | ⟨_, _, hle⟩
    · decide
    · exact hle.trans (groups_len_le_two P.bIdx v.1)
  let relab (σ₁ σ₂ : Equiv.Perm (Fin 4)) : α ≃ α :=
    { toFun := fun x => if hx : x ∈ S then (f (σ₂ (σ₁.symm (f.symm ⟨x, hx⟩)))).1 else x
      invFun := fun x => if hx : x ∈ S then (f (σ₁ (σ₂.symm (f.symm ⟨x, hx⟩)))).1 else x
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · simp [hx, (f _).2]
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : x ∈ S
        · simp [hx, (f _).2]
        · simp [hx] }
  have hrelab_S : ∀ σ₁ σ₂ k, relab σ₁ σ₂ (f (σ₁ k)).1 = (f (σ₂ k)).1 := fun σ₁ σ₂ k => by
    simp [relab, (f (σ₁ k)).2]
  have hrelab_notS : ∀ σ₁ σ₂ x, x ∉ S → relab σ₁ σ₂ x = x := fun σ₁ σ₂ x hx => by
    simp [relab, hx]
  have hmap : ∀ (σ₁ σ₂ : Equiv.Perm (Fin 4))
      (_ : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList σ₁) = true ∧
           acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList σ₁).reverse = true)
      (hacc2 : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList σ₂) = true ∧
               acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList σ₂).reverse = true)
      (L : LinExt α),
      ordOf4 f L = σ₁ → leftModeOf P L = u → rightModeOf P L = v →
      ∃ L' : LinExt α, L'.1 = (relab σ₂ σ₁).trans L.1 ∧
        ordOf4 f L' = σ₂ ∧ leftModeOf P L' = u ∧ rightModeOf P L' = v := by
    intro σ₁ σ₂ hacc1 hacc2 L hord hL hR
    have hLprops := leftModeOf_props P L
    have hRprops := rightModeOf_props P L
    simp only [hord, hL] at hLprops
    simp only [hord, hR] at hRprops
    have hord_mono := (ordOf4_spec f L σ₁).1 hord
    have hmono : StrictMono ((relab σ₂ σ₁).trans L.1) := by
      intro x y hxy
      change L.1 (relab σ₂ σ₁ x) < L.1 (relab σ₂ σ₁ y)
      by_cases hx : x ∈ S
      · by_cases hy : y ∈ S
        · exact False.elim (P.hS.not_le hx hy hxy.ne hxy.le)
        · have hyU : y ∈ upperDist S := mem_upperDist.2 ⟨hy, x, hx, hxy⟩
          let k := σ₂.symm (f.symm ⟨x, hx⟩)
          have hxk : (f (σ₂ k)).1 = x := by simp [k]
          have hrx : relab σ₂ σ₁ x = (f (σ₁ k)).1 := by rw [← hxk, hrelab_S]
          rw [hrx, hrelab_notS _ _ y hy]
          by_cases hle : k.val ≤ 3 - v.2
          · have h1' : L.Before (f (σ₁ ⟨3 - v.2, by omega⟩)).1 y := hRprops.2.2.1 y hyU hv2
            rcases eq_or_lt_of_le hle with hEq | hlt
            · have hk_eq : k = ⟨3 - v.2, by omega⟩ := Fin.ext hEq
              rwa [hk_eq]
            · exact L.before_trans (hord_mono k ⟨3 - v.2, by omega⟩ (Fin.lt_def.2 hlt)) h1'
          · push Not at hle
            have hvpos : 1 ≤ v.2 := by omega
            have hv_in : v.1 < (groups (getMatch P.bIdx.val)).length := by
              rcases (mem_localModes_iff P.bIdx v).1 hv with h99 | ⟨hlt, _, _⟩
              · rw [h99] at hvpos; omega
              · exact hlt
            have hmem_k : ∀ (σ : Equiv.Perm (Fin 4)),
                acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList σ).reverse = true →
                (σ k).val ∈ (groups (getMatch P.bIdx.val))[v.1]?.getD [] := by
              intro σ hacc
              unfold acceptsLocal permToList at hacc
              have hkpos : 3 - k.val < v.2 := by omega
              have hrev : ([(σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val].reverse.take v.2) =
                  ([(σ 3).val, (σ 2).val, (σ 1).val, (σ 0).val].take v.2) := rfl
              rw [hrev, List.all_eq_true] at hacc
              have hmem' : (σ k).val ∈ ([(σ 3).val, (σ 2).val, (σ 1).val, (σ 0).val].take v.2) := by
                generalize hk' : k = k' at hkpos ⊢
                fin_cases k' <;>
                  (rcases v with ⟨v1, v2⟩; dsimp at hkpos hv2 ⊢;
                   interval_cases v2 <;> simp)
              exact List.contains_iff_mem.1 (hacc _ hmem')
            have hk2_in := hmem_k σ₂ hacc2.2
            have hk1_in := hmem_k σ₁ hacc1.2
            have hnot_om1 : (f (σ₁ k)).1 ∉ omissionSet S y := by
              intro hom1
              have hgr1 := (grpOf_spec P.bIdx (σ₁ k)).2.2 v.1 hv_in hk1_in
              have hom2 : (f (σ₂ k)).1 ∈ omissionSet S y :=
                (upperDist_omission_eq_cohort P hyU hom1 (σ₂ k)).2 (hgr1 ▸ hk2_in)
              rw [hxk] at hom2
              exact (mem_omissionSet.1 hom2).2.2 hxy.le
            exact L.2 (lt_of_mem_upperDist_not_mem_omission P.hS hyU (f _).2 hnot_om1)
      · by_cases hy : y ∈ S
        · have hxD : x ∈ lowerDist S := mem_lowerDist.2 ⟨hx, y, hy, hxy⟩
          let k := σ₂.symm (f.symm ⟨y, hy⟩)
          have hyk : (f (σ₂ k)).1 = y := by simp [k]
          have hry : relab σ₂ σ₁ y = (f (σ₁ k)).1 := by rw [← hyk, hrelab_S]
          rw [hry, hrelab_notS _ _ x hx]
          by_cases hge : u.2 ≤ k.val
          · have h1' : L.Before x (f (σ₁ ⟨u.2, by omega⟩)).1 := hLprops.2.2.1 x hxD hu2
            rcases eq_or_lt_of_le hge with hEq | hlt
            · have hk_eq : k = ⟨u.2, by omega⟩ := Fin.ext hEq.symm
              rwa [hk_eq]
            · exact L.before_trans h1' (hord_mono ⟨u.2, by omega⟩ k (Fin.lt_def.2 hlt))
          · push Not at hge
            have hupos : 1 ≤ u.2 := by omega
            have hu_in : u.1 < (groups (getMatch P.aIdx.val)).length := by
              rcases (mem_localModes_iff P.aIdx u).1 hu with h99 | ⟨hlt, _, _⟩
              · rw [h99] at hupos; omega
              · exact hlt
            have hmem_k : ∀ (σ : Equiv.Perm (Fin 4)),
                acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList σ) = true →
                (σ k).val ∈ (groups (getMatch P.aIdx.val))[u.1]?.getD [] := by
              intro σ hacc
              unfold acceptsLocal permToList at hacc
              rw [List.all_eq_true] at hacc
              have hmem' : (σ k).val ∈ ([(σ 0).val, (σ 1).val, (σ 2).val, (σ 3).val].take u.2) := by
                generalize hk' : k = k' at hge ⊢
                fin_cases k' <;>
                  (rcases u with ⟨u1, u2⟩; dsimp at hge hu2 ⊢;
                   interval_cases u2 <;> simp)
              exact List.contains_iff_mem.1 (hacc _ hmem')
            have hk2_in := hmem_k σ₂ hacc2.1
            have hk1_in := hmem_k σ₁ hacc1.1
            have hnot_om1 : (f (σ₁ k)).1 ∉ omissionSet S x := by
              intro hom1
              have hgr1 := (grpOf_spec P.aIdx (σ₁ k)).2.2 u.1 hu_in hk1_in
              have hom2 : (f (σ₂ k)).1 ∈ omissionSet S x :=
                (lowerDist_omission_eq_cohort P hxD hom1 (σ₂ k)).2 (hgr1 ▸ hk2_in)
              rw [hyk] at hom2
              exact (mem_omissionSet.1 hom2).2.1 hxy.le
            exact L.2 (lt_of_mem_lowerDist_not_mem_omission P.hS hxD (f _).2 hnot_om1)
        · rw [hrelab_notS _ _ x hx, hrelab_notS _ _ y hy]; exact L.2 hxy
    let L' : LinExt α := ⟨(relab σ₂ σ₁).trans L.1, hmono⟩
    have hord' : ordOf4 f L' = σ₂ := (ordOf4_spec f L' σ₂).2 fun k m hkm => by
      change L.1 (relab σ₂ σ₁ (f (σ₂ k)).1) < L.1 (relab σ₂ σ₁ (f (σ₂ m)).1)
      rw [hrelab_S, hrelab_S]; exact hord_mono k m hkm
    have hL' : leftModeOf P L' = u := by
      have hiff : ∀ (d : α) (k : Fin 4), d ∉ S →
          (L'.Before (f (σ₂ k)).1 d ↔ L.Before (f (σ₁ k)).1 d) := fun d k hd => by
        change L.1 (relab σ₂ σ₁ (f (σ₂ k)).1) < L.1 (relab σ₂ σ₁ d) ↔ _
        rw [hrelab_S, hrelab_notS _ _ d hd]; rfl
      rw [← hL]; unfold leftModeOf; rw [hord', hord]
      have hiff0 : (∃ d ∈ lowerDist S, L'.Before (f (σ₂ 0)).1 d) ↔
          (∃ d ∈ lowerDist S, L.Before (f (σ₁ 0)).1 d) :=
        exists_congr fun d => and_congr_right fun hd => hiff d 0 (mem_lowerDist.1 hd).1
      have hiff1 : (∃ d ∈ lowerDist S, L'.Before (f (σ₂ 1)).1 d) ↔
          (∃ d ∈ lowerDist S, L.Before (f (σ₁ 1)).1 d) :=
        exists_congr fun d => and_congr_right fun hd => hiff d 1 (mem_lowerDist.1 hd).1
      by_cases hex0 : ∃ d ∈ lowerDist S, L.Before (f (σ₁ 0)).1 d
      · have hex0' := hiff0.2 hex0
        simp only [hex0, hex0', ↓reduceIte]
        have hu_ge1 : 1 ≤ u.2 := by
          rw [← hL]; unfold leftModeOf; rw [hord]; simp only [hex0, ↓reduceIte]
          split_ifs <;> simp
        have hu_in : u.1 < (groups (getMatch P.aIdx.val)).length := by
          rcases (mem_localModes_iff P.aIdx u).1 hu with h99 | ⟨hlt, _, _⟩
          · rw [h99] at hu_ge1; omega
          · exact hlt
        have hgr0 : grpOf P.aIdx (σ₂ 0) = grpOf P.aIdx (σ₁ 0) := by
          have h1' : grpOf P.aIdx (σ₁ 0) = u.1 := by
            rw [← hL]; unfold leftModeOf; rw [hord]; simp only [hex0, ↓reduceIte]
            split_ifs <;> rfl
          have hacc20 := hacc2.1; unfold acceptsLocal permToList at hacc20
          rw [List.all_eq_true] at hacc20
          have hm : (σ₂ 0).val ∈ ([(σ₂ 0).val, (σ₂ 1).val, (σ₂ 2).val, (σ₂ 3).val].take u.2) := by
            rcases u with ⟨u1, u2⟩; dsimp at hu_ge1 hu2 ⊢; interval_cases u2 <;> simp
          have hmem2 := List.contains_iff_mem.1 (hacc20 _ hm)
          rw [h1', ← (grpOf_spec P.aIdx (σ₂ 0)).2.2 u.1 hu_in hmem2]
        simp only [hgr0, hiff1]
      · have hex0' : ¬ ∃ d ∈ lowerDist S, L'.Before (f (σ₂ 0)).1 d := fun h => hex0 (hiff0.1 h)
        simp [hex0, hex0']
    have hR' : rightModeOf P L' = v := by
      have hiff : ∀ (u' : α) (k : Fin 4), u' ∉ S →
          (L'.Before u' (f (σ₂ k)).1 ↔ L.Before u' (f (σ₁ k)).1) := fun u' k hu' => by
        change L.1 (relab σ₂ σ₁ u') < L.1 (relab σ₂ σ₁ (f (σ₂ k)).1) ↔ _
        rw [hrelab_S, hrelab_notS _ _ u' hu']; rfl
      rw [← hR]; unfold rightModeOf; rw [hord', hord]
      have hiff3 : (∃ u' ∈ upperDist S, L'.Before u' (f (σ₂ 3)).1) ↔
          (∃ u' ∈ upperDist S, L.Before u' (f (σ₁ 3)).1) :=
        exists_congr fun u' => and_congr_right fun hu' => hiff u' 3 (mem_upperDist.1 hu').1
      have hiff2 : (∃ u' ∈ upperDist S, L'.Before u' (f (σ₂ 2)).1) ↔
          (∃ u' ∈ upperDist S, L.Before u' (f (σ₁ 2)).1) :=
        exists_congr fun u' => and_congr_right fun hu' => hiff u' 2 (mem_upperDist.1 hu').1
      by_cases hex3 : ∃ u' ∈ upperDist S, L.Before u' (f (σ₁ 3)).1
      · have hex3' := hiff3.2 hex3
        simp only [hex3, hex3', ↓reduceIte]
        have hv_ge1 : 1 ≤ v.2 := by
          rw [← hR]; unfold rightModeOf; rw [hord]; simp only [hex3, ↓reduceIte]
          split_ifs <;> simp
        have hv_in : v.1 < (groups (getMatch P.bIdx.val)).length := by
          rcases (mem_localModes_iff P.bIdx v).1 hv with h99 | ⟨hlt, _, _⟩
          · rw [h99] at hv_ge1; omega
          · exact hlt
        have hgr3 : grpOf P.bIdx (σ₂ 3) = grpOf P.bIdx (σ₁ 3) := by
          have h1' : grpOf P.bIdx (σ₁ 3) = v.1 := by
            rw [← hR]; unfold rightModeOf; rw [hord]; simp only [hex3, ↓reduceIte]
            split_ifs <;> rfl
          have hacc23 := hacc2.2; unfold acceptsLocal permToList at hacc23
          rw [List.all_eq_true] at hacc23
          have hm : (σ₂ 3).val ∈
              ([(σ₂ 0).val, (σ₂ 1).val, (σ₂ 2).val, (σ₂ 3).val].reverse.take v.2) := by
            rcases v with ⟨v1, v2⟩; dsimp at hv_ge1 hv2 ⊢; interval_cases v2 <;> simp
          have hmem2 := List.contains_iff_mem.1 (hacc23 _ hm)
          rw [h1', ← (grpOf_spec P.bIdx (σ₂ 3)).2.2 v.1 hv_in hmem2]
        simp only [hgr3, hiff2]
      · have hex3' : ¬ ∃ u' ∈ upperDist S, L'.Before u' (f (σ₂ 3)).1 := fun h => hex3 (hiff3.1 h)
        simp [hex3, hex3']
    exact ⟨L', rfl, hord', hL', hR'⟩
  refine Nat.card_congr
    { toFun := fun ⟨L, hord, hL, hR⟩ =>
        let h := hmap π₁ π₂ h1 h2 L hord hL hR
        ⟨h.choose, h.choose_spec.2⟩
      invFun := fun ⟨L, hord, hL, hR⟩ =>
        let h := hmap π₂ π₁ h2 h1 L hord hL hR
        ⟨h.choose, h.choose_spec.2⟩
      left_inv := fun ⟨L, hord, hL, hR⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        dsimp only
        have hA := (hmap π₁ π₂ h1 h2 L hord hL hR).choose_spec.1
        have hB := (hmap π₂ π₁ h2 h1 _ (hmap π₁ π₂ h1 h2 L hord hL hR).choose_spec.2.1
          (hmap π₁ π₂ h1 h2 L hord hL hR).choose_spec.2.2.1
          (hmap π₁ π₂ h1 h2 L hord hL hR).choose_spec.2.2.2).choose_spec.1
        rw [hB, Equiv.trans_apply, hA, Equiv.trans_apply]
        congr 1; by_cases hx : x ∈ S <;> simp [relab, hx]
      right_inv := fun ⟨L, hord, hL, hR⟩ => by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro x
        dsimp only
        have hA := (hmap π₂ π₁ h2 h1 L hord hL hR).choose_spec.1
        have hB := (hmap π₁ π₂ h1 h2 _ (hmap π₂ π₁ h2 h1 L hord hL hR).choose_spec.2.1
          (hmap π₂ π₁ h2 h1 L hord hL hR).choose_spec.2.2.1
          (hmap π₂ π₁ h2 h1 L hord hL hR).choose_spec.2.2.2).choose_spec.1
        rw [hB, Equiv.trans_apply, hA, Equiv.trans_apply]
        congr 1; by_cases hx : x ∈ S <;> simp [relab, hx] }

/-- Per-permutation volume of positional cell `(u, v)`. -/
private noncomputable def cellVol {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (u v : LocalMode) : ℝ := by
  classical
  exact if h : ∃ π : Equiv.Perm (Fin 4),
      acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
      acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true then
    (Nat.card {L : LinExt α // ordOf4 f L = h.choose ∧ leftModeOf P L = u ∧
      rightModeOf P L = v} : ℝ)
  else 0

private lemma cellVol_nonneg {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (u v : LocalMode) : 0 ≤ cellVol P u v := by
  classical unfold cellVol; split_ifs; exact Nat.cast_nonneg _; exact le_rfl

private lemma cellVol_eq_card {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    {u v : LocalMode} {π : Equiv.Perm (Fin 4)}
    (hu : u ∈ localModes (groups (getMatch P.aIdx.val)))
    (hv : v ∈ localModes (groups (getMatch P.bIdx.val)))
    (hacc : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
            acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true) :
    cellVol P u v =
      (Nat.card {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = u ∧
        rightModeOf P L = v} : ℝ) := by
  classical
  have hex : ∃ σ : Equiv.Perm (Fin 4),
      acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList σ) = true ∧
      acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList σ).reverse = true := ⟨π, hacc⟩
  unfold cellVol; simp only [hex, ↓reduceDIte]
  exact_mod_cast cell_perm_card_eq P hu hv hex.choose_spec hacc

/-- Dual profile on `αᵒᵈ` swaps lower and upper matchings while keeping the exact same `Fin 4`
indices and reversing each permutation. -/
private noncomputable def dualProfile4 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) :
    let S' := S.map OrderDual.toDual.toEmbedding
    let f' : Fin 4 ≃ S' :=
      { toFun := fun k => ⟨OrderDual.toDual (f k).1, Finset.mem_map.2 ⟨_, (f k).2, rfl⟩⟩
        invFun := fun x => f.symm ⟨OrderDual.ofDual x.1, by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 x.2; exact by cases hyx; exact hy⟩
        left_inv := fun k => by simp
        right_inv := fun x => by
          apply Subtype.ext; dsimp only; rw [Equiv.apply_symm_apply]
          exact OrderDual.toDual_ofDual x.1 }
    DisjProfile4 S' f' := by
  classical
  intro S' f'
  have hom : ∀ x : α, omissionSet S' (OrderDual.toDual x) =
      (omissionSet S x).map OrderDual.toDual.toEmbedding := by
    intro x; ext t'
    simp only [S', mem_omissionSet, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨⟨t, ht, hEq⟩, h1, h2⟩
      cases hEq
      exact ⟨t, ⟨ht, h2, h1⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h1, h2⟩, hEq⟩
      cases hEq
      exact ⟨⟨t, ht, rfl⟩, h2, h1⟩
  have hld : ∀ x : αᵒᵈ, x ∈ lowerDist S' ↔ OrderDual.ofDual x ∈ upperDist S := by
    intro x; simp only [S', mem_lowerDist, mem_upperDist, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩
    · rintro ⟨hnot, t, ht, hlt⟩
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩
  have hud : ∀ x : αᵒᵈ, x ∈ upperDist S' ↔ OrderDual.ofDual x ∈ lowerDist S := by
    intro x; simp only [S', mem_upperDist, mem_lowerDist, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩
      exact ⟨fun hm => hnot ⟨OrderDual.ofDual x, hm, rfl⟩, t, ht, hlt⟩
    · rintro ⟨hnot, t, ht, hlt⟩
      exact ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
        OrderDual.toDual t, ⟨t, ht, rfl⟩, hlt⟩
  have hdisj' : HasDisjointOmissions S' := by
    refine ⟨fun d₁ hd₁ d₂ hd₂ hne => ?_, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
    · have h1 := hom (OrderDual.ofDual d₁); rw [OrderDual.toDual_ofDual] at h1
      have h2 := hom (OrderDual.ofDual d₂); rw [OrderDual.toDual_ofDual] at h2
      rw [h1, h2] at hne ⊢
      exact (Finset.disjoint_map _).2 (P.hdisj.2 _ ((hld _).1 hd₁) _ ((hld _).1 hd₂)
        (fun h => hne (by rw [h])))
    · have h1 := hom (OrderDual.ofDual u₁); rw [OrderDual.toDual_ofDual] at h1
      have h2 := hom (OrderDual.ofDual u₂); rw [OrderDual.toDual_ofDual] at h2
      rw [h1, h2] at hne ⊢
      exact (Finset.disjoint_map _).2 (P.hdisj.1 _ ((hud _).1 hu₁) _ ((hud _).1 hu₂)
        (fun h => hne (by rw [h])))
  refine ⟨isDesignatedAntichain_dual P.hS, hdisj', hasSideCaps_dual P.hcaps, P.bIdx, P.aIdx, ?_, ?_⟩
  · intro a b hab
    rw [P.hR_pair a b hab]
    constructor
    · rintro ⟨u, huU, huEq⟩
      refine ⟨OrderDual.toDual u, (hld _).2 huU, ?_⟩
      rw [hom u, huEq]; ext z; simp [f']
    · rintro ⟨d', hd', hdEq⟩
      refine ⟨OrderDual.ofDual d', (hld _).1 hd', ?_⟩
      have h1 := hom (OrderDual.ofDual d'); rw [OrderDual.toDual_ofDual] at h1
      rw [h1] at hdEq; ext z
      have hiff := Finset.ext_iff.1 hdEq (OrderDual.toDual z)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton,
        f'] at hiff
      simpa using hiff
  · intro a b hab
    rw [P.hL_pair a b hab]
    constructor
    · rintro ⟨d, hdD, hdEq⟩
      refine ⟨OrderDual.toDual d, (hud _).2 hdD, ?_⟩
      rw [hom d, hdEq]; ext z; simp [f']
    · rintro ⟨u', hu', huEq⟩
      refine ⟨OrderDual.ofDual u', (hud _).1 hu', ?_⟩
      have h1 := hom (OrderDual.ofDual u'); rw [OrderDual.toDual_ofDual] at h1
      rw [h1] at huEq; ext z
      have hiff := Finset.ext_iff.1 huEq (OrderDual.toDual z)
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert, Finset.mem_singleton,
        f'] at hiff
      simpa using hiff

private lemma cellVol_dual_eq {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (u v : LocalMode) (hu : u ∈ localModes (groups (getMatch P.aIdx.val)))
    (hv : v ∈ localModes (groups (getMatch P.bIdx.val))) :
    cellVol (dualProfile4 P) v u = cellVol P u v := by
  classical
  let S' := S.map OrderDual.toDual.toEmbedding
  let f' : Fin 4 ≃ S' :=
    { toFun := fun k => ⟨OrderDual.toDual (f k).1, Finset.mem_map.2 ⟨_, (f k).2, rfl⟩⟩
      invFun := fun x => f.symm ⟨OrderDual.ofDual x.1, by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 x.2; exact by cases hyx; exact hy⟩
      left_inv := fun k => by simp
      right_inv := fun x => by
        apply Subtype.ext; dsimp only; rw [Equiv.apply_symm_apply]
        exact OrderDual.toDual_ofDual x.1 }
  let P' := dualProfile4 P
  have hrev_list : ∀ π : Equiv.Perm (Fin 4),
      permToList (Fin.revPerm.trans π) = (permToList π).reverse := fun π => by
    simp [permToList, Fin.revPerm, Fin.rev]
  have hord_dual : ∀ L : LinExt α, ordOf4 f' (linExtDualEquiv L) =
    Fin.revPerm.trans (ordOf4 f L) := by
    intro L
    refine (ordOf4_spec f' (linExtDualEquiv L) _).2 fun k m hkm => ?_
    have hbef : ∀ x y : α, (linExtDualEquiv L).Before (OrderDual.toDual y) (OrderDual.toDual x) ↔
        L.Before x y := fun x y => by
      change Fin.rev (L.1 y) < Fin.rev (L.1 x) ↔ L.1 x < L.1 y; exact Fin.rev_lt_rev
    exact (hbef (f (ordOf4 f L m.rev)).1 (f (ordOf4 f L k.rev)).1).2
      ((ordOf4_spec f L (ordOf4 f L)).1 rfl m.rev k.rev (Fin.rev_lt_rev.2 hkm))
  have hld : ∀ x : αᵒᵈ, x ∈ lowerDist S' ↔ OrderDual.ofDual x ∈ upperDist S := by
    intro x; simp only [S', mem_lowerDist, mem_upperDist, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩ => ⟨fun hm => hnot ⟨_, hm, rfl⟩, t, ht, hlt⟩,
           fun ⟨hnot, t, ht, hlt⟩ => ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
             _, ⟨t, ht, rfl⟩, hlt⟩⟩
  have hud : ∀ x : αᵒᵈ, x ∈ upperDist S' ↔ OrderDual.ofDual x ∈ lowerDist S := by
    intro x; simp only [S', mem_upperDist, mem_lowerDist, Finset.mem_map, Equiv.coe_toEmbedding]
    exact ⟨fun ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩ => ⟨fun hm => hnot ⟨_, hm, rfl⟩, t, ht, hlt⟩,
           fun ⟨hnot, t, ht, hlt⟩ => ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
             _, ⟨t, ht, rfl⟩, hlt⟩⟩
  have hLR_dual : ∀ L : LinExt α,
      leftModeOf P' (linExtDualEquiv L) = rightModeOf P L ∧
      rightModeOf P' (linExtDualEquiv L) = leftModeOf P L := by
    intro L
    have hbef_dual : ∀ x y : α,
      (linExtDualEquiv L).Before (OrderDual.toDual y) (OrderDual.toDual x) ↔
        L.Before x y := fun x y => by
      change Fin.rev (L.1 y) < Fin.rev (L.1 x) ↔ L.1 x < L.1 y; exact Fin.rev_lt_rev
    constructor
    · unfold leftModeOf rightModeOf
      rw [hord_dual L]
      have h0 : (Fin.revPerm.trans (ordOf4 f L)) 0 = ordOf4 f L 3 := rfl
      have h1 : (Fin.revPerm.trans (ordOf4 f L)) 1 = ordOf4 f L 2 := rfl
      have hex0 : (∃ d ∈ lowerDist S', (linExtDualEquiv L).Before (f' (ordOf4 f L 3)).1 d) ↔
          (∃ u ∈ upperDist S, L.Before u (f (ordOf4 f L 3)).1) := by
        constructor
        · rintro ⟨d, hd, hlt⟩
          exact ⟨OrderDual.ofDual d, (hld d).1 hd, (hbef_dual _ _).1 (by simpa [f'] using hlt)⟩
        · rintro ⟨u, hu, hlt⟩
          exact ⟨OrderDual.toDual u, (hld _).2 hu, (hbef_dual _ _).2 hlt⟩
      have hex1 : (∃ d ∈ lowerDist S', (linExtDualEquiv L).Before (f' (ordOf4 f L 2)).1 d) ↔
          (∃ u ∈ upperDist S, L.Before u (f (ordOf4 f L 2)).1) := by
        constructor
        · rintro ⟨d, hd, hlt⟩
          exact ⟨OrderDual.ofDual d, (hld d).1 hd, (hbef_dual _ _).1 (by simpa [f'] using hlt)⟩
        · rintro ⟨u, hu, hlt⟩
          exact ⟨OrderDual.toDual u, (hld _).2 hu, (hbef_dual _ _).2 hlt⟩
      change (if ∃ d ∈ lowerDist S', (linExtDualEquiv L).Before (f' (ordOf4 f L 3)).1 d then
        if ∃ d ∈ lowerDist S', (linExtDualEquiv L).Before (f' (ordOf4 f L 2)).1 d then
          (grpOf P.bIdx (ordOf4 f L 3), 2) else (grpOf P.bIdx (ordOf4 f L 3), 1) else (99, 0)) =
        (if ∃ u ∈ upperDist S, L.Before u (f (ordOf4 f L 3)).1 then
          if ∃ u ∈ upperDist S, L.Before u (f (ordOf4 f L 2)).1 then
            (grpOf P.bIdx (ordOf4 f L 3), 2) else (grpOf P.bIdx (ordOf4 f L 3), 1) else (99, 0))
      simp only [hex0, hex1]
    · unfold rightModeOf leftModeOf
      rw [hord_dual L]
      have hex3 : (∃ u ∈ upperDist S', (linExtDualEquiv L).Before u (f' (ordOf4 f L 0)).1) ↔
          (∃ d ∈ lowerDist S, L.Before (f (ordOf4 f L 0)).1 d) := by
        constructor
        · rintro ⟨u, hu, hlt⟩
          exact ⟨OrderDual.ofDual u, (hud u).1 hu, (hbef_dual _ _).1 (by simpa [f'] using hlt)⟩
        · rintro ⟨d, hd, hlt⟩
          exact ⟨OrderDual.toDual d, (hud _).2 hd, (hbef_dual _ _).2 hlt⟩
      have hex2 : (∃ u ∈ upperDist S', (linExtDualEquiv L).Before u (f' (ordOf4 f L 1)).1) ↔
          (∃ d ∈ lowerDist S, L.Before (f (ordOf4 f L 1)).1 d) := by
        constructor
        · rintro ⟨u, hu, hlt⟩
          exact ⟨OrderDual.ofDual u, (hud u).1 hu, (hbef_dual _ _).1 (by simpa [f'] using hlt)⟩
        · rintro ⟨d, hd, hlt⟩
          exact ⟨OrderDual.toDual d, (hud _).2 hd, (hbef_dual _ _).2 hlt⟩
      change (if ∃ u ∈ upperDist S', (linExtDualEquiv L).Before u (f' (ordOf4 f L 0)).1 then
        if ∃ u ∈ upperDist S', (linExtDualEquiv L).Before u (f' (ordOf4 f L 1)).1 then
          (grpOf P.aIdx (ordOf4 f L 0), 2) else (grpOf P.aIdx (ordOf4 f L 0), 1) else (99, 0)) =
        (if ∃ d ∈ lowerDist S, L.Before (f (ordOf4 f L 0)).1 d then
          if ∃ d ∈ lowerDist S, L.Before (f (ordOf4 f L 1)).1 d then
            (grpOf P.aIdx (ordOf4 f L 0), 2) else (grpOf P.aIdx (ordOf4 f L 0), 1) else (99, 0))
      simp only [hex3, hex2]
  by_cases hex : ∃ π : Equiv.Perm (Fin 4),
      acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
      acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true
  · obtain ⟨π, hacc⟩ := hex
    let π' := Fin.revPerm.trans π
    have hacc' : acceptsLocal (groups (getMatch P'.aIdx.val)) v (permToList π') = true ∧
        acceptsLocal (groups (getMatch P'.bIdx.val)) u (permToList π').reverse = true := by
      change acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π') = true ∧
        acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π').reverse = true
      rw [hrev_list π, List.reverse_reverse]; exact ⟨hacc.2, hacc.1⟩
    rw [cellVol_eq_card P' hv hu hacc', cellVol_eq_card P hu hv hacc]
    have hbi : Nat.card {L : LinExt αᵒᵈ // ordOf4 f' L = π' ∧ leftModeOf P' L = v ∧
      rightModeOf P' L = u} =
        Nat.card {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = u ∧ rightModeOf P L = v} :=
      (Nat.card_congr
        { toFun := fun ⟨L, ho, hL, hR⟩ =>
            ⟨linExtDualEquiv L, by rw [hord_dual, ho], (hLR_dual L).1.trans hR,
              (hLR_dual L).2.trans hL⟩
          invFun := fun ⟨L', ho', hL', hR'⟩ =>
            let L := linExtDualEquiv.symm L'
            have hEq : linExtDualEquiv L = L' := linExtDualEquiv.apply_symm_apply L'
            ⟨L, by
              have h1 := hord_dual L; rw [hEq, ho'] at h1
              apply Equiv.ext; intro k
              have h2 := congrArg (fun σ : Equiv.Perm (Fin 4) => σ k.rev) h1
              simpa [π', Fin.revPerm, Fin.rev_rev] using h2.symm,
             by have h2 := (hLR_dual L).2; rw [hEq, hR'] at h2; exact h2.symm,
             by have h1 := (hLR_dual L).1; rw [hEq, hL'] at h1; exact h1.symm⟩
          left_inv := fun ⟨L, _, _, _⟩ => Subtype.ext (linExtDualEquiv.symm_apply_apply L)
          right_inv :=
            fun ⟨L', _, _, _⟩ => Subtype.ext (linExtDualEquiv.apply_symm_apply L') }).symm
    exact_mod_cast hbi
  · have hex' : ¬ ∃ π' : Equiv.Perm (Fin 4),
        acceptsLocal (groups (getMatch P'.aIdx.val)) v (permToList π') = true ∧
        acceptsLocal (groups (getMatch P'.bIdx.val)) u (permToList π').reverse = true := by
      rintro ⟨π', h1, h2⟩
      refine hex ⟨Fin.revPerm.trans π', ?_, ?_⟩
      · rw [hrev_list π']; exact h2
      · rw [hrev_list π', List.reverse_reverse]; exact h1
    dsimp only [P'] at hex'
    unfold cellVol; simp only [hex', hex, ↓reduceDIte]

end PositionalCells

/-! ### Section 3: Synthetic Slot Posets and Rank-1 / Rank-2 Cut Soundness -/

section SyntheticSlotCuts

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- 3-slot base poset `(s₁, s₂, s₃)` for rank-1 cuts (`h ≤ 2`): all `D < s₁`, `U \ ER_coh > s₃`,
`ER_coh > s_{3 - h}`, and `D < U` (always acyclic by `not_le_of_mem_upperDist_lowerDist`). -/
private structure DisjSlot3Base (S : Finset α) (hS : IsDesignatedAntichain S)
    (ER_coh : Finset α) (hER_sub : ER_coh ⊆ upperDist S)
    (hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh)
    (h : Nat) where
  val : Fin 3 ⊕ {x : α // x ∉ S}

private def disjSlot3Lt {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat}
    (a b : DisjSlot3Base S hS ER_coh hER_sub hER_down h) : Prop :=
  match a.val, b.val with
  | .inl i, .inl j => i < j
  | .inr x, .inl _ => x.1 ∈ lowerDist S
  | .inl i, .inr y => y.1 ∈ upperDist S ∧ (y.1 ∈ ER_coh → i.val ≤ 2 - h)
  | .inr x, .inr y => x.1 < y.1 ∨ (x.1 ∈ lowerDist S ∧ y.1 ∈ upperDist S)

omit [DecidableEq α] in
private lemma disjSlot3Lt_irrefl {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat}
    (a : DisjSlot3Base S hS ER_coh hER_sub hER_down h) : ¬ disjSlot3Lt a a := by
  rcases a with ⟨i | x⟩
  · exact lt_irrefl i
  · rintro (hlt | ⟨hD, hU⟩)
    · exact lt_irrefl x.1 hlt
    · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hD hU

omit [DecidableEq α] in
private lemma disjSlot3Lt_trans {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat}
    {a b c : DisjSlot3Base S hS ER_coh hER_sub hER_down h}
    (hab : disjSlot3Lt a b) (hbc : disjSlot3Lt b c) : disjSlot3Lt a c := by
  rcases a with ⟨ia | xa⟩ <;> rcases b with ⟨ib | xb⟩ <;> rcases c with ⟨ic | xc⟩
  · exact lt_trans hab hbc
  · exact ⟨hbc.1, fun hc => le_trans (Nat.le_of_lt hab) (hbc.2 hc)⟩
  · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hbc hab.1)
  · rcases hbc with hlt | ⟨hD, _⟩
    · have hU : xc.1 ∈ upperDist S := by
        obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hab.1
        exact mem_upperDist.2 ⟨xc.2, t, ht, lt_trans htx hlt⟩
      exact ⟨hU, fun hc => hab.2 (hER_down xb.1 xc.1 hab.1 hc hlt)⟩
    · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hD hab.1)
  · exact hab
  · exact Or.inr ⟨hab, hbc.1⟩
  · rcases hab with hlt | ⟨hD, _⟩
    · obtain ⟨_, t, ht, hxt⟩ := mem_lowerDist.1 hbc
      exact mem_lowerDist.2 ⟨xa.2, t, ht, lt_trans hlt hxt⟩
    · exact hD
  · rcases hab with h1 | ⟨hD1, hU1⟩ <;> rcases hbc with h2 | ⟨hD2, hU2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inr ⟨by
        obtain ⟨_, t, ht, hbt⟩ := mem_lowerDist.1 hD2
        exact mem_lowerDist.2 ⟨xa.2, t, ht, lt_trans h1 hbt⟩, hU2⟩
    · exact Or.inr ⟨hD1, by
        obtain ⟨_, t, ht, htb⟩ := mem_upperDist.1 hU1
        exact mem_upperDist.2 ⟨xc.2, t, ht, lt_trans htb h2⟩⟩
    · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hD2 hU1)

private instance instPartialOrderDisjSlot3 {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat} :
    PartialOrder (DisjSlot3Base S hS ER_coh hER_sub hER_down h) where
  le a b := a = b ∨ disjSlot3Lt a b
  lt a b := disjSlot3Lt a b
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1; exact hbc
    rcases hbc with rfl | h2; exact Or.inr h1
    exact Or.inr (disjSlot3Lt_trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1; rfl
    rcases hba with rfl | h2; rfl
    exact False.elim (disjSlot3Lt_irrefl a (disjSlot3Lt_trans h1 h2))
  lt_iff_le_not_ge a b := by
    refine ⟨fun h => ⟨Or.inr h, fun hba => ?_⟩, fun ⟨hab, hnba⟩ => ?_⟩
    · rcases hba with rfl | h2
      · exact disjSlot3Lt_irrefl _ h
      · exact disjSlot3Lt_irrefl _ (disjSlot3Lt_trans h h2)
    · rcases hab with rfl | h1
      · exact False.elim (hnba (Or.inl rfl))
      · exact h1

private instance instFintypeDisjSlot3 {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat} :
    Fintype (DisjSlot3Base S hS ER_coh hER_sub hER_down h) :=
  Fintype.ofEquiv (Fin 3 ⊕ {x : α // x ∉ S})
    { toFun := DisjSlot3Base.mk, invFun := DisjSlot3Base.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- 2-slot base poset `(s₂, s₃)` for rank-2 cuts (`h ≤ 1`): all `D < s₂`, `U \ ER_coh > s₃`,
`ER_coh > s_{3 - h}`, and `D < U`. -/
private structure DisjSlot2Base (S : Finset α) (hS : IsDesignatedAntichain S)
    (ER_coh : Finset α) (hER_sub : ER_coh ⊆ upperDist S)
    (hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh)
    (h : Nat) where
  val : Fin 2 ⊕ {x : α // x ∉ S}

private def disjSlot2Lt {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat}
    (a b : DisjSlot2Base S hS ER_coh hER_sub hER_down h) : Prop :=
  match a.val, b.val with
  | .inl i, .inl j => i < j
  | .inr x, .inl _ => x.1 ∈ lowerDist S
  | .inl i, .inr y => y.1 ∈ upperDist S ∧ (y.1 ∈ ER_coh → i.val ≤ 1 - h)
  | .inr x, .inr y => x.1 < y.1 ∨ (x.1 ∈ lowerDist S ∧ y.1 ∈ upperDist S)

omit [DecidableEq α] in
private lemma disjSlot2Lt_irrefl {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat}
    (a : DisjSlot2Base S hS ER_coh hER_sub hER_down h) : ¬ disjSlot2Lt a a := by
  rcases a with ⟨i | x⟩
  · exact lt_irrefl i
  · rintro (hlt | ⟨hD, hU⟩)
    · exact lt_irrefl x.1 hlt
    · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hD hU

omit [DecidableEq α] in
private lemma disjSlot2Lt_trans {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat}
    {a b c : DisjSlot2Base S hS ER_coh hER_sub hER_down h}
    (hab : disjSlot2Lt a b) (hbc : disjSlot2Lt b c) : disjSlot2Lt a c := by
  rcases a with ⟨ia | xa⟩ <;> rcases b with ⟨ib | xb⟩ <;> rcases c with ⟨ic | xc⟩
  · exact lt_trans hab hbc
  · exact ⟨hbc.1, fun hc => le_trans (Nat.le_of_lt hab) (hbc.2 hc)⟩
  · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hbc hab.1)
  · rcases hbc with hlt | ⟨hD, _⟩
    · have hU : xc.1 ∈ upperDist S := by
        obtain ⟨_, t, ht, htx⟩ := mem_upperDist.1 hab.1
        exact mem_upperDist.2 ⟨xc.2, t, ht, lt_trans htx hlt⟩
      exact ⟨hU, fun hc => hab.2 (hER_down xb.1 xc.1 hab.1 hc hlt)⟩
    · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hD hab.1)
  · exact hab
  · exact Or.inr ⟨hab, hbc.1⟩
  · rcases hab with hlt | ⟨hD, _⟩
    · obtain ⟨_, t, ht, hxt⟩ := mem_lowerDist.1 hbc
      exact mem_lowerDist.2 ⟨xa.2, t, ht, lt_trans hlt hxt⟩
    · exact hD
  · rcases hab with h1 | ⟨hD1, hU1⟩ <;> rcases hbc with h2 | ⟨hD2, hU2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inr ⟨by
        obtain ⟨_, t, ht, hbt⟩ := mem_lowerDist.1 hD2
        exact mem_lowerDist.2 ⟨xa.2, t, ht, lt_trans h1 hbt⟩, hU2⟩
    · exact Or.inr ⟨hD1, by
        obtain ⟨_, t, ht, htb⟩ := mem_upperDist.1 hU1
        exact mem_upperDist.2 ⟨xc.2, t, ht, lt_trans htb h2⟩⟩
    · exact False.elim (Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hS) hD2 hU1)

private instance instPartialOrderDisjSlot2 {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat} :
    PartialOrder (DisjSlot2Base S hS ER_coh hER_sub hER_down h) where
  le a b := a = b ∨ disjSlot2Lt a b
  lt a b := disjSlot2Lt a b
  le_refl a := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | h1; exact hbc
    rcases hbc with rfl | h2; exact Or.inr h1
    exact Or.inr (disjSlot2Lt_trans h1 h2)
  le_antisymm a b hab hba := by
    rcases hab with rfl | h1; rfl
    rcases hba with rfl | h2; rfl
    exact False.elim (disjSlot2Lt_irrefl a (disjSlot2Lt_trans h1 h2))
  lt_iff_le_not_ge a b := by
    refine ⟨fun h => ⟨Or.inr h, fun hba => ?_⟩, fun ⟨hab, hnba⟩ => ?_⟩
    · rcases hba with rfl | h2
      · exact disjSlot2Lt_irrefl _ h
      · exact disjSlot2Lt_irrefl _ (disjSlot2Lt_trans h h2)
    · rcases hab with rfl | h1
      · exact False.elim (hnba (Or.inl rfl))
      · exact h1

private instance instFintypeDisjSlot2 {S : Finset α} {hS : IsDesignatedAntichain S}
    {ER_coh : Finset α} {hER_sub : ER_coh ⊆ upperDist S}
    {hER_down : ∀ y z, y ∈ upperDist S → z ∈ ER_coh → y < z → y ∈ ER_coh} {h : Nat} :
    Fintype (DisjSlot2Base S hS ER_coh hER_sub hER_down h) :=
  Fintype.ofEquiv (Fin 2 ⊕ {x : α // x ∉ S})
    { toFun := DisjSlot2Base.mk, invFun := DisjSlot2Base.val,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Helper: every right mode `(l, e)` in `localModes` has a feasible permutation with left mode
`(99, 0)` (depth-0 baseline). -/
private lemma exists_perm_of_depth0_left (aIdx bIdx : Fin 10) (v : LocalMode)
    (hv : v ∈ localModes (groups (getMatch bIdx.val))) :
    ∃ π : Equiv.Perm (Fin 4),
      acceptsLocal (groups (getMatch aIdx.val)) (99, 0) (permToList π) = true ∧
      acceptsLocal (groups (getMatch bIdx.val)) v (permToList π).reverse = true := by
  have hall : ∀ bIdx' : Fin 10,
      ((localModes (groups (getMatch bIdx'.val))).all fun v' =>
        extOrders.any fun o => acceptsLocal (groups (getMatch bIdx'.val)) v' o.reverse) = true := by
    intro bIdx'; fin_cases bIdx' <;> decide
  have hex := (List.all_eq_true.1 (hall bIdx)) v hv
  obtain ⟨o, ho, hacc⟩ := List.any_eq_true.1 hex
  refine ⟨listToPerm o ho, by simp [acceptsLocal], ?_⟩
  rwa [permToList_listToPerm o ho]

/-- Helper: right-mode predicate `oppMode a depth v` matches `rowOf`'s `opp` condition. -/
private def oppMode (a depth : Nat) (v : LocalMode) : Bool :=
  v.2 == 0 || (v.1 == a && v.2 ≤ depth)

/-- Helper: matches the baseline sum over filtered `cellRows` indices with the sum over filtered
right `localModes` (kept opaque on `cells` so `whnf` never unfolds `cellRows`). -/
private lemma sum_baseIdx_eq_vs {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (cells : List ((LocalMode × LocalMode) × Nat × List Int))
    (hcell_nodup : (cells.map (·.1)).Nodup)
    (hmodes : ∀ i (hi : i < cells.length),
      cells[i].1.1 ∈ localModes (groups (getMatch P.aIdx.val)) ∧
      cells[i].1.2 ∈ localModes (groups (getMatch P.bIdx.val)))
    (hex_mem : ∀ v ∈ localModes (groups (getMatch P.bIdx.val)),
      ∃ n s, (((99, 0), v), n, s) ∈ cells) :
    (((localModes (groups (getMatch P.bIdx.val))).filter (oppMode ca cdepth)).map
        fun v => cellVol P (99, 0) v).sum =
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode ca cdepth uv.2 && uv.1.2 == 0 then cellVol P uv.1 uv.2 else 0).sum := by
  let vs := (localModes (groups (getMatch P.bIdx.val))).filter (oppMode ca cdepth)
  have hvs_nd : vs.Nodup := (localModes_nodup P.bIdx).filter _
  let baseIdx := (List.range cells.length).filter fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    oppMode ca cdepth uv.2 && uv.1.2 == 0
  have hgen : ∀ (l : List Nat) (p : Nat → Bool) (g : Nat → ℝ),
      (l.map fun i => if p i then g i else 0).sum = ((l.filter p).map g).sum := by
    intro l p g; induction l with
    | nil => simp
    | cons a tl ih => by_cases hpa : p a <;> simp [hpa, ih]
  rw [hgen]
  have hperm : (baseIdx.map fun i => (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2).Perm vs := by
    refine (List.perm_ext_iff_of_nodup ?_ hvs_nd).2 fun v => ?_
    · rw [List.nodup_map_iff_inj_on ((List.nodup_range).filter _)]
      intro i hi j hj hEq
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hi hj
      have hgi : cells[i]?.getD (((99, 0), (99, 0)), 0, []) = cells[i] := by
        simp [List.getElem?_eq_getElem hi.1]
      have hgj : cells[j]?.getD (((99, 0), (99, 0)), 0, []) = cells[j] := by
        simp [List.getElem?_eq_getElem hj.1]
      rw [hgi] at hi hEq; rw [hgj] at hj hEq
      have h10 : cells[i].1.1 = (99, 0) := by
        rcases (mem_localModes_iff P.aIdx cells[i].1.1).1 (hmodes i hi.1).1 with h | ⟨_, h1, _⟩
        · exact h
        · omega
      have h20 : cells[j].1.1 = (99, 0) := by
        rcases (mem_localModes_iff P.aIdx cells[j].1.1).1 (hmodes j hj.1).1 with h | ⟨_, h1, _⟩
        · exact h
        · omega
      have him : i < (cells.map (·.1)).length := by rw [List.length_map]; exact hi.1
      have hjm : j < (cells.map (·.1)).length := by rw [List.length_map]; exact hj.1
      have hpair : (cells.map (·.1))[i]'him = (cells.map (·.1))[j]'hjm := by
        simp only [List.getElem_map]; exact Prod.ext (h10.trans h20.symm) hEq
      exact congrArg (Fin.val : Fin (cells.map (·.1)).length → Nat)
        ((List.nodup_iff_injective_getElem.1 hcell_nodup) (a₁ := ⟨i, him⟩) (a₂ := ⟨j, hjm⟩) hpair)
    · simp only [List.mem_map, baseIdx, List.mem_filter, List.mem_range, Bool.and_eq_true,
        beq_iff_eq, vs]
      constructor
      · rintro ⟨i, ⟨hi, hopp, _⟩, rfl⟩
        have hgi : cells[i]?.getD (((99, 0), (99, 0)), 0, []) = cells[i] := by
          simp [List.getElem?_eq_getElem hi]
        rw [hgi] at hopp ⊢; exact ⟨(hmodes i hi).2, hopp⟩
      · rintro ⟨hv, hopp⟩
        obtain ⟨n, s, hc⟩ := hex_mem v hv
        obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.1 hc
        refine ⟨i, ⟨hi, ?_, ?_⟩, ?_⟩ <;> simp [List.getElem?_eq_getElem hi, hci, hopp]
  have hmap_eq : (baseIdx.map fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2) =
      (baseIdx.map fun i => (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2).map
        (fun v => cellVol P (99, 0) v) := by
    rw [List.map_map]; apply List.map_congr_left; intro i hi
    simp only [baseIdx, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hi
    have hgi : cells[i]?.getD (((99, 0), (99, 0)), 0, []) = cells[i] := by
      simp [List.getElem?_eq_getElem hi.1]
    rw [hgi] at hi ⊢
    rcases (mem_localModes_iff P.aIdx cells[i].1.1).1 (hmodes i hi.1).1 with h | ⟨_, h1, _⟩
    · dsimp only [Function.comp_def]; rw [hgi, h]
    · omega
  exact ((hperm.map _).sum_eq.symm).trans (by rw [← hmap_eq])

/-- Helper: upper cohort subset for a left-side cut `(ca, cdepth)`. -/
private noncomputable abbrev cutERCoh {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) : Finset α :=
  if cdepth = 0 then ∅ else cohortSetR P ca

private lemma cutERCoh_sub {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) : cutERCoh P ca cdepth ⊆ upperDist S := by
  dsimp only [cutERCoh]; split_ifs
  · exact Finset.empty_subset _
  · exact Finset.filter_subset _ _

private lemma cutERCoh_down {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) :
    ∀ y z, y ∈ upperDist S → z ∈ cutERCoh P ca cdepth → y < z → y ∈ cutERCoh P ca cdepth := by
  intro y z hy hz hyz; dsimp only [cutERCoh] at hz ⊢; split_ifs at hz ⊢
  · cases hz
  · exact cohortSetR_downward P ca hy hz hyz

private abbrev cutQ3 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) :=
  DisjSlot3Base S P.hS (cutERCoh P ca cdepth) (cutERCoh_sub P ca cdepth)
    (cutERCoh_down P ca cdepth) cdepth

private noncomputable abbrev cutLift3 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (E : Finset α) : Finset (cutQ3 P ca cdepth) :=
  @Finset.filter _ (fun q : cutQ3 P ca cdepth =>
    match q.val with | .inl _ => False | .inr y => y.1 ∈ E) (Classical.decPred _) Finset.univ

private lemma cutLift3_lt {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (E : Finset α) (hE : E ⊆ lowerDist S) :
    ∀ q ∈ cutLift3 P ca cdepth E, q < (⟨.inl 0⟩ : cutQ3 P ca cdepth) := by
  intro ⟨v⟩ hq
  simp only [cutLift3, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rcases v with _ | y
  · exact False.elim hq
  · exact hE hq

private abbrev cutSlot1Equiv {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (E : Finset (cutQ3 P ca cdepth))
    (hE : ∀ q ∈ E, q < (⟨.inl 0⟩ : cutQ3 P ca cdepth)) (π : Equiv.Perm (Fin 4)) :
    α ≃ AddSlot1 (cutQ3 P ca cdepth) ⟨.inl 0⟩ E hE :=
  { toFun := fun a =>
      if ha : a ∈ S then
        match (π.symm (f.symm ⟨a, ha⟩)).val with
        | 0 => ⟨none⟩
        | 1 => ⟨some ⟨.inl 0⟩⟩
        | 2 => ⟨some ⟨.inl 1⟩⟩
        | _ => ⟨some ⟨.inl 2⟩⟩
      else ⟨some ⟨.inr ⟨a, ha⟩⟩⟩
    invFun := fun q =>
      match q.val with
      | none => (f (π 0)).1
      | some ⟨.inl i⟩ => (f (π ⟨i.val + 1, by omega⟩)).1
      | some ⟨.inr y⟩ => y.1
    left_inv := fun a => by
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceDIte]
        generalize hk : π.symm (f.symm ⟨a, ha⟩) = k
        have ha_eq : (f (π k)).1 = a := by rw [← hk]; simp
        fin_cases k <;> simpa using ha_eq
      · simp [ha]
    right_inv := fun ⟨v⟩ => by
      rcases v with _ | ⟨i | ⟨y, hy⟩⟩
      · simp [(f (π 0)).2]
      · fin_cases i <;> simp [(f _).2]
      · simp [hy] }

private lemma cutSlot1_embed {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (hdepth_le2 : cdepth ≤ 2)
    (E : Finset α) (hE : E ⊆ lowerDist S) (u v : LocalMode)
    (π : Equiv.Perm (Fin 4)) (L : LinExt α)
    (hord : ordOf4 f L = π) (hL : leftModeOf P L = u) (hR : rightModeOf P L = v)
    (hu1 : u.2 ≤ 1) (hdisjE : u.2 = 1 → Disjoint E (cohortSetL P u.1))
    (hopp : oppMode ca cdepth v = true) :
    ∃ L' : LinExt (AddSlot1 (cutQ3 P ca cdepth) ⟨.inl 0⟩
        (cutLift3 P ca cdepth E) (cutLift3_lt P ca cdepth E hE)),
      L'.1 = ((cutSlot1Equiv P ca cdepth (cutLift3 P ca cdepth E)
          (cutLift3_lt P ca cdepth E hE) π).symm.trans L.1).trans
        (finCongr (Fintype.card_congr (cutSlot1Equiv P ca cdepth (cutLift3 P ca cdepth E)
          (cutLift3_lt P ca cdepth E hE) π))) := by
  have hLprops := leftModeOf_props P L
  have hRprops := rightModeOf_props P L
  simp only [hord, hL] at hLprops
  simp only [hord, hR] at hRprops
  have hord_mono := (ordOf4_spec f L π).1 hord
  let e := cutSlot1Equiv P ca cdepth (cutLift3 P ca cdepth E) (cutLift3_lt P ca cdepth E hE) π
  refine ⟨⟨(e.symm.trans L.1).trans (finCongr (Fintype.card_congr e)), ?_⟩, rfl⟩
  intro ⟨va⟩ ⟨vb⟩ hab
  change (L.1 (e.symm ⟨va⟩)).val < (L.1 (e.symm ⟨vb⟩)).val
  have hD_s1 : ∀ d ∈ lowerDist S, L.Before d (f (π 1)).1 := by
    intro d hd
    have h01 := hLprops.2.2.1 d hd (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu1 with hu0 | hu1'
    · have : L.Before d (f (π 0)).1 := by simpa [hu0] using h01
      exact L.before_trans this (hord_mono 0 1 (by decide))
    · simpa [hu1'] using h01
  have hs1_U : ∀ y ∈ upperDist S, L.Before (f (π 1)).1 y := by
    intro y hy; rw [← hord]; exact upperDist_after_slot1 P L hy
  rcases va with _ | ⟨ia | xa⟩ <;> rcases vb with _ | ⟨ib | xb⟩
  · exact False.elim hab
  · exact hord_mono 0 ⟨ib.val + 1, by omega⟩ (Fin.lt_def.2 (by dsimp; omega))
  · have hlt_s1 : (⟨.inl 0⟩ : cutQ3 P ca cdepth) < ⟨.inr xb⟩ := by
      rcases hab with hEq | hlt
      · cases hEq
      · exact hlt
    exact L.before_trans (hord_mono 0 1 (by decide)) (hs1_U xb.1 hlt_s1.1)
  · exfalso
    obtain ⟨⟨vd⟩, hdE, hle⟩ := hab
    simp only [cutLift3, Finset.mem_filter, Finset.mem_univ, true_and] at hdE
    rcases vd with _ | yd
    · exact hdE
    · rcases hle with hEq | hlt
      · cases hEq
      · exact Finset.disjoint_left.1 (disjoint_lowerDist_upperDist P.hS) (hE hdE) hlt.1
  · exact hord_mono ⟨ia.val + 1, by omega⟩ ⟨ib.val + 1, by omega⟩
      (Fin.lt_def.2 (by dsimp; exact Nat.add_lt_add_right hab 1))
  · have hyU : xb.1 ∈ upperDist S := hab.1
    by_cases hcoh : xb.1 ∈ cutERCoh P ca cdepth
    · have hile : ia.val ≤ 2 - cdepth := hab.2 hcoh
      have hv_le : v.2 ≤ cdepth := by
        unfold oppMode at hopp
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
        rcases hopp with hv0 | ⟨_, hle⟩; omega; exact hle
      have h1' : L.Before (f (π ⟨3 - v.2, by omega⟩)).1 xb.1 :=
        hRprops.2.2.1 xb.1 hyU (by omega)
      have hle_slot : ia.val + 1 ≤ 3 - v.2 := by omega
      rcases eq_or_lt_of_le hle_slot with hEq | hlt
      · have heq' : (⟨ia.val + 1, by omega⟩ : Fin 4) = ⟨3 - v.2, by omega⟩ := Fin.ext hEq
        change L.Before (f (π ⟨ia.val + 1, by omega⟩)).1 xb.1
        rwa [heq']
      · exact L.before_trans (hord_mono ⟨ia.val + 1, by omega⟩ ⟨3 - v.2, by omega⟩
          (Fin.lt_def.2 hlt)) h1'
    · have h3U : L.Before (f (π 3)).1 xb.1 := by
        by_contra hnot
        have hne : (f (π 3)).1 ≠ xb.1 := fun h => xb.2 (h ▸ (f (π 3)).2)
        have hbef : L.Before xb.1 (f (π 3)).1 := (L.before_or_before hne).resolve_left hnot
        have hmem_v : xb.1 ∈ cohortSetR P v.1 := hRprops.2.2.2 xb.1 hyU hbef
        have hvpos : 1 ≤ v.2 := by
          by_contra hv0; push Not at hv0
          have hv0' : v.2 = 0 := by omega
          have h3' := hRprops.2.2.1 xb.1 hyU (by omega)
          simp only [hv0', Nat.sub_zero] at h3'
          exact L.before_asymm hbef h3'
        unfold oppMode at hopp
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
        rcases hopp with hv0 | ⟨hva, hvd⟩
        · omega
        · have hdep_ne : cdepth ≠ 0 := by omega
          exact hcoh (by dsimp only [cutERCoh]; simp only [hdep_ne, ↓reduceIte]; rwa [← hva])
      have hle3 : ia.val + 1 ≤ 3 := by omega
      rcases eq_or_lt_of_le hle3 with hEq | hlt
      · have heq' : (⟨ia.val + 1, by omega⟩ : Fin 4) = 3 := Fin.ext hEq
        change L.Before (f (π ⟨ia.val + 1, by omega⟩)).1 xb.1
        rwa [heq']
      · exact L.before_trans (hord_mono ⟨ia.val + 1, by omega⟩ 3 (Fin.lt_def.2 hlt)) h3U
  · obtain ⟨⟨vd⟩, hdE, hle⟩ := hab
    simp only [cutLift3, Finset.mem_filter, Finset.mem_univ, true_and] at hdE
    rcases vd with _ | yd
    · exact False.elim hdE
    · have hxa_bef_yd : L.1 xa.1 ≤ L.1 yd.1 := by
        rcases hle with hEq | hlt
        · have : xa = yd := by cases hEq; rfl
          rw [this]
        · rcases hlt with hlt' | ⟨hD, hU⟩
          · exact (L.2 hlt').le
          · exact (L.before_trans (hD_s1 xa.1 hD) (hs1_U yd.1 hU)).le
      have hyd_bef_0 : L.Before yd.1 (f (π 0)).1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu1 with hu0 | hu1'
        · simpa [hu0] using hLprops.2.2.1 yd.1 (hE hdE) (by omega)
        · by_contra hnot
          have hne : yd.1 ≠ (f (π 0)).1 := fun h => yd.2 (h ▸ (f (π 0)).2)
          have hgt : L.Before (f (π 0)).1 yd.1 := (L.before_or_before hne).resolve_left hnot
          exact Finset.disjoint_left.1 (hdisjE hu1') hdE (hLprops.2.2.2 yd.1 (hE hdE) hgt)
      exact lt_of_le_of_lt hxa_bef_yd hyd_bef_0
  · have h1' := hD_s1 xa.1 hab
    have hle : (1 : Nat) ≤ ib.val + 1 := by omega
    rcases eq_or_lt_of_le hle with hEq | hlt
    · have heq' : (⟨ib.val + 1, by omega⟩ : Fin 4) = 1 := Fin.ext hEq.symm
      change L.Before xa.1 (f (π ⟨ib.val + 1, by omega⟩)).1
      rwa [heq']
    · exact L.before_trans h1' (hord_mono 1 ⟨ib.val + 1, by omega⟩ (Fin.lt_def.2 hlt))
  · rcases hab with hlt | ⟨hD, hU⟩
    · exact L.2 hlt
    · exact L.before_trans (hD_s1 xa.1 hD) (hs1_U xb.1 hU)

/-- Exact count of `AddSlot1 (cutQ3 P c.a c.depth) ⟨.inl 0⟩ (cutLift3 ... (lowerDist S))`
equals the rank-1 baseline sum `C_sum`. -/
private lemma rank1_C_eq {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) (c : Chop)
    (hv_mem : (c.a, c.depth) ∈ localModes (groups (getMatch P.bIdx.val)))
    (hdepth_le2 : c.depth ≤ 2)
    (cells : List ((LocalMode × LocalMode) × Nat × List Int))
    (hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells) :
    (Nat.card (LinExt (AddSlot1 (cutQ3 P c.a c.depth) ⟨.inl 0⟩
      (cutLift3 P c.a c.depth (lowerDist S))
      (cutLift3_lt P c.a c.depth (lowerDist S) Finset.Subset.rfl))) : ℝ) =
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode c.a c.depth uv.2 && uv.1.2 == 0 then cellVol P uv.1 uv.2 else 0).sum := by
  classical
  have hcell_nodup_top : (cells.map (·.1)).Nodup := by
    rw [← hcells_eq]; exact cellRows_map_fst_nodup P.aIdx P.bIdx
  have hcell_modes_top : ∀ ci ∈ cells,
      ci.1.1 ∈ localModes (groups (getMatch P.aIdx.val)) ∧
      ci.1.2 ∈ localModes (groups (getMatch P.bIdx.val)) ∧
      0 < (extOrders.filter fun o => acceptsLocal (groups (getMatch P.aIdx.val)) ci.1.1 o &&
        acceptsLocal (groups (getMatch P.bIdx.val)) ci.1.2 o.reverse).length := by
    rw [← hcells_eq]; intro ci hci; exact mem_cellRows_modes _ _ hci
  have hcell_ex_top : ∀ v ∈ localModes (groups (getMatch P.bIdx.val)),
      ∃ n s, (((99, 0), v), n, s) ∈ cells := by
    rw [← hcells_eq]; intro v hv
    obtain ⟨π, haccL, haccR⟩ := exists_perm_of_depth0_left P.aIdx P.bIdx v hv
    exact exists_mem_cellRows_of_perm _ _ ((mem_localModes_iff P.aIdx _).2 (Or.inl rfl))
      hv haccL haccR
  let ER_coh := cutERCoh P c.a c.depth
  let Q := cutQ3 P c.a c.depth
  let liftD := cutLift3 P c.a c.depth
  let hlift_lt := cutLift3_lt P c.a c.depth
  let slotEquiv := cutSlot1Equiv P c.a c.depth
  let hcell_embed := cutSlot1_embed P c.a c.depth hdepth_le2
  let E_D : Finset α := lowerDist S
  let AD := AddSlot1 Q ⟨.inl 0⟩ (liftD E_D) (hlift_lt E_D Finset.Subset.rfl)
  let _ : Fintype (LinExt AD) := Fintype.ofFinite _
  let rModeAD (L' : LinExt AD) : LocalMode :=
    if ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧ L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩ then
      if ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧ L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩ then
        (c.a, 2)
      else (c.a, 1)
    else (99, 0)
  have hcell_nodup : (cells.map (·.1)).Nodup := hcell_nodup_top
  have hfib_eq : ∀ v : LocalMode, v ∈ localModes (groups (getMatch P.bIdx.val)) →
      oppMode c.a c.depth v = true →
      (Nat.card {L' : LinExt AD // rModeAD L' = v} : ℝ) = cellVol P (99, 0) v := by
    intro v hv hopp
    obtain ⟨π, hacc⟩ := exists_perm_of_depth0_left P.aIdx P.bIdx v hv
    rw [cellVol_eq_card P ((mem_localModes_iff P.aIdx _).2 (Or.inl rfl)) hv hacc]
    let e := slotEquiv (liftD E_D) (hlift_lt E_D Finset.Subset.rfl) π
    have hcard_e := Fintype.card_congr e
    have hbi : Nat.card {L' : LinExt AD // rModeAD L' = v} =
        Nat.card {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧
          rightModeOf P L = v} := by
      let toF : {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧ rightModeOf P L = v} →
          {L' : LinExt AD // rModeAD L' = v} := fun ⟨L, hord, hL, hR⟩ =>
        let h := hcell_embed E_D Finset.Subset.rfl (99, 0) v π L hord hL hR (by decide)
          (fun h => by cases h) hopp
        ⟨h.choose, by
          have hL'eq := h.choose_spec
          have hRprops := rightModeOf_props P L
          simp only [hord, hR] at hRprops
          have hiffU : ∀ (k : Fin 3) (y : {x : α // x ∉ S}),
              h.choose.Before ⟨some ⟨.inr y⟩⟩ ⟨some ⟨.inl k⟩⟩ ↔
              L.Before y.1 (f (π ⟨k.val + 1, by omega⟩)).1 := fun k y => by
            change (h.choose.1 ⟨some ⟨.inr y⟩⟩).val < (h.choose.1 ⟨some ⟨.inl k⟩⟩).val ↔ _
            rw [hL'eq]; rfl
          unfold rModeAD
          have hex3 : (∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
              h.choose.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩) ↔
              (∃ u ∈ upperDist S, L.Before u (f (π 3)).1) := by
            constructor
            · rintro ⟨u, hu, hlt⟩; exact ⟨u.1, hu, (hiffU 2 u).1 hlt⟩
            · rintro ⟨u, hu, hlt⟩; exact ⟨⟨u, (mem_upperDist.1 hu).1⟩, hu, (hiffU 2 _).2 hlt⟩
          have hex2 : (∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
              h.choose.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩) ↔
              (∃ u ∈ upperDist S, L.Before u (f (π 2)).1) := by
            constructor
            · rintro ⟨u, hu, hlt⟩; exact ⟨u.1, hu, (hiffU 1 u).1 hlt⟩
            · rintro ⟨u, hu, hlt⟩; exact ⟨⟨u, (mem_upperDist.1 hu).1⟩, hu, (hiffU 1 _).2 hlt⟩
          simp only [hex3, hex2]
          by_cases h3 : ∃ u ∈ upperDist S, L.Before u (f (π 3)).1
          · simp only [h3, ↓reduceIte]
            have hvpos : 1 ≤ v.2 := by
              rw [← hR]; unfold rightModeOf; rw [hord]; simp only [h3, ↓reduceIte]
              split_ifs <;> simp
            have hva : v.1 = c.a := by
              unfold oppMode at hopp
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
              rcases hopp with hv0 | ⟨hva, _⟩; omega; exact hva
            rw [← hva, ← hR]; unfold rightModeOf; rw [hord]; simp only [h3, ↓reduceIte]
            split_ifs <;> rfl
          · simp only [h3, ↓reduceIte]; rw [← hR]; unfold rightModeOf; rw [hord]; simp [h3]⟩
      let invF : {L' : LinExt AD // rModeAD L' = v} →
          {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧ rightModeOf P L = v} :=
        fun ⟨L', hrv⟩ =>
              let L : LinExt α := ⟨(e.trans L'.1).trans (finCongr hcard_e.symm), by
                intro a b hab
                change (L'.1 (e a)).val < (L'.1 (e b)).val
                by_cases ha : a ∈ S
                · by_cases hb : b ∈ S
                  · exact False.elim (P.hS.not_le ha hb hab.ne hab.le)
                  · have hbU : b ∈ upperDist S := mem_upperDist.2 ⟨hb, a, ha, hab⟩
                    obtain ⟨k, hk⟩ : ∃ k : Fin 4, π.symm (f.symm ⟨a, ha⟩) = k := ⟨_, rfl⟩
                    have hak : (f (π k)).1 = a := by rw [← hk]; simp
                    have hea_k : e a =
                        match k.val with
                        | 0 => ⟨none⟩
                        | 1 => ⟨some ⟨.inl 0⟩⟩
                        | 2 => ⟨some ⟨.inl 1⟩⟩
                        | _ => ⟨some ⟨.inl 2⟩⟩ := by
                      simp [e, slotEquiv, ha, hk]
                    have heb : e b = ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ := by simp [e, slotEquiv, hb]
                    rw [heb]
                    by_cases hcoh : b ∈ ER_coh
                    · have hv_eq_a : v.1 = c.a ∨ v.2 = 0 := by
                        unfold oppMode at hopp
                        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                          decide_eq_true_eq] at hopp
                        rcases hopp with h0 | ⟨hva, _⟩; exact Or.inr h0; exact Or.inl hva
                      have hdep_ne : c.depth ≠ 0 := by
                        intro h0; dsimp only [ER_coh, cutERCoh] at hcoh; simp [h0] at hcoh
                      have hb_coh : b ∈ cohortSetR P c.a := by
                        dsimp only [ER_coh, cutERCoh] at hcoh; simpa [hdep_ne] using hcoh
                      by_cases hle_v : k.val ≤ 3 - v.2
                      · by_cases hrv0 : v.2 = 0
                        · have hnot3 : ¬ L'.Before ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ ⟨some ⟨.inl 2⟩⟩ := by
                            intro hlt
                            have : (rModeAD L').2 ≠ 0 := by
                              unfold rModeAD
                              have hex : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                                  L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩ := ⟨⟨b, hb⟩, hbU, hlt⟩
                              simp only [hex, ↓reduceIte]; split_ifs <;> simp
                            exact this (hrv.symm ▸ hrv0)
                          have hne3 : (⟨some ⟨.inl 2⟩⟩ : AD) ≠ ⟨some ⟨.inr ⟨b,
                            hb⟩⟩⟩ := by intro h; cases h
                          have hbef3 : L'.Before ⟨some ⟨.inl 2⟩⟩ ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ :=
                            (L'.before_or_before hne3).resolve_right hnot3
                          have hle_ea : L'.1 (e a) ≤ L'.1 ⟨some ⟨.inl 2⟩⟩ := by
                            rw [hea_k]
                            fin_cases k
                            · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                                Or.inr (show (0 : Fin 3) < 2 by decide))).le
                            · exact (L'.2 (show (⟨some ⟨.inl 0⟩⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                                show (0 : Fin 3) < 2 by decide)).le
                            · exact (L'.2 (show (⟨some ⟨.inl 1⟩⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                                show (1 : Fin 3) < 2 by decide)).le
                            · exact le_rfl
                          exact lt_of_le_of_lt hle_ea hbef3
                        · have hv_le_d : v.2 ≤ c.depth := by
                            unfold oppMode at hopp
                            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                              decide_eq_true_eq] at hopp
                            rcases hopp with h0 | ⟨_, hle⟩; exact False.elim (hrv0 h0); exact hle
                          by_cases hv1 : v.2 = 1
                          · have hnot2 : ¬ L'.Before ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ ⟨some ⟨.inl 1⟩⟩ := by
                              intro hlt
                              have : (rModeAD L').2 = 2 := by
                                unfold rModeAD
                                have hex2 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                                    L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩ := ⟨⟨b, hb⟩, hbU, hlt⟩
                                have hex3 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                                    L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩ :=
                                  ⟨⟨b, hb⟩, hbU,
                                    L'.before_trans hlt (L'.2 (show (1 : Fin 3) < 2 by decide))⟩
                                simp [hex2, hex3]
                              have : v.2 = 2 := hrv ▸ this; omega
                            have hne2 : (⟨some ⟨.inl 1⟩⟩ : AD) ≠ ⟨some ⟨.inr ⟨b,
                              hb⟩⟩⟩ := by intro h; cases h
                            have hbef2 : L'.Before ⟨some ⟨.inl 1⟩⟩ ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ :=
                              (L'.before_or_before hne2).resolve_right hnot2
                            have hle_ea : L'.1 (e a) ≤ L'.1 ⟨some ⟨.inl 1⟩⟩ := by
                              rw [hea_k]
                              fin_cases k
                              · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 1⟩⟩ from
                                  Or.inr (show (0 : Fin 3) < 1 by decide))).le
                              · exact (L'.2 (show (⟨some ⟨.inl 0⟩⟩ : AD) < ⟨some ⟨.inl 1⟩⟩ from
                                  show (0 : Fin 3) < 1 by decide)).le
                              · exact le_rfl
                              · dsimp at hle_v; omega
                            exact lt_of_le_of_lt hle_ea hbef2
                          · have hv2' : v.2 = 2 := by
                              have : v.2 ≤ 2 := hv_le_d.trans hdepth_le2; omega
                            have hdep2 : c.depth = 2 := by omega
                            have hbef1 : L'.Before ⟨some ⟨.inl 0⟩⟩ ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ :=
                              L'.2 (show (⟨some ⟨.inl 0⟩⟩ : AD) < ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ from
                                ⟨hbU, fun _ => by omega⟩)
                            have hle_ea : L'.1 (e a) ≤ L'.1 ⟨some ⟨.inl 0⟩⟩ := by
                              rw [hea_k]
                              fin_cases k
                              · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 0⟩⟩ from
                                  Or.inl rfl)).le
                              · exact le_rfl
                              · dsimp at hle_v; omega
                              · dsimp at hle_v; omega
                            exact lt_of_le_of_lt hle_ea hbef1
                      · push Not at hle_v
                        exfalso
                        have hvpos : 1 ≤ v.2 := by omega
                        have hva : v.1 = c.a := by
                          unfold oppMode at hopp
                          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                            decide_eq_true_eq] at hopp
                          rcases hopp with h0 | ⟨hva, _⟩; omega; exact hva
                        have haccR := hacc.2; unfold acceptsLocal permToList at haccR
                        rw [List.all_eq_true] at haccR
                        have hv2_le : v.2 ≤ 2 := by
                          rcases (mem_localModes_iff P.bIdx v).1 hv with rfl | ⟨_, _, hle⟩
                          · omega
                          · exact hle.trans (groups_len_le_two P.bIdx v.1)
                        have hmem' : (π k).val ∈
                            ([(π 0).val, (π 1).val, (π 2).val, (π 3).val].reverse.take v.2) := by
                          fin_cases k <;>
                            (rcases v with ⟨v1, v2⟩; dsimp at hle_v hv2_le ⊢;
                             interval_cases v2 <;> (try omega) <;> simp)
                        have hk_in : (π k).val ∈ (groups (getMatch P.bIdx.val))[c.a]?.getD [] :=
                          hva ▸ List.contains_iff_mem.1 (haccR _ hmem')
                        have hom : (f (π k)).1 ∈ omissionSet S b :=
                          ((Finset.mem_filter.1 hb_coh).2.2 (π k)).2 hk_in
                        rw [hak] at hom
                        exact (mem_omissionSet.1 hom).2.2 hab.le
                    · -- `b ∉ ER_coh`, so `⟨some ⟨.inl 2⟩⟩ < ⟨some ⟨.inr ⟨b, hb⟩⟩⟩` in `AD`!
                      have hlt3 : (⟨some ⟨.inl 2⟩⟩ : AD) < ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ :=
                        ⟨hbU, fun hc => False.elim (hcoh hc)⟩
                      have hle_ea : L'.1 (e a) ≤ L'.1 ⟨some ⟨.inl 2⟩⟩ := by
                        rw [hea_k]
                        fin_cases k
                        · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                            Or.inr (show (0 : Fin 3) < 2 by decide))).le
                        · exact (L'.2 (show (⟨some ⟨.inl 0⟩⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                            show (0 : Fin 3) < 2 by decide)).le
                        · exact (L'.2 (show (⟨some ⟨.inl 1⟩⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                            show (1 : Fin 3) < 2 by decide)).le
                        · exact le_rfl
                      exact lt_of_le_of_lt hle_ea (L'.2 hlt3)
                · by_cases hb : b ∈ S
                  · have haD : a ∈ lowerDist S := mem_lowerDist.2 ⟨ha, b, hb, hab⟩
                    have hea : e a = ⟨some ⟨.inr ⟨a, ha⟩⟩⟩ := by simp [e, slotEquiv, ha]
                    rw [hea]
                    have hlt0 : (⟨some ⟨.inr ⟨a, ha⟩⟩⟩ : AD) < ⟨none⟩ :=
                      ⟨⟨.inr ⟨a, ha⟩⟩, by simp [liftD, E_D, haD], Or.inl rfl⟩
                    obtain ⟨k, hk⟩ : ∃ k : Fin 4, π.symm (f.symm ⟨b, hb⟩) = k := ⟨_, rfl⟩
                    have heb_k : e b =
                        match k.val with
                        | 0 => ⟨none⟩
                        | 1 => ⟨some ⟨.inl 0⟩⟩
                        | 2 => ⟨some ⟨.inl 1⟩⟩
                        | _ => ⟨some ⟨.inl 2⟩⟩ := by
                      simp [e, slotEquiv, hb, hk]
                    have hle_eb : L'.1 ⟨none⟩ ≤ L'.1 (e b) := by
                      rw [heb_k]
                      fin_cases k
                      · exact le_rfl
                      · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 0⟩⟩ from Or.inl rfl)).le
                      · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 1⟩⟩ from
                          Or.inr (show (0 : Fin 3) < 1 by decide))).le
                      · exact (L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                          Or.inr (show (0 : Fin 3) < 2 by decide))).le
                    exact lt_of_lt_of_le (L'.2 hlt0) hle_eb
                  · have hea : e a = ⟨some ⟨.inr ⟨a, ha⟩⟩⟩ := by simp [e, slotEquiv, ha]
                    have heb : e b = ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ := by simp [e, slotEquiv, hb]
                    rw [hea, heb]
                    exact L'.2 (show (⟨some ⟨.inr ⟨a, ha⟩⟩⟩ : AD) < ⟨some ⟨.inr ⟨b, hb⟩⟩⟩ from
                      Or.inl hab)⟩
              have he_slot : ∀ j : Fin 4, e (f (π j)).1 =
                  match j.val with
                  | 0 => ⟨none⟩
                  | 1 => ⟨some ⟨.inl 0⟩⟩
                  | 2 => ⟨some ⟨.inl 1⟩⟩
                  | _ => ⟨some ⟨.inl 2⟩⟩ := by
                intro j; simp [e, slotEquiv, (f (π j)).2]
              have he_notS : ∀ (y : α) (hy : y ∉ S), e y = ⟨some ⟨.inr ⟨y, hy⟩⟩⟩ := fun y hy => by
                simp [e, slotEquiv, hy]
              have hordL : ordOf4 f L = π := (ordOf4_spec f L π).2 fun k m hkm => by
                change (L'.1 (e (f (π k)).1)).val < (L'.1 (e (f (π m)).1)).val
                rw [he_slot k, he_slot m]
                fin_cases k <;> fin_cases m <;> (try exact False.elim (by revert hkm; decide))
                · exact L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 0⟩⟩ from Or.inl rfl)
                · exact L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 1⟩⟩ from
                    Or.inr (show (0 : Fin 3) < 1 by decide))
                · exact L'.2 (show (⟨none⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                    Or.inr (show (0 : Fin 3) < 2 by decide))
                · exact L'.2 (show (⟨some ⟨.inl 0⟩⟩ : AD) < ⟨some ⟨.inl 1⟩⟩ from
                    show (0 : Fin 3) < 1 by decide)
                · exact L'.2 (show (⟨some ⟨.inl 0⟩⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                    show (0 : Fin 3) < 2 by decide)
                · exact L'.2 (show (⟨some ⟨.inl 1⟩⟩ : AD) < ⟨some ⟨.inl 2⟩⟩ from
                    show (1 : Fin 3) < 2 by decide)
              have hLL : leftModeOf P L = (99, 0) := by
                unfold leftModeOf; rw [hordL]
                have hno : ¬ ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d := by
                  rintro ⟨d, hd, hlt⟩
                  have hdnot : d ∉ S := (mem_lowerDist.1 hd).1
                  have hbef : L'.Before ⟨some ⟨.inr ⟨d, hdnot⟩⟩⟩ ⟨none⟩ :=
                    L'.2 (⟨⟨.inr ⟨d, hdnot⟩⟩, by simp [liftD, E_D, hd], Or.inl rfl⟩)
                  have hlt' : L'.Before ⟨none⟩ ⟨some ⟨.inr ⟨d, hdnot⟩⟩⟩ := by
                    change (L'.1 (e (f (π 0)).1)).val < (L'.1 (e d)).val at hlt
                    rw [he_slot 0, he_notS d hdnot] at hlt; exact hlt
                  exact L'.before_asymm hbef hlt'
                simp [hno]
              have hRL : rightModeOf P L = v := by
                have hiff3 : (∃ u ∈ upperDist S, L.Before u (f (π 3)).1) ↔
                    (∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                      L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩) := by
                  constructor
                  · rintro ⟨u, hu, hlt⟩
                    have hunot := (mem_upperDist.1 hu).1
                    refine ⟨⟨u, hunot⟩, hu, ?_⟩
                    change (L'.1 (e u)).val < (L'.1 (e (f (π 3)).1)).val at hlt
                    rw [he_notS u hunot, he_slot 3] at hlt; exact hlt
                  · rintro ⟨u, hu, hlt⟩
                    refine ⟨u.1, hu, ?_⟩
                    change (L'.1 (e u.1)).val < (L'.1 (e (f (π 3)).1)).val
                    rw [he_notS u.1 u.2, he_slot 3]; exact hlt
                have hiff2 : (∃ u ∈ upperDist S, L.Before u (f (π 2)).1) ↔
                    (∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                      L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩) := by
                  constructor
                  · rintro ⟨u, hu, hlt⟩
                    have hunot := (mem_upperDist.1 hu).1
                    refine ⟨⟨u, hunot⟩, hu, ?_⟩
                    change (L'.1 (e u)).val < (L'.1 (e (f (π 2)).1)).val at hlt
                    rw [he_notS u hunot, he_slot 2] at hlt; exact hlt
                  · rintro ⟨u, hu, hlt⟩
                    refine ⟨u.1, hu, ?_⟩
                    change (L'.1 (e u.1)).val < (L'.1 (e (f (π 2)).1)).val
                    rw [he_notS u.1 u.2, he_slot 2]; exact hlt
                unfold rightModeOf; rw [hordL]; simp only [hiff3, hiff2]
                rw [← hrv]; unfold rModeAD
                by_cases h3 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                    L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩
                · simp only [h3, ↓reduceIte]
                  have hvpos : 1 ≤ v.2 := by
                    rw [← hrv]; unfold rModeAD; simp only [h3, ↓reduceIte]; split_ifs <;> simp
                  have hva : v.1 = c.a := by
                    unfold oppMode at hopp
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                      decide_eq_true_eq] at hopp
                    rcases hopp with h0 | ⟨hva, _⟩; omega; exact hva
                  have hgr3 : grpOf P.bIdx (π 3) = c.a := by
                    have haccR := hacc.2; unfold acceptsLocal permToList at haccR
                    rw [List.all_eq_true] at haccR
                    have hv2_le : v.2 ≤ 2 := by
                      rcases (mem_localModes_iff P.bIdx v).1 hv with rfl | ⟨_, _, hle⟩
                      · omega
                      · exact hle.trans (groups_len_le_two P.bIdx v.1)
                    have hm : (π 3).val ∈
                        ([(π 0).val, (π 1).val, (π 2).val, (π 3).val].reverse.take v.2) := by
                      rcases v with ⟨v1, v2⟩; dsimp at hvpos hv2_le ⊢; interval_cases v2 <;> simp
                    have hv_in : v.1 < (groups (getMatch P.bIdx.val)).length := by
                      rcases (mem_localModes_iff P.bIdx v).1 hv with h99 | ⟨hlt, _, _⟩
                      · rw [h99] at hvpos; omega
                      · exact hlt
                    rw [← hva]
                    exact ((grpOf_spec P.bIdx (π 3)).2.2 v.1 hv_in (List.contains_iff_mem.1 (haccR _
                      hm))).symm
                  rw [hgr3]
                · simp [h3]
              ⟨L, hordL, hLL, hRL⟩
      refine (Nat.card_congr
        { toFun := toF
          invFun := invF
          left_inv := fun ⟨L, hord, hL, hR⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
            dsimp only [toF, invF]
            have hEq := (hcell_embed E_D Finset.Subset.rfl (99, 0) v π L hord hL hR (by decide)
              (fun h => by cases h) hopp).choose_spec
            rw [hEq]; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
            change (L.1 (e.symm (e a))).val = (L.1 a).val
            rw [Equiv.symm_apply_apply]
          right_inv := fun ⟨L', hrv⟩ => by
            let y := invF ⟨L', hrv⟩
            have hEq := (hcell_embed E_D Finset.Subset.rfl (99, 0) v π y.1 y.2.1 y.2.2.1 y.2.2.2
              (by decide) (fun h => by cases h) hopp).choose_spec
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro q; apply Fin.ext
            change ((hcell_embed E_D Finset.Subset.rfl (99, 0) v π y.1 y.2.1 y.2.2.1 y.2.2.2
              (by decide) (fun h => by cases h) hopp).choose.1 q).val = (L'.1 q).val
            rw [hEq]
            have hy1 : y.1.1 = (e.trans L'.1).trans (finCongr hcard_e.symm) := rfl
            change ((e.symm.trans y.1.1).trans (finCongr hcard_e) q).val = (L'.1 q).val
            rw [hy1]; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
              Equiv.apply_symm_apply] }).symm
    exact_mod_cast hbi
  -- Every `L' : LinExt AD` has `rModeAD L' ∈ localModes` and `oppMode (rModeAD L') = true`!
  have hrMode_valid : ∀ L' : LinExt AD,
      rModeAD L' ∈ localModes (groups (getMatch P.bIdx.val)) ∧
      oppMode c.a c.depth (rModeAD L') = true := by
    intro L'; unfold rModeAD
    by_cases h3 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
        L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩
    · obtain ⟨u, huU, hlt3⟩ := h3
      have hu_coh : u.1 ∈ ER_coh := by
        by_contra hnot
        exact L'.before_asymm hlt3 (L'.2 (show (⟨some ⟨.inl 2⟩⟩ : AD) < ⟨some ⟨.inr u⟩⟩ from
          ⟨huU, fun hc => False.elim (hnot hc)⟩))
      have hdep_pos : 1 ≤ c.depth := by
        by_contra h0; push Not at h0
        have h0' : c.depth = 0 := by omega
        dsimp only [ER_coh, cutERCoh] at hu_coh; simp [h0'] at hu_coh
      have ha_in : c.a < (groups (getMatch P.bIdx.val)).length := by
        rcases (mem_localModes_iff P.bIdx (c.a, c.depth)).1 hv_mem with h99 | ⟨hlt, _, _⟩
        · have : c.depth = 0 := congrArg Prod.snd h99; omega
        · exact hlt
      have hlen_ge : c.depth ≤ ((groups (getMatch P.bIdx.val))[c.a]?.getD []).length := by
        rcases (mem_localModes_iff P.bIdx (c.a, c.depth)).1 hv_mem with h99 | ⟨_, _, hle⟩
        · have : c.depth = 0 := congrArg Prod.snd h99; omega
        · exact hle
      simp only [show ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
        L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩ from ⟨u, huU, hlt3⟩, ↓reduceIte]
      by_cases h2 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
          L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩
      · obtain ⟨u', hu'U, hlt2⟩ := h2
        have hdep2 : 2 ≤ c.depth := by
          by_contra hlt; push Not at hlt
          have h1' : 1 ≤ 2 - c.depth := by omega
          exact L'.before_asymm hlt2 (L'.2 (show (⟨some ⟨.inl 1⟩⟩ : AD) < ⟨some ⟨.inr u'⟩⟩ from
            ⟨hu'U, fun _ => h1'⟩))
        simp only [show ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
          L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩ from ⟨u', hu'U, hlt2⟩, ↓reduceIte]
        refine ⟨(mem_localModes_iff P.bIdx (c.a, 2)).2 (Or.inr ⟨ha_in, by simp, by dsimp; omega⟩),
          by unfold oppMode; simp [hdep2]⟩
      · simp only [h2, ↓reduceIte]
        refine ⟨(mem_localModes_iff P.bIdx (c.a, 1)).2 (Or.inr ⟨ha_in, by simp, by dsimp; omega⟩),
          by unfold oppMode; simp [hdep_pos]⟩
    · simp only [h3, ↓reduceIte]
      exact ⟨(mem_localModes_iff P.bIdx _).2 (Or.inl rfl), by simp [oppMode]⟩
  let vs := (localModes (groups (getMatch P.bIdx.val))).filter (oppMode c.a c.depth)
  have hvs_nd : vs.Nodup := (localModes_nodup P.bIdx).filter _
  have hcard_sum : (Nat.card (LinExt AD) : ℝ) = (vs.map fun v => cellVol P (99, 0) v).sum := by
    have hnat : Nat.card (LinExt AD) = ∑ v ∈ vs.toFinset,
        (Finset.univ.filter fun L' : LinExt AD => rModeAD L' = v).card := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (LinExt AD))) (t := vs.toFinset) (g := rModeAD)
      have hfilt : (Finset.univ.filter fun L' : LinExt AD => rModeAD L' ∈ vs.toFinset) =
          Finset.univ := by
        ext L'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          vs, List.mem_filter]
        exact ⟨fun _ => trivial, fun _ => hrMode_valid L'⟩
      rw [hfilt] at h; exact h.symm
    rw [hnat, Nat.cast_sum, ← List.sum_toFinset (fun v => cellVol P (99, 0) v) hvs_nd]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [List.mem_toFinset] at hv
    obtain ⟨hvm, hopp⟩ := List.mem_filter.1 hv
    have := hfib_eq v hvm hopp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  rw [hcard_sum]
  exact sum_baseIdx_eq_vs P c.a c.depth cells hcell_nodup
    (fun i hi => let hm := hcell_modes_top _ (List.getElem_mem hi); ⟨hm.1, hm.2.1⟩)
    hcell_ex_top

/-- Side lower bound `C_sum + L_side ≤ Nat.card (LinExt (AddSlot1 (cutQ3 ...) ... E_side))`. -/
private lemma rank1_side_le {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) (c : Chop)
    (hdepth_le2 : c.depth ≤ 2)
    (cells : List ((LocalMode × LocalMode) × Nat × List Int))
    (hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells)
    (isLeft : Bool) :
    let E_D : Finset α := lowerDist S
    let I_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
      if c.subset.contains k then cohortSetL P k else ∅
    let J_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
      if !c.subset.contains k then cohortSetL P k else ∅
    let E_side : Finset α := if isLeft then E_D \ I_coh else E_D \ J_coh
    let hE_side : E_side ⊆ lowerDist S := by
      dsimp only [E_side]; split_ifs <;> exact Finset.sdiff_subset
    let x : Nat → ℝ := fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2
    let C_sum : ℝ := ((List.range cells.length).map fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      if oppMode c.a c.depth uv.2 && uv.1.2 == 0 then x i else 0).sum
    let L_side : ℝ := if isLeft then
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode c.a c.depth uv.2 && uv.1.2 == 1 && c.subset.contains uv.1.1 then x i else 0).sum
      else
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode c.a c.depth uv.2 && uv.1.2 == 1 && !c.subset.contains uv.1.1 then x i else 0).sum
    C_sum + L_side ≤ (Nat.card (LinExt (AddSlot1 (cutQ3 P c.a c.depth) ⟨.inl 0⟩
      (cutLift3 P c.a c.depth E_side)
      (cutLift3_lt P c.a c.depth E_side hE_side))) : ℝ) := by
  classical
  intro E_D I_coh J_coh E_side hE_side x C_sum L_side
  have hcell_nodup_top : (cells.map (·.1)).Nodup := by
    rw [← hcells_eq]; exact cellRows_map_fst_nodup P.aIdx P.bIdx
  have hcell_modes_top : ∀ ci ∈ cells,
      ci.1.1 ∈ localModes (groups (getMatch P.aIdx.val)) ∧
      ci.1.2 ∈ localModes (groups (getMatch P.bIdx.val)) ∧
      0 < (extOrders.filter fun o => acceptsLocal (groups (getMatch P.aIdx.val)) ci.1.1 o &&
        acceptsLocal (groups (getMatch P.bIdx.val)) ci.1.2 o.reverse).length := by
    rw [← hcells_eq]; intro ci hci; exact mem_cellRows_modes _ _ hci
  let Q := cutQ3 P c.a c.depth
  let liftD := cutLift3 P c.a c.depth
  let hlift_lt := cutLift3_lt P c.a c.depth
  let slotEquiv := cutSlot1Equiv P c.a c.depth
  let hcell_embed := cutSlot1_embed P c.a c.depth hdepth_le2
  let E_I : Finset α := E_D \ I_coh
  let E_J : Finset α := E_D \ J_coh
  let AS := AddSlot1 Q ⟨.inl 0⟩ (liftD E_side) (hlift_lt E_side hE_side)
  let _ : Fintype (LinExt AS) := Fintype.ofFinite _
  let rModeAS (L' : LinExt AS) : LocalMode :=
    if ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧ L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 2⟩⟩ then
      if ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧ L'.Before ⟨some ⟨.inr u⟩⟩ ⟨some ⟨.inl 1⟩⟩ then
        (c.a, 2)
      else (c.a, 1)
    else (99, 0)
  let lModeAS (L' : LinExt AS) : LocalMode :=
    if h : ∃ k < (groups (getMatch P.aIdx.val)).length,
        ∃ d : {y : α // y ∉ S}, d.1 ∈ cohortSetL P k ∧ L'.Before ⟨none⟩ ⟨some ⟨.inr d⟩⟩ then
      (h.choose, 1)
    else (99, 0)
  let activeIdx := (List.range cells.length).filter fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    oppMode c.a c.depth uv.2 &&
      (uv.1.2 == 0 || (uv.1.2 == 1 && (c.subset.contains uv.1.1 == isLeft)))
  have hsum_active : C_sum + L_side = (activeIdx.map fun i => x i).sum := by
    have hgen : ∀ (l : List Nat) (p1 p2 : Nat → Bool) (g : Nat → ℝ),
        (∀ i ∈ l, !(p1 i && p2 i)) →
        (l.map fun i => if p1 i then g i else 0).sum +
        (l.map fun i => if p2 i then g i else 0).sum =
        ((l.filter fun i => p1 i || p2 i).map g).sum := by
      intro l p1 p2 g hdisj'
      induction l with
      | nil => simp
      | cons a tl ih =>
        have ha := hdisj' a (List.mem_cons_self ..)
        have htl := ih fun b hb => hdisj' b (List.mem_cons_of_mem _ hb)
        cases hp1 : p1 a <;> cases hp2 : p2 a <;> simp [hp1, hp2] at ha ⊢ <;> linarith
    dsimp only [C_sum, L_side, activeIdx]
    have hrew : (List.range cells.length).filter (fun i =>
          let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
          oppMode c.a c.depth uv.2 &&
            (uv.1.2 == 0 || (uv.1.2 == 1 && (c.subset.contains uv.1.1 == isLeft)))) =
        (List.range cells.length).filter (fun i =>
          let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
          (oppMode c.a c.depth uv.2 && uv.1.2 == 0) ||
          (oppMode c.a c.depth uv.2 && uv.1.2 == 1 && (c.subset.contains uv.1.1 == isLeft))) := by
      congr 1; funext i; dsimp only
      generalize oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 = b
      cases b <;> simp only [Bool.true_and, Bool.false_and, Bool.false_or]
    rw [hrew]
    have hdisj_p : ∀ i ∈ List.range cells.length,
        !((oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
            (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 0) &&
          (oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
            (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 1 &&
            (c.subset.contains (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.1 == isLeft))) =
              true := by
      intro i _
      generalize (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 = d
      cases hd0 : (d == 0) <;> cases hd1 : (d == 1)
      · simp
      · simp
      · simp
      · simp only [beq_iff_eq] at hd0 hd1; omega
    have hmain := hgen (List.range cells.length)
      (fun i => let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        oppMode c.a c.depth uv.2 && uv.1.2 == 0)
      (fun i => let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        oppMode c.a c.depth uv.2 && uv.1.2 == 1 && (c.subset.contains uv.1.1 == isLeft))
      x hdisj_p
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hmain
    · simp only [↓reduceIte]; exact hmain
  rw [hsum_active]
  -- For each `i ∈ activeIdx`, inject cell `cells[i].1` into the `(lModeAS, rModeAS)` fiber of
  -- `LinExt AS`!
  have hfib_le : ∀ i ∈ activeIdx,
      x i ≤ ((Finset.univ.filter fun L' : LinExt AS =>
        (lModeAS L', rModeAS L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card : ℝ) := by
    intro i hi
    simp only [activeIdx, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at hi
    obtain ⟨hil, hopp, hu_cases⟩ := hi
    have hgi : cells[i]?.getD (((99, 0), (99, 0)), 0, []) = cells[i] := by
      simp [List.getElem?_eq_getElem hil]
    rw [hgi] at hopp hu_cases
    set u := cells[i].1.1
    set v := cells[i].1.2
    obtain ⟨hu', hv', hpos'⟩ := hcell_modes_top _ (List.getElem_mem hil)
    obtain ⟨o, ho_filt⟩ := List.exists_mem_of_length_pos hpos'
    obtain ⟨ho_ext, hacc_o⟩ := List.mem_filter.1 ho_filt
    simp only [Bool.and_eq_true] at hacc_o
    let π := listToPerm o ho_ext
    have hacc_π : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
        acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true := by
      rwa [permToList_listToPerm o ho_ext]
    have hx_eq : x i = (Nat.card {L : LinExt α //
        ordOf4 f L = π ∧ leftModeOf P L = u ∧ rightModeOf P L = v} : ℝ) := by
      dsimp only [x]; rw [hgi]; exact cellVol_eq_card P hu' hv' hacc_π
    rw [hx_eq, hgi]
    have hu1 : u.2 ≤ 1 := by
      rcases hu_cases with h0 | ⟨h1, _⟩ <;> omega
    have hdisjE : u.2 = 1 → Disjoint E_side (cohortSetL P u.1) := by
      intro hu1'
      have hhit : c.subset.contains u.1 = isLeft := by
        rcases hu_cases with h0 | ⟨_, hh⟩; omega; exact hh
      have hu_in : u.1 < (groups (getMatch P.aIdx.val)).length := by
        rcases (mem_localModes_iff P.aIdx u).1 hu' with h99 | ⟨hlt, _, _⟩
        · rw [h99] at hu1'; omega
        · exact hlt
      rw [Finset.disjoint_left]; intro d hdE hdc
      dsimp only [E_side] at hdE
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff] at hdE
        exact hdE.2 (Finset.mem_biUnion.2 ⟨u.1, Finset.mem_range.2 hu_in, by
          simp only [hhit, Bool.not_false, ↓reduceIte]; exact hdc⟩)
      · simp only [↓reduceIte, Finset.mem_sdiff] at hdE
        exact hdE.2 (Finset.mem_biUnion.2 ⟨u.1, Finset.mem_range.2 hu_in, by
          simp only [hhit, ↓reduceIte]; exact hdc⟩)
    -- Inject `{L // ordOf4 f L = π ∧ leftMode = u ∧ rightMode = v}` into `{L' // (lModeAS L',
    -- rModeAS L') = (u, v)}`!
    let e := slotEquiv (liftD E_side) (hlift_lt E_side hE_side) π
    have hcard_e := Fintype.card_congr e
    let emb : {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = u ∧ rightModeOf P L = v} →
        {L' : LinExt AS // (lModeAS L', rModeAS L') = (u, v)} := fun ⟨L, hord, hL, hR⟩ =>
      let h := hcell_embed E_side hE_side u v π L hord hL hR hu1 hdisjE hopp
      ⟨h.choose, Prod.ext (by
        have hL'eq := h.choose_spec
        have hLprops := leftModeOf_props P L; simp only [hord, hL] at hLprops
        have hiffD : ∀ d : {y : α // y ∉ S},
            h.choose.Before ⟨none⟩ ⟨some ⟨.inr d⟩⟩ ↔ L.Before (f (π 0)).1 d.1 := fun d => by
          change (h.choose.1 ⟨none⟩).val < (h.choose.1 ⟨some ⟨.inr d⟩⟩).val ↔ _
          rw [hL'eq]; rfl
        unfold lModeAS
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hu1 with hu0 | hu1'
        · have hu99 : u = (99, 0) := by
            rcases (mem_localModes_iff P.aIdx u).1 hu' with h99 | ⟨_, h1, _⟩
            · exact h99
            · omega
          have hno : ¬ ∃ k < (groups (getMatch P.aIdx.val)).length,
              ∃ d : {y : α // y ∉ S}, d.1 ∈ cohortSetL P k ∧
                h.choose.Before ⟨none⟩ ⟨some ⟨.inr d⟩⟩ := by
            rintro ⟨k, _, d, hdc, hlt⟩
            have hdD : d.1 ∈ lowerDist S := (Finset.mem_filter.1 hdc).1
            have hbef := hLprops.2.2.1 d.1 hdD (by omega)
            simp only [hu0] at hbef
            exact L.before_asymm ((hiffD d).1 hlt) hbef
          simp only [hno, ↓reduceDIte, hu99]
        · have hu_in : u.1 < (groups (getMatch P.aIdx.val)).length := by
            rcases (mem_localModes_iff P.aIdx u).1 hu' with h99 | ⟨hlt, _, _⟩
            · rw [h99] at hu1'; omega
            · exact hlt
          have hexD : ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d := by
            by_contra hno
            have : (leftModeOf P L).2 = 0 := by unfold leftModeOf; rw [hord]; simp [hno]
            rw [hL] at this; omega
          obtain ⟨d₀, hd₀D, hd₀gt⟩ := hexD
          have hd₀c : d₀ ∈ cohortSetL P u.1 := hLprops.2.2.2 d₀ hd₀D hd₀gt
          have hexK : ∃ k < (groups (getMatch P.aIdx.val)).length,
              ∃ d : {y : α // y ∉ S}, d.1 ∈ cohortSetL P k ∧
                h.choose.Before ⟨none⟩ ⟨some ⟨.inr d⟩⟩ :=
            ⟨u.1, hu_in, ⟨d₀, (mem_lowerDist.1 hd₀D).1⟩, hd₀c, (hiffD _).2 hd₀gt⟩
          simp only [hexK, ↓reduceDIte]
          obtain ⟨hk_lt, d₁, hd₁c, hd₁gt⟩ := hexK.choose_spec
          have hd₁u : d₁.1 ∈ cohortSetL P u.1 :=
            hLprops.2.2.2 d₁.1 (Finset.mem_filter.1 hd₁c).1 ((hiffD d₁).1 hd₁gt)
          have hk_eq : hexK.choose = u.1 := by
            by_contra hne
            exact Finset.disjoint_left.1 (cohortSetL_disj P hne hk_lt hu_in) hd₁c hd₁u
          exact Prod.ext hk_eq hu1'.symm) (by
        have hL'eq := h.choose_spec
        have hiffU : ∀ (k : Fin 3) (y : {x : α // x ∉ S}),
            h.choose.Before ⟨some ⟨.inr y⟩⟩ ⟨some ⟨.inl k⟩⟩ ↔
            L.Before y.1 (f (π ⟨k.val + 1, by omega⟩)).1 := fun k y => by
          change (h.choose.1 ⟨some ⟨.inr y⟩⟩).val < (h.choose.1 ⟨some ⟨.inl k⟩⟩).val ↔ _
          rw [hL'eq]; rfl
        unfold rModeAS
        have hex3 : (∃ y : {x : α // x ∉ S}, y.1 ∈ upperDist S ∧
            h.choose.Before ⟨some ⟨.inr y⟩⟩ ⟨some ⟨.inl 2⟩⟩) ↔
            (∃ y ∈ upperDist S, L.Before y (f (π 3)).1) := by
          constructor
          · rintro ⟨y, hy, hlt⟩; exact ⟨y.1, hy, (hiffU 2 y).1 hlt⟩
          · rintro ⟨y, hy, hlt⟩; exact ⟨⟨y, (mem_upperDist.1 hy).1⟩, hy, (hiffU 2 _).2 hlt⟩
        have hex2 : (∃ y : {x : α // x ∉ S}, y.1 ∈ upperDist S ∧
            h.choose.Before ⟨some ⟨.inr y⟩⟩ ⟨some ⟨.inl 1⟩⟩) ↔
            (∃ y ∈ upperDist S, L.Before y (f (π 2)).1) := by
          constructor
          · rintro ⟨y, hy, hlt⟩; exact ⟨y.1, hy, (hiffU 1 y).1 hlt⟩
          · rintro ⟨y, hy, hlt⟩; exact ⟨⟨y, (mem_upperDist.1 hy).1⟩, hy, (hiffU 1 _).2 hlt⟩
        simp only [hex3, hex2]
        by_cases h3 : ∃ y ∈ upperDist S, L.Before y (f (π 3)).1
        · simp only [h3, ↓reduceIte]
          have hvpos : 1 ≤ v.2 := by
            rw [← hR]; unfold rightModeOf; rw [hord]; simp only [h3, ↓reduceIte]
            split_ifs <;> simp
          have hva : v.1 = c.a := by
            have hopp' := hopp; unfold oppMode at hopp'
            simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp'
            rcases hopp' with hv0 | ⟨hva, _⟩; omega; exact hva
          rw [← hva, ← hR]; unfold rightModeOf; rw [hord]; simp only [h3, ↓reduceIte]
          split_ifs <;> rfl
        · simp only [h3, ↓reduceIte]; rw [← hR]; unfold rightModeOf; rw [hord]; simp [h3])⟩
    have hemb_inj : Function.Injective emb := by
      intro ⟨L₁, h1o, h1L, h1R⟩ ⟨L₂, h2o, h2L, h2R⟩ hEq
      have hEq1 := congrArg (fun z => z.1.1) hEq
      have hA := (hcell_embed E_side hE_side u v π L₁ h1o h1L h1R hu1 hdisjE hopp).choose_spec
      have hB := (hcell_embed E_side hE_side u v π L₂ h2o h2L h2R hu1 hdisjE hopp).choose_spec
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
      have hval :=
        congrArg (fun σ : AS ≃ Fin (Fintype.card AS) =>
          (σ (e a)).val) (hA.symm.trans (hEq1.trans hB))
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval
      change (L₁.1 (e.symm (e a))).val = (L₂.1 (e.symm (e a))).val at hval
      rwa [Equiv.symm_apply_apply] at hval
    have hcard_le := Nat.card_le_card_of_injective emb hemb_inj
    rw [Nat.card_eq_fintype_card (α := {L' : LinExt AS // _}), Fintype.card_subtype] at hcard_le
    exact_mod_cast hcard_le
  -- Sum `hfib_le` over `activeIdx` (cells are distinct → fibers are pairwise disjoint!):
  have hact_nd : activeIdx.Nodup := (List.nodup_range).filter _
  have hcell_nodup : (cells.map (·.1)).Nodup := hcell_nodup_top
  have hsum_le : (activeIdx.map fun i => x i).sum ≤
      ∑ i ∈ activeIdx.toFinset,
        ((Finset.univ.filter fun L' : LinExt AS =>
          (lModeAS L', rModeAS L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card : ℝ) := by
    rw [← List.sum_toFinset _ hact_nd]
    exact Finset.sum_le_sum fun i hi => hfib_le i (List.mem_toFinset.1 hi)
  have hdisj_fib : (activeIdx.toFinset : Set Nat).PairwiseDisjoint fun i =>
      Finset.univ.filter fun L' : LinExt AS =>
        (lModeAS L', rModeAS L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
    intro i hi j hj hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_filter]; intro L' _ h1 h2
    have hil : i < cells.length := (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hi)).1)
    have hjl : j < cells.length := (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).1)
    have hEq : (cells.map (·.1))[i]'(by simpa using hil) =
        (cells.map (·.1))[j]'(by simpa using hjl) := by
      have h1' := h1.symm.trans h2
      simpa [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjl] using h1'
    exact hne (congrArg (Fin.val : Fin (cells.map (·.1)).length → Nat)
      ((List.nodup_iff_injective_getElem.1 hcell_nodup)
        (a₁ := ⟨i, by simpa using hil⟩) (a₂ := ⟨j, by simpa using hjl⟩) hEq))
  have htot_nat : ∑ i ∈ activeIdx.toFinset,
      (Finset.univ.filter fun L' : LinExt AS =>
        (lModeAS L', rModeAS L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card ≤
      Nat.card (LinExt AS) := by
    rw [← Finset.card_biUnion hdisj_fib, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have htot_r : ∑ i ∈ activeIdx.toFinset,
      ((Finset.univ.filter fun L' : LinExt AS =>
        (lModeAS L', rModeAS L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card : ℝ) ≤
      (Nat.card (LinExt AS) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast htot_nat
  exact hsum_le.trans htot_r

private lemma rank1_term_eq (isLeft b_opp b_hit : Bool) (d p q r s : Nat) (xv : ℝ) :
    (((if isLeft then
        (q : Int) * (if (b_opp && d == 1) && (b_hit == isLeft) then 1 else 0) -
        (p : Int) * (if b_opp && d == 0 then 1 else 0)
      else
        (s : Int) * (if (b_opp && d == 1) && (b_hit == isLeft) then 1 else 0) -
        (r : Int) * (if b_opp && d == 0 then 1 else 0) : Int) : ℝ)) * xv =
    (if isLeft then
      (q : ℝ) * (if b_opp && d == 1 && b_hit then xv else 0) +
      (-(p : ℝ)) * (if b_opp && d == 0 then xv else 0)
    else
      (s : ℝ) * (if b_opp && d == 1 && !b_hit then xv else 0) +
      (-(r : ℝ)) * (if b_opp && d == 0 then xv else 0)) := by
  cases isLeft <;> cases b_opp <;> cases b_hit <;> rcases d with _ | _ | d <;> simp

/-- **Left-Side Rank-1 Cut Soundness (`c.side = 0`, `c.kind = 1`, `h ≤ 2`)**:
for any valid `Chop c` with `c.side = 0` and `c.kind = 1`, `L_I * L_J ≤ C^2`, hence
`rowDot (rowOf c true desc) x ≤ 0 ∨ rowDot (rowOf c false desc) x ≤ 0`. -/
private lemma rank1_left_cut_sound {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (c : Chop) (hcut : checkCut (getMatch P.aIdx.val) (getMatch P.bIdx.val) c = true)
    (hside : c.side = 0) (hkind : c.kind = 1) :
    let cells := cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val)
    let desc := cells.map (·.1)
    let x : Nat → ℝ := fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2
    rowDot (rowOf c true desc) x ≤ 0 ∨ rowDot (rowOf c false desc) x ≤ 0 := by
  classical
  dsimp only
  generalize hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells
  let desc := cells.map (·.1)
  let x : Nat → ℝ := fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    cellVol P uv.1 uv.2
  unfold checkCut at hcut
  simp only [hside, hkind, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true', List.all_eq_true, List.contains_iff_mem] at hcut
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hv_mem⟩, _⟩, _⟩, _⟩, _⟩, hp⟩, hq⟩, hr⟩, hs⟩, hqs_le⟩ := hcut
  have hdepth_le2 : c.depth ≤ 2 := by
    rcases (mem_localModes_iff P.bIdx (c.a, c.depth)).1 hv_mem with hEq | ⟨_, _, hle⟩
    · have : c.depth = 0 := congrArg Prod.snd hEq; omega
    · exact hle.trans (groups_len_le_two P.bIdx c.a)
  let Q := cutQ3 P c.a c.depth
  let liftD := cutLift3 P c.a c.depth
  let hlift_lt := cutLift3_lt P c.a c.depth
  let E_D : Finset α := lowerDist S
  let I_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
    if c.subset.contains k then cohortSetL P k else ∅
  let J_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
    if !c.subset.contains k then cohortSetL P k else ∅
  let E_I : Finset α := E_D \ I_coh
  let E_J : Finset α := E_D \ J_coh
  have hE_I_sub : E_I ⊆ lowerDist S := Finset.sdiff_subset
  have hE_J_sub : E_J ⊆ lowerDist S := Finset.sdiff_subset
  have hE_union : liftD E_I ∪ liftD E_J = liftD E_D := by
    ext ⟨v⟩
    simp only [Finset.mem_union, liftD, cutLift3, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases v with _ | y
    · simp
    · simp only [E_I, E_J, Finset.mem_sdiff]
      constructor
      · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
      · intro hD
        by_contra hnot; push Not at hnot
        have hI := hnot.1 hD; have hJ := hnot.2 hD
        obtain ⟨k₁, hk₁, h1⟩ := Finset.mem_biUnion.1 hI
        obtain ⟨k₂, hk₂, h2⟩ := Finset.mem_biUnion.1 hJ
        split_ifs at h1 with hc1 <;> [skip; exact False.elim (Finset.notMem_empty _ h1)]
        split_ifs at h2 with hc2 <;> [skip; exact False.elim (Finset.notMem_empty _ h2)]
        have hne : k₁ ≠ k₂ := fun h => by
          subst h; rw [hc1] at hc2; exact Bool.noConfusion hc2
        exact Finset.disjoint_left.1
          (cohortSetL_disj P hne (Finset.mem_range.1 hk₁) (Finset.mem_range.1 hk₂)) h1 h2
  have hprod_Q :
      ((Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_I) (hlift_lt E_I hE_I_sub))) : ℝ) -
        (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_D) (hlift_lt E_D Finset.Subset.rfl))) : ℝ))
          *
      ((Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_J) (hlift_lt E_J hE_J_sub))) : ℝ) -
        (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_D) (hlift_lt E_D Finset.Subset.rfl))) : ℝ))
          ≤
      (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_D) (hlift_lt E_D Finset.Subset.rfl))) : ℝ) ^ 2
        := by
    have hraw := marked_gap_rank1_product (⟨.inl 0⟩ : Q) (liftD E_I) (liftD E_J)
      (hlift_lt E_I hE_I_sub) (hlift_lt E_J hE_J_sub)
    let M : ℝ := ((Fintype.card Q + 1 : ℕ) : ℝ) * (Nat.card (LinExt Q) : ℝ)
    rw [card_linExt_addSlot1 (⟨.inl 0⟩ : Q) (liftD E_I) (hlift_lt E_I hE_I_sub),
      card_linExt_addSlot1 (⟨.inl 0⟩ : Q) (liftD E_J) (hlift_lt E_J hE_J_sub),
      card_linExt_addSlot1 (⟨.inl 0⟩ : Q) (liftD E_D) (hlift_lt E_D Finset.Subset.rfl),
      ← hE_union]
    have hfac : (M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I)) -
          M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) *
        (M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_J)) -
          M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) =
        M ^ 2 * ((polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I)) -
            polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) *
          (polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_J)) -
            polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J)))) := by ring
    have hrhs : (M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) ^ 2 =
        M ^ 2 * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J)) ^ 2 := by ring
    change (M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I)) -
          M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) *
        (M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_J)) -
          M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) ≤
        (M * polyExpect (gap (⟨.inl 0⟩ : Q) (liftD E_I ∪ liftD E_J))) ^ 2
    rw [hfac, hrhs]
    exact mul_le_mul_of_nonneg_left hraw (sq_nonneg M)
  let C_sum : ℝ := ((List.range cells.length).map fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    if oppMode c.a c.depth uv.2 && uv.1.2 == 0 then x i else 0).sum
  let LI_sum : ℝ := ((List.range cells.length).map fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    if oppMode c.a c.depth uv.2 && uv.1.2 == 1 && c.subset.contains uv.1.1 then x i else 0).sum
  let LJ_sum : ℝ := ((List.range cells.length).map fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    if oppMode c.a c.depth uv.2 && uv.1.2 == 1 && !c.subset.contains uv.1.1 then x i else 0).sum
  have hC_eq : (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_D)
      (hlift_lt E_D Finset.Subset.rfl))) : ℝ) = C_sum :=
    rank1_C_eq P c hv_mem hdepth_le2 cells hcells_eq
  have hI_le : LI_sum ≤
      (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_I) (hlift_lt E_I hE_I_sub))) : ℝ) -
        C_sum := by
    have h1 : C_sum + LI_sum ≤
        (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_I) (hlift_lt E_I hE_I_sub))) : ℝ) :=
      rank1_side_le P c hdepth_le2 cells hcells_eq true
    linarith only [h1]
  have hJ_le : LJ_sum ≤
      (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_J) (hlift_lt E_J hE_J_sub))) : ℝ) -
        C_sum := by
    have h1 : C_sum + LJ_sum ≤
        (Nat.card (LinExt (AddSlot1 Q ⟨.inl 0⟩ (liftD E_J) (hlift_lt E_J hE_J_sub))) : ℝ) :=
      rank1_side_le P c hdepth_le2 cells hcells_eq false
    linarith only [h1]
  have hLI_nn : 0 ≤ LI_sum := List.sum_nonneg fun y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    dsimp only; split_ifs; exact cellVol_nonneg P _ _; exact le_rfl
  have hLJ_nn : 0 ≤ LJ_sum := List.sum_nonneg fun y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    dsimp only; split_ifs; exact cellVol_nonneg P _ _; exact le_rfl
  have hC_nn : 0 ≤ C_sum := List.sum_nonneg fun y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    dsimp only; split_ifs; exact cellVol_nonneg P _ _; exact le_rfl
  have hLILJ : LI_sum * LJ_sum ≤ C_sum ^ 2 := by
    rw [hC_eq] at hprod_Q
    exact (mul_le_mul hI_le hJ_le hLJ_nn (hLI_nn.trans hI_le)).trans hprod_Q
  -- Match `rowDot (rowOf c true desc) x` with `c.q * LI_sum - c.p * C_sum` and `false` with `c.s *
  -- LJ_sum - c.r * C_sum`!
  have hrow_eq : ∀ isLeft : Bool,
      rowDot (rowOf c isLeft desc) x =
        if isLeft then (c.q : ℝ) * LI_sum - (c.p : ℝ) * C_sum
        else (c.s : ℝ) * LJ_sum - (c.r : ℝ) * C_sum := by
    intro isLeft
    unfold rowDot rowOf
    have hlen : (desc.map fun _ => (0 : Int)).length = cells.length := by simp [desc]
    simp only [List.length_map, desc]
    have hsub : ∀ i ∈ List.range cells.length,
        (((desc.map fun (a1, a2) =>
          let (k, d) := if c.side == 0 then a1 else a2
          let (l, e) := if c.side == 0 then a2 else a1
          let opp := e == 0 || (l == c.a && e ≤ c.depth)
          let base : Int := if opp && d == 0 then 1 else 0
          let eligible := opp && (if c.kind == 1 then d == 1 else d > 0)
          let hit := c.subset.contains k
          let exc : Int := if eligible && hit == isLeft then 1 else 0
          let total := if c.kind == 2 then exc + base else exc
          if isLeft then (c.q : Int) * total - (c.p : Int) * base
          else (c.s : Int) * total - (c.r : Int) * base)[i]?.getD 0 : Int) : ℝ) * x i =
        (if isLeft then
          (c.q : ℝ) * (if oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
              (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 1 &&
              c.subset.contains (cells[i]?.getD (((99, 0), (99, 0)), 0,
                [])).1.1.1 then x i else 0) +
          (-(c.p : ℝ)) * (if oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
              (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 0 then x i else 0)
        else
          (c.s : ℝ) * (if oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
              (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 1 &&
              !c.subset.contains (cells[i]?.getD (((99, 0), (99, 0)), 0,
                [])).1.1.1 then x i else 0) +
          (-(c.r : ℝ)) * (if oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
              (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 0 then x i else 0)) := by
      intro i hi
      have hil := List.mem_range.1 hi
      have hget : desc[i]? = some (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
        simp [desc, List.getElem?_map, List.getElem?_eq_getElem hil]
      simp only [List.getElem?_map, hget, Option.map_some, Option.getD_some, hside, hkind,
        beq_self_eq_true, ↓reduceIte, show (1 == 2) = false by decide, Bool.false_eq_true]
      exact rank1_term_eq isLeft
        (oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2)
        (c.subset.contains (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.1)
        (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 c.p c.q c.r c.s (x i)
    have hsum_add : ∀ (l : List Nat) (f1 f2 : Nat → ℝ),
        (l.map fun i => f1 i + f2 i).sum = (l.map f1).sum + (l.map f2).sum := by
      intro l f1 f2; induction l with
      | nil => simp
      | cons a tl ih => simp [ih]; ring
    have hsum_mul : ∀ (l : List Nat) (k : ℝ) (f1 : Nat → ℝ),
        (l.map fun i => k * f1 i).sum = k * (l.map f1).sum := by
      intro l k f1; induction l with
      | nil => simp
      | cons a tl ih => simp [ih]; ring
    rw [List.map_congr_left hsub]
    cases isLeft <;>
      simp only [↓reduceIte, Bool.false_eq_true, hsum_add, hsum_mul] <;> ring
  rw [hrow_eq true, hrow_eq false]; simp only [↓reduceIte, Bool.false_eq_true]
  by_contra hnot; push Not at hnot
  have hpR : (0 : ℝ) < (c.p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (c.q : ℝ) := by exact_mod_cast hq
  have hrR : (0 : ℝ) < (c.r : ℝ) := by exact_mod_cast hr
  have hsR : (0 : ℝ) < (c.s : ℝ) := by exact_mod_cast hs
  have hqsR : (c.q : ℝ) * (c.s : ℝ) ≤ (c.p : ℝ) * (c.r : ℝ) := by exact_mod_cast hqs_le
  have h1 : (c.p : ℝ) * C_sum < (c.q : ℝ) * LI_sum := by linarith only [hnot.1]
  have h2 : (c.r : ℝ) * C_sum < (c.s : ℝ) * LJ_sum := by linarith only [hnot.2]
  have hmul : ((c.p : ℝ) * C_sum) * ((c.r : ℝ) * C_sum) <
    ((c.q : ℝ) * LI_sum) * ((c.s : ℝ) * LJ_sum) :=
    mul_lt_mul'' h1 h2 (mul_nonneg hpR.le hC_nn) (mul_nonneg hrR.le hC_nn)
  have hbound : ((c.q : ℝ) * LI_sum) * ((c.s : ℝ) * LJ_sum) ≤
    ((c.q : ℝ) * (c.s : ℝ)) * C_sum ^ 2 := by
    have : ((c.q : ℝ) * LI_sum) * ((c.s : ℝ) * LJ_sum) =
      ((c.q : ℝ) * (c.s : ℝ)) * (LI_sum * LJ_sum) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hLILJ (mul_pos hqR hsR).le
  have hpr : ((c.q : ℝ) * (c.s : ℝ)) * C_sum ^ 2 ≤ ((c.p : ℝ) * (c.r : ℝ)) * C_sum ^ 2 :=
    mul_le_mul_of_nonneg_right hqsR (sq_nonneg C_sum)
  have hrew : ((c.p : ℝ) * C_sum) * ((c.r : ℝ) * C_sum) =
    ((c.p : ℝ) * (c.r : ℝ)) * C_sum ^ 2 := by ring
  linarith only [hmul, hbound, hpr, hrew]

private abbrev cutQ2 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) :=
  DisjSlot2Base S P.hS (cutERCoh P ca cdepth) (cutERCoh_sub P ca cdepth)
    (cutERCoh_down P ca cdepth) cdepth

private noncomputable abbrev cutLift2 {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (E : Finset α) : Finset (cutQ2 P ca cdepth) :=
  @Finset.filter _ (fun q : cutQ2 P ca cdepth =>
    match q.val with | .inl _ => False | .inr y => y.1 ∈ E) (Classical.decPred _) Finset.univ

private lemma cutLift2_lt {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (E : Finset α) (hE : E ⊆ lowerDist S) :
    ∀ q ∈ cutLift2 P ca cdepth E, q < (⟨.inl 0⟩ : cutQ2 P ca cdepth) := by
  intro ⟨v⟩ hq
  simp only [cutLift2, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  rcases v with _ | y
  · exact False.elim hq
  · exact hE hq

private abbrev cutSlot2Equiv {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (E : Finset (cutQ2 P ca cdepth))
    (hE : ∀ q ∈ E, q < (⟨.inl 0⟩ : cutQ2 P ca cdepth)) (π : Equiv.Perm (Fin 4)) :
    α ≃ AddSlot2 (cutQ2 P ca cdepth) ⟨.inl 0⟩ E E Finset.Subset.rfl hE :=
  { toFun := fun a =>
      if ha : a ∈ S then
        match (π.symm (f.symm ⟨a, ha⟩)).val with
        | 0 => ⟨.inl 0⟩
        | 1 => ⟨.inl 1⟩
        | 2 => ⟨.inr ⟨.inl 0⟩⟩
        | _ => ⟨.inr ⟨.inl 1⟩⟩
      else ⟨.inr ⟨.inr ⟨a, ha⟩⟩⟩
    invFun := fun q =>
      match q.val with
      | .inl 0 => (f (π 0)).1
      | .inl 1 => (f (π 1)).1
      | .inr ⟨.inl i⟩ => (f (π ⟨i.val + 2, by omega⟩)).1
      | .inr ⟨.inr y⟩ => y.1
    left_inv := fun a => by
      by_cases ha : a ∈ S
      · simp only [ha, ↓reduceDIte]
        generalize hk : π.symm (f.symm ⟨a, ha⟩) = k
        have ha_eq : (f (π k)).1 = a := by rw [← hk]; simp
        fin_cases k <;> simpa using ha_eq
      · simp [ha]
    right_inv := fun ⟨v⟩ => by
      rcases v with i | ⟨j | ⟨y, hy⟩⟩
      · fin_cases i <;> simp [(f _).2]
      · fin_cases j <;> simp [(f _).2]
      · simp [hy] }

private lemma cutSlot2_embed {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (ca cdepth : Nat) (hdepth_le1 : cdepth ≤ 1)
    (E : Finset α) (hE : E ⊆ lowerDist S) (u v : LocalMode)
    (π : Equiv.Perm (Fin 4)) (L : LinExt α)
    (hord : ordOf4 f L = π) (hL : leftModeOf P L = u) (hR : rightModeOf P L = v)
    (hdisjE : u.2 > 0 → Disjoint E (cohortSetL P u.1))
    (hopp : oppMode ca cdepth v = true) :
    ∃ L' : LinExt (AddSlot2 (cutQ2 P ca cdepth) ⟨.inl 0⟩
        (cutLift2 P ca cdepth E) (cutLift2 P ca cdepth E)
        Finset.Subset.rfl (cutLift2_lt P ca cdepth E hE)),
      L'.1 = ((cutSlot2Equiv P ca cdepth (cutLift2 P ca cdepth E)
          (cutLift2_lt P ca cdepth E hE) π).symm.trans L.1).trans
        (finCongr (Fintype.card_congr (cutSlot2Equiv P ca cdepth (cutLift2 P ca cdepth E)
          (cutLift2_lt P ca cdepth E hE) π))) := by
  have hLprops := leftModeOf_props P L
  have hRprops := rightModeOf_props P L
  simp only [hord, hL] at hLprops
  simp only [hord, hR] at hRprops
  have hord_mono := (ordOf4_spec f L π).1 hord
  let e := cutSlot2Equiv P ca cdepth (cutLift2 P ca cdepth E) (cutLift2_lt P ca cdepth E hE) π
  have hv_le1 : v.2 ≤ 1 := by
    unfold oppMode at hopp
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
    rcases hopp with h0 | ⟨_, hle⟩; omega; omega
  have hD_s2 : ∀ d ∈ lowerDist S, L.Before d (f (π 2)).1 := fun d hd => by
    rw [← hord]; exact lowerDist_before_slot2 P L hd
  have hs2_U : ∀ y ∈ upperDist S, L.Before (f (π 2)).1 y := by
    intro y hy
    have h1' := hRprops.2.2.1 y hy (by omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hv_le1 with hv0 | hv1
    · have h3' : L.Before (f (π 3)).1 y := by simpa [hv0] using h1'
      exact L.before_trans (hord_mono 2 3 (by decide)) h3'
    · simpa [hv1] using h1'
  have hE_bef_s0 : ∀ d ∈ E, L.Before d (f (π 0)).1 := by
    intro d hdE
    by_cases hu0 : u.2 = 0
    · simpa [hu0] using hLprops.2.2.1 d (hE hdE) (by omega)
    · by_contra hnot
      have hne : d ≠ (f (π 0)).1 := fun h => (mem_lowerDist.1 (hE hdE)).1 (h ▸ (f (π 0)).2)
      have hgt : L.Before (f (π 0)).1 d := (L.before_or_before hne).resolve_left hnot
      exact Finset.disjoint_left.1 (hdisjE (by omega)) hdE (hLprops.2.2.2 d (hE hdE) hgt)
  refine ⟨⟨(e.symm.trans L.1).trans (finCongr (Fintype.card_congr e)), ?_⟩, rfl⟩
  intro ⟨va⟩ ⟨vb⟩ hab
  change (L.1 (e.symm ⟨va⟩)).val < (L.1 (e.symm ⟨vb⟩)).val
  have hq_lt : ∀ (a b : cutQ2 P ca cdepth),
      a < b → L.Before (e.symm ⟨.inr a⟩) (e.symm ⟨.inr b⟩) := by
    intro ⟨qa⟩ ⟨qb⟩ hqab
    rcases qa with ia | xa <;> rcases qb with ib | xb
    · exact hord_mono ⟨ia.val + 2, by omega⟩ ⟨ib.val + 2, by omega⟩
        (Fin.lt_def.2 (by dsimp; have : ia.val < ib.val := hqab; omega))
    · have hyU : xb.1 ∈ upperDist S := hqab.1
      by_cases hcoh : xb.1 ∈ cutERCoh P ca cdepth
      · have hile : ia.val ≤ 1 - cdepth := hqab.2 hcoh
        have h1' : L.Before (f (π ⟨3 - v.2, by omega⟩)).1 xb.1 := hRprops.2.2.1 xb.1 hyU (by omega)
        have hle_v : v.2 ≤ cdepth := by
          unfold oppMode at hopp
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
          rcases hopp with h0 | ⟨_, hle⟩; omega; exact hle
        have hle_slot : ia.val + 2 ≤ 3 - v.2 := by omega
        have hia2 : ia.val + 2 < 4 := by have := ia.isLt; omega
        rcases eq_or_lt_of_le hle_slot with hEq | hlt
        · have heq' : (⟨ia.val + 2, hia2⟩ : Fin 4) = ⟨3 - v.2, by omega⟩ := Fin.ext hEq
          change L.Before (f (π ⟨ia.val + 2, hia2⟩)).1 xb.1; rwa [heq']
        · exact L.before_trans (hord_mono ⟨ia.val + 2, hia2⟩ ⟨3 - v.2, by omega⟩
            (Fin.lt_def.2 hlt)) h1'
      · have h3U : L.Before (f (π 3)).1 xb.1 := by
          by_contra hnot
          have hne : (f (π 3)).1 ≠ xb.1 := fun h => xb.2 (h ▸ (f (π 3)).2)
          have hbef : L.Before xb.1 (f (π 3)).1 := (L.before_or_before hne).resolve_left hnot
          have hmem_v : xb.1 ∈ cohortSetR P v.1 := hRprops.2.2.2 xb.1 hyU hbef
          have hvpos : 1 ≤ v.2 := by
            by_contra hv0; push Not at hv0
            have hv0' : v.2 = 0 := by omega
            have h3' := hRprops.2.2.1 xb.1 hyU (by omega)
            simp only [hv0', Nat.sub_zero] at h3'; exact L.before_asymm hbef h3'
          unfold oppMode at hopp
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
          rcases hopp with h0 | ⟨hva, hle⟩; omega
          have hdep_ne : cdepth ≠ 0 := by omega
          exact hcoh (by dsimp only [cutERCoh]; simp only [hdep_ne, ↓reduceIte]; rwa [← hva])
        fin_cases ia
        · exact L.before_trans (hord_mono 2 3 (by decide)) h3U
        · exact h3U
    · have h2' := hD_s2 xa.1 hqab
      fin_cases ib
      · exact h2'
      · exact L.before_trans h2' (hord_mono 2 3 (by decide))
    · rcases hqab with hlt | ⟨hD, hU⟩
      · exact L.2 hlt
      · exact L.before_trans (hD_s2 xa.1 hD) (hs2_U xb.1 hU)
  have hq_le : ∀ (a b : cutQ2 P ca cdepth),
      a ≤ b → L.1 (e.symm ⟨.inr a⟩) ≤ L.1 (e.symm ⟨.inr b⟩) := by
    intro a b hab'; rcases eq_or_lt_of_le hab' with rfl | hlt; exact le_rfl
    exact (hq_lt a b hlt).le
  rcases va with ia | qa <;> rcases vb with ib | qb
  · fin_cases ia <;> fin_cases ib
    · exact False.elim hab
    · exact hord_mono 0 1 (by decide)
    · exact False.elim hab
    · exact False.elim hab
  · fin_cases ia
    · exact lt_of_lt_of_le (hord_mono 0 2 (by decide)) (hq_le ⟨.inl 0⟩ qb hab)
    · exact lt_of_lt_of_le (hord_mono 1 2 (by decide)) (hq_le ⟨.inl 0⟩ qb hab)
  · fin_cases ib
    · obtain ⟨qd, hqd, hle⟩ := hab
      simp only [cutLift2, Finset.mem_filter, Finset.mem_univ, true_and] at hqd
      rcases qd with ⟨_ | yd⟩
      · exact False.elim hqd
      · exact lt_of_le_of_lt (hq_le qa ⟨.inr yd⟩ hle) (hE_bef_s0 yd.1 hqd)
    · obtain ⟨qd, hqd, hle⟩ := hab
      simp only [cutLift2, Finset.mem_filter, Finset.mem_univ, true_and] at hqd
      rcases qd with ⟨_ | yd⟩
      · exact False.elim hqd
      · exact lt_of_le_of_lt (hq_le qa ⟨.inr yd⟩ hle)
          (L.before_trans (hE_bef_s0 yd.1 hqd) (hord_mono 0 1 (by decide)))
  · exact hq_lt qa qb hab

/-- Exact count of `AddSlot2 (cutQ2 P c.a c.depth) ⟨.inl 0⟩ (cutLift2 ... (lowerDist S)) ...`
equals `C_sum`. -/
private lemma rank2_WD_eq {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) (c : Chop)
    (hv_mem : (c.a, c.depth) ∈ localModes (groups (getMatch P.bIdx.val)))
    (hdepth_le1 : c.depth ≤ 1)
    (cells : List ((LocalMode × LocalMode) × Nat × List Int))
    (hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells) :
    (Nat.card (LinExt (AddSlot2 (cutQ2 P c.a c.depth) ⟨.inl 0⟩
      (cutLift2 P c.a c.depth (lowerDist S)) (cutLift2 P c.a c.depth (lowerDist S))
      Finset.Subset.rfl (cutLift2_lt P c.a c.depth (lowerDist S) Finset.Subset.rfl))) : ℝ) =
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode c.a c.depth uv.2 && uv.1.2 == 0 then cellVol P uv.1 uv.2 else 0).sum := by
  classical
  have hcell_nodup_top : (cells.map (·.1)).Nodup := by
    rw [← hcells_eq]; exact cellRows_map_fst_nodup P.aIdx P.bIdx
  have hcell_modes_top : ∀ ci ∈ cells,
      ci.1.1 ∈ localModes (groups (getMatch P.aIdx.val)) ∧
      ci.1.2 ∈ localModes (groups (getMatch P.bIdx.val)) ∧
      0 < (extOrders.filter fun o => acceptsLocal (groups (getMatch P.aIdx.val)) ci.1.1 o &&
        acceptsLocal (groups (getMatch P.bIdx.val)) ci.1.2 o.reverse).length := by
    rw [← hcells_eq]; intro ci hci; exact mem_cellRows_modes _ _ hci
  have hcell_ex_top : ∀ v ∈ localModes (groups (getMatch P.bIdx.val)),
      ∃ n s, (((99, 0), v), n, s) ∈ cells := by
    rw [← hcells_eq]; intro v hv
    obtain ⟨π, haccL, haccR⟩ := exists_perm_of_depth0_left P.aIdx P.bIdx v hv
    exact exists_mem_cellRows_of_perm _ _ ((mem_localModes_iff P.aIdx _).2 (Or.inl rfl))
      hv haccL haccR
  let ER_coh := cutERCoh P c.a c.depth
  let Q2 := cutQ2 P c.a c.depth
  let liftD := cutLift2 P c.a c.depth
  let hlift_lt := cutLift2_lt P c.a c.depth
  let slot2Equiv := cutSlot2Equiv P c.a c.depth
  let hcell2_embed := cutSlot2_embed P c.a c.depth hdepth_le1
  let E_D : Finset α := lowerDist S
  let AD2 :=
    AddSlot2 Q2 ⟨.inl 0⟩ (liftD E_D) (liftD E_D) Finset.Subset.rfl (hlift_lt E_D Finset.Subset.rfl)
  let _ : Fintype (LinExt AD2) := Fintype.ofFinite _
  let rMode2 (L' : LinExt AD2) : LocalMode :=
    if ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧ L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩ then
      (c.a, 1)
    else (99, 0)
  have hcell_nodup : (cells.map (·.1)).Nodup := hcell_nodup_top
  have hfib_eq : ∀ v : LocalMode, v ∈ localModes (groups (getMatch P.bIdx.val)) →
      oppMode c.a c.depth v = true →
      (Nat.card {L' : LinExt AD2 // rMode2 L' = v} : ℝ) = cellVol P (99, 0) v := by
    intro v hv hopp
    have hv_le1 : v.2 ≤ 1 := by
      unfold oppMode at hopp
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
      rcases hopp with h0 | ⟨_, hle⟩ <;> omega
    obtain ⟨π, hacc⟩ := exists_perm_of_depth0_left P.aIdx P.bIdx v hv
    rw [cellVol_eq_card P ((mem_localModes_iff P.aIdx _).2 (Or.inl rfl)) hv hacc]
    let e := slot2Equiv (liftD E_D) (hlift_lt E_D Finset.Subset.rfl) π
    have hcard_e := Fintype.card_congr e
    have hbi : Nat.card {L' : LinExt AD2 // rMode2 L' = v} =
        Nat.card {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧
          rightModeOf P L = v} := by
      let toF : {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧ rightModeOf P L = v} →
          {L' : LinExt AD2 // rMode2 L' = v} := fun ⟨L, hord, hL, hR⟩ =>
        let h :=
          hcell2_embed E_D Finset.Subset.rfl (99, 0) v π L hord hL hR (fun h => by omega) hopp
        ⟨h.choose, by
          have hL'eq := h.choose_spec
          have hiff3 : (∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
              h.choose.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩) ↔
              (∃ u ∈ upperDist S, L.Before u (f (π 3)).1) := by
            constructor
            · rintro ⟨u, hu, hlt⟩
              refine ⟨u.1, hu, ?_⟩
              change (h.choose.1 ⟨.inr ⟨.inr u⟩⟩).val < (h.choose.1 ⟨.inr ⟨.inl 1⟩⟩).val at hlt
              rw [hL'eq] at hlt; exact hlt
            · rintro ⟨u, hu, hlt⟩
              refine ⟨⟨u, (mem_upperDist.1 hu).1⟩, hu, ?_⟩
              change (h.choose.1 ⟨.inr ⟨.inr ⟨u, _⟩⟩⟩).val < (h.choose.1 ⟨.inr ⟨.inl 1⟩⟩).val
              rw [hL'eq]; exact hlt
          unfold rMode2; simp only [hiff3]
          by_cases h3 : ∃ u ∈ upperDist S, L.Before u (f (π 3)).1
          · simp only [h3, ↓reduceIte]
            have hvpos : 1 ≤ v.2 := by
              rw [← hR]; unfold rightModeOf; rw [hord]; simp only [h3, ↓reduceIte]
              split_ifs <;> simp
            have hva : v.1 = c.a := by
              unfold oppMode at hopp
              simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp
              rcases hopp with h0 | ⟨hva, _⟩; omega; exact hva
            exact Prod.ext hva.symm (by omega)
          · simp only [h3, ↓reduceIte]; rw [← hR]; unfold rightModeOf; rw [hord]; simp [h3]⟩
      let invF : {L' : LinExt AD2 // rMode2 L' = v} →
          {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧ rightModeOf P L = v} :=
        fun ⟨L', hrv⟩ =>
              let L : LinExt α := ⟨(e.trans L'.1).trans (finCongr hcard_e.symm), by
                intro a b hab
                change (L'.1 (e a)).val < (L'.1 (e b)).val
                by_cases ha : a ∈ S
                · by_cases hb : b ∈ S
                  · exact False.elim (P.hS.not_le ha hb hab.ne hab.le)
                  · have hbU : b ∈ upperDist S := mem_upperDist.2 ⟨hb, a, ha, hab⟩
                    obtain ⟨k, hk⟩ : ∃ k : Fin 4, π.symm (f.symm ⟨a, ha⟩) = k := ⟨_, rfl⟩
                    have hak : (f (π k)).1 = a := by rw [← hk]; simp
                    have hea_k : e a =
                        match k.val with
                        | 0 => ⟨.inl 0⟩
                        | 1 => ⟨.inl 1⟩
                        | 2 => ⟨.inr ⟨.inl 0⟩⟩
                        | _ => ⟨.inr ⟨.inl 1⟩⟩ := by
                      simp [e, slot2Equiv, ha, hk]
                    have heb : e b = ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ := by simp [e, slot2Equiv, hb]
                    rw [heb]
                    by_cases hcoh : b ∈ ER_coh
                    · have hdep_ne : c.depth ≠ 0 := by
                        intro h0; dsimp only [ER_coh, cutERCoh] at hcoh; simp [h0] at hcoh
                      have hb_coh : b ∈ cohortSetR P c.a := by
                        dsimp only [ER_coh, cutERCoh] at hcoh; simpa [hdep_ne] using hcoh
                      by_cases hle_v : k.val ≤ 3 - v.2
                      · by_cases hv0 : v.2 = 0
                        · have hnot3 : ¬ L'.Before ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ ⟨.inr ⟨.inl 1⟩⟩ := by
                            intro hlt
                            have : (rMode2 L').2 = 1 := by
                              unfold rMode2
                              have hex : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                                  L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩ := ⟨⟨b, hb⟩, hbU, hlt⟩
                              simp [hex]
                            rw [hrv] at this; omega
                          have hne3 : (⟨.inr ⟨.inl 1⟩⟩ : AD2) ≠ ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ := by
                            intro h; cases h
                          have hbef3 := (L'.before_or_before hne3).resolve_right hnot3
                          have hle_ea : L'.1 (e a) ≤ L'.1 ⟨.inr ⟨.inl 1⟩⟩ := by
                            rw [hea_k]
                            fin_cases k
                            · exact (L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                                Or.inr (show (0 : Fin 2) < 1 by decide))).le
                            · exact (L'.2 (show (⟨.inl 1⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                                Or.inr (show (0 : Fin 2) < 1 by decide))).le
                            · exact (L'.2 (show (⟨.inr ⟨.inl 0⟩⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                                show (0 : Fin 2) < 1 by decide)).le
                            · exact le_rfl
                          exact lt_of_le_of_lt hle_ea hbef3
                        · have hv1 : v.2 = 1 := by omega
                          have hbef2 : L'.Before ⟨.inr ⟨.inl 0⟩⟩ ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ :=
                            L'.2 (show (⟨.inr ⟨.inl 0⟩⟩ : AD2) < ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ from
                              ⟨hbU, fun _ => by omega⟩)
                          have hle_ea : L'.1 (e a) ≤ L'.1 ⟨.inr ⟨.inl 0⟩⟩ := by
                            rw [hea_k]
                            fin_cases k
                            · exact (L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 0⟩⟩ from
                                Or.inl rfl)).le
                            · exact (L'.2 (show (⟨.inl 1⟩ : AD2) < ⟨.inr ⟨.inl 0⟩⟩ from
                                Or.inl rfl)).le
                            · exact le_rfl
                            · dsimp at hle_v; omega
                          exact lt_of_le_of_lt hle_ea hbef2
                      · push Not at hle_v
                        exfalso
                        have hv1 : v.2 = 1 := by omega
                        have hk3 : k = 3 := Fin.ext (by have := k.isLt; omega)
                        have hva : v.1 = c.a := by
                          unfold oppMode at hopp
                          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                            decide_eq_true_eq] at hopp
                          rcases hopp with h0 | ⟨hva, _⟩; omega; exact hva
                        have haccR := hacc.2; unfold acceptsLocal permToList at haccR
                        rw [hv1] at haccR; simp only [List.reverse_cons, List.reverse_nil,
                          List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero,
                          List.all_cons, List.all_nil, Bool.and_true,
                            List.contains_iff_mem] at haccR
                        have hom : (f (π 3)).1 ∈ omissionSet S b :=
                          ((Finset.mem_filter.1 hb_coh).2.2 (π 3)).2 (hva ▸ haccR)
                        rw [← hk3, hak] at hom
                        exact (mem_omissionSet.1 hom).2.2 hab.le
                    · have hlt3 : (⟨.inr ⟨.inl 1⟩⟩ : AD2) < ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ :=
                        ⟨hbU, fun hc => False.elim (hcoh hc)⟩
                      have hle_ea : L'.1 (e a) ≤ L'.1 ⟨.inr ⟨.inl 1⟩⟩ := by
                        rw [hea_k]
                        fin_cases k
                        · exact (L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                            Or.inr (show (0 : Fin 2) < 1 by decide))).le
                        · exact (L'.2 (show (⟨.inl 1⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                            Or.inr (show (0 : Fin 2) < 1 by decide))).le
                        · exact (L'.2 (show (⟨.inr ⟨.inl 0⟩⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                            show (0 : Fin 2) < 1 by decide)).le
                        · exact le_rfl
                      exact lt_of_le_of_lt hle_ea (L'.2 hlt3)
                · by_cases hb : b ∈ S
                  · have haD : a ∈ lowerDist S := mem_lowerDist.2 ⟨ha, b, hb, hab⟩
                    have hea : e a = ⟨.inr ⟨.inr ⟨a, ha⟩⟩⟩ := by simp [e, slot2Equiv, ha]
                    rw [hea]
                    have hlt0 : (⟨.inr ⟨.inr ⟨a, ha⟩⟩⟩ : AD2) < ⟨.inl 0⟩ :=
                      ⟨⟨.inr ⟨a, ha⟩⟩, by simp [liftD, E_D, haD], le_rfl⟩
                    obtain ⟨k, hk⟩ : ∃ k : Fin 4, π.symm (f.symm ⟨b, hb⟩) = k := ⟨_, rfl⟩
                    have heb_k : e b =
                        match k.val with
                        | 0 => ⟨.inl 0⟩
                        | 1 => ⟨.inl 1⟩
                        | 2 => ⟨.inr ⟨.inl 0⟩⟩
                        | _ => ⟨.inr ⟨.inl 1⟩⟩ := by
                      simp [e, slot2Equiv, hb, hk]
                    have hle_eb : L'.1 ⟨.inl 0⟩ ≤ L'.1 (e b) := by
                      rw [heb_k]
                      fin_cases k
                      · exact le_rfl
                      · exact (L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inl 1⟩ from trivial)).le
                      · exact (L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 0⟩⟩ from Or.inl rfl)).le
                      · exact (L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                          Or.inr (show (0 : Fin 2) < 1 by decide))).le
                    exact lt_of_lt_of_le (L'.2 hlt0) hle_eb
                  · have hea : e a = ⟨.inr ⟨.inr ⟨a, ha⟩⟩⟩ := by simp [e, slot2Equiv, ha]
                    have heb : e b = ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ := by simp [e, slot2Equiv, hb]
                    rw [hea, heb]
                    exact L'.2 (show (⟨.inr ⟨.inr ⟨a, ha⟩⟩⟩ : AD2) < ⟨.inr ⟨.inr ⟨b, hb⟩⟩⟩ from
                      Or.inl hab)⟩
              have he_slot : ∀ j : Fin 4, e (f (π j)).1 =
                  match j.val with
                  | 0 => ⟨.inl 0⟩
                  | 1 => ⟨.inl 1⟩
                  | 2 => ⟨.inr ⟨.inl 0⟩⟩
                  | _ => ⟨.inr ⟨.inl 1⟩⟩ := by
                intro j; simp [e, slot2Equiv, (f (π j)).2]
              have he_notS : ∀ (y : α) (hy : y ∉ S), e y = ⟨.inr ⟨.inr ⟨y, hy⟩⟩⟩ := fun y hy => by
                simp [e, slot2Equiv, hy]
              have hordL : ordOf4 f L = π := (ordOf4_spec f L π).2 fun k m hkm => by
                change (L'.1 (e (f (π k)).1)).val < (L'.1 (e (f (π m)).1)).val
                rw [he_slot k, he_slot m]
                fin_cases k <;> fin_cases m <;> (try exact False.elim (by revert hkm; decide))
                · exact L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inl 1⟩ from trivial)
                · exact L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 0⟩⟩ from Or.inl rfl)
                · exact L'.2 (show (⟨.inl 0⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                    Or.inr (show (0 : Fin 2) < 1 by decide))
                · exact L'.2 (show (⟨.inl 1⟩ : AD2) < ⟨.inr ⟨.inl 0⟩⟩ from Or.inl rfl)
                · exact L'.2 (show (⟨.inl 1⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                    Or.inr (show (0 : Fin 2) < 1 by decide))
                · exact L'.2 (show (⟨.inr ⟨.inl 0⟩⟩ : AD2) < ⟨.inr ⟨.inl 1⟩⟩ from
                    show (0 : Fin 2) < 1 by decide)
              have hLL : leftModeOf P L = (99, 0) := by
                unfold leftModeOf; rw [hordL]
                have hno : ¬ ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d := by
                  rintro ⟨d, hd, hlt⟩
                  have hdnot := (mem_lowerDist.1 hd).1
                  have hbef : L'.Before ⟨.inr ⟨.inr ⟨d, hdnot⟩⟩⟩ ⟨.inl 0⟩ :=
                    L'.2 ⟨⟨.inr ⟨d, hdnot⟩⟩, by simp [liftD, E_D, hd], le_rfl⟩
                  have hlt' : L'.Before ⟨.inl 0⟩ ⟨.inr ⟨.inr ⟨d, hdnot⟩⟩⟩ := by
                    change (L'.1 (e (f (π 0)).1)).val < (L'.1 (e d)).val at hlt
                    rw [he_slot 0, he_notS d hdnot] at hlt; exact hlt
                  exact L'.before_asymm hbef hlt'
                simp [hno]
              have hRL : rightModeOf P L = v := by
                have hno2 : ¬ ∃ u ∈ upperDist S, L.Before u (f (π 2)).1 := by
                  rintro ⟨u, hu, hlt⟩
                  have hunot := (mem_upperDist.1 hu).1
                  have hbef : L'.Before ⟨.inr ⟨.inl 0⟩⟩ ⟨.inr ⟨.inr ⟨u, hunot⟩⟩⟩ :=
                    L'.2 (show (⟨.inr ⟨.inl 0⟩⟩ : AD2) < ⟨.inr ⟨.inr ⟨u, hunot⟩⟩⟩ from
                      ⟨hu, fun _ => by omega⟩)
                  have hlt' : L'.Before ⟨.inr ⟨.inr ⟨u, hunot⟩⟩⟩ ⟨.inr ⟨.inl 0⟩⟩ := by
                    change (L'.1 (e u)).val < (L'.1 (e (f (π 2)).1)).val at hlt
                    rw [he_notS u hunot, he_slot 2] at hlt; exact hlt
                  exact L'.before_asymm hbef hlt'
                have hiff3 : (∃ u ∈ upperDist S, L.Before u (f (π 3)).1) ↔
                    (∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                      L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩) := by
                  constructor
                  · rintro ⟨u, hu, hlt⟩
                    have hunot := (mem_upperDist.1 hu).1
                    refine ⟨⟨u, hunot⟩, hu, ?_⟩
                    change (L'.1 (e u)).val < (L'.1 (e (f (π 3)).1)).val at hlt
                    rw [he_notS u hunot, he_slot 3] at hlt; exact hlt
                  · rintro ⟨u, hu, hlt⟩
                    refine ⟨u.1, hu, ?_⟩
                    change (L'.1 (e u.1)).val < (L'.1 (e (f (π 3)).1)).val
                    rw [he_notS u.1 u.2, he_slot 3]; exact hlt
                unfold rightModeOf; rw [hordL]; simp only [hiff3, hno2, ↓reduceIte]
                rw [← hrv]; unfold rMode2
                by_cases h3 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
                    L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩
                · simp only [h3, ↓reduceIte]
                  have hv1 : v.2 = 1 := by rw [← hrv]; unfold rMode2; simp [h3]
                  have hva : v.1 = c.a := by
                    unfold oppMode at hopp
                    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
                      decide_eq_true_eq] at hopp
                    rcases hopp with h0 | ⟨hva, _⟩; omega; exact hva
                  have hgr3 : grpOf P.bIdx (π 3) = c.a := by
                    have haccR := hacc.2; unfold acceptsLocal permToList at haccR
                    rw [hv1] at haccR; simp only [List.reverse_cons, List.reverse_nil,
                      List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero,
                      List.all_cons, List.all_nil, Bool.and_true, List.contains_iff_mem] at haccR
                    have hv_in : v.1 < (groups (getMatch P.bIdx.val)).length := by
                      rcases (mem_localModes_iff P.bIdx v).1 hv with h99 | ⟨hlt, _, _⟩
                      · rw [h99] at hv1; omega
                      · exact hlt
                    rw [← hva]; exact ((grpOf_spec P.bIdx (π 3)).2.2 v.1 hv_in haccR).symm
                  rw [hgr3]
                · simp [h3]
              ⟨L, hordL, hLL, hRL⟩
      refine (Nat.card_congr
        { toFun := toF
          invFun := invF
          left_inv := fun ⟨L, hord, hL, hR⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
            dsimp only [toF, invF]
            have hEq := (hcell2_embed E_D Finset.Subset.rfl (99, 0) v π L hord hL hR
              (fun h => by omega) hopp).choose_spec
            rw [hEq]; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast]
            change (L.1 (e.symm (e a))).val = (L.1 a).val
            rw [Equiv.symm_apply_apply]
          right_inv := fun ⟨L', hrv⟩ => by
            let y := invF ⟨L', hrv⟩
            have hEq := (hcell2_embed E_D Finset.Subset.rfl (99, 0) v π y.1 y.2.1 y.2.2.1 y.2.2.2
              (fun h => by omega) hopp).choose_spec
            apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro q; apply Fin.ext
            change ((hcell2_embed E_D Finset.Subset.rfl (99, 0) v π y.1 y.2.1 y.2.2.1 y.2.2.2
              (fun h => by omega) hopp).choose.1 q).val = (L'.1 q).val
            rw [hEq]
            have hy1 : y.1.1 = (e.trans L'.1).trans (finCongr hcard_e.symm) := rfl
            change ((e.symm.trans y.1.1).trans (finCongr hcard_e) q).val = (L'.1 q).val
            rw [hy1]; simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast,
              Equiv.apply_symm_apply] }).symm
    exact_mod_cast hbi
  have hrMode_valid : ∀ L' : LinExt AD2,
      rMode2 L' ∈ localModes (groups (getMatch P.bIdx.val)) ∧
      oppMode c.a c.depth (rMode2 L') = true := by
    intro L'; unfold rMode2
    by_cases h3 : ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
        L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩
    · obtain ⟨u, huU, hlt3⟩ := h3
      have hu_coh : u.1 ∈ ER_coh := by
        by_contra hnot
        exact L'.before_asymm hlt3 (L'.2 (show (⟨.inr ⟨.inl 1⟩⟩ : AD2) < ⟨.inr ⟨.inr u⟩⟩ from
          ⟨huU, fun hc => False.elim (hnot hc)⟩))
      have hdep_pos : 1 ≤ c.depth := by
        by_contra h0; push Not at h0
        have h0' : c.depth = 0 := by omega
        dsimp only [ER_coh, cutERCoh] at hu_coh; simp [h0'] at hu_coh
      have ha_in : c.a < (groups (getMatch P.bIdx.val)).length := by
        rcases (mem_localModes_iff P.bIdx (c.a, c.depth)).1 hv_mem with h99 | ⟨hlt, _, _⟩
        · have : c.depth = 0 := congrArg Prod.snd h99; omega
        · exact hlt
      have hlen_ge : c.depth ≤ ((groups (getMatch P.bIdx.val))[c.a]?.getD []).length := by
        rcases (mem_localModes_iff P.bIdx (c.a, c.depth)).1 hv_mem with h99 | ⟨_, _, hle⟩
        · have : c.depth = 0 := congrArg Prod.snd h99; omega
        · exact hle
      simp only [show ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧
        L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩ from ⟨u, huU, hlt3⟩, ↓reduceIte]
      refine ⟨(mem_localModes_iff P.bIdx (c.a, 1)).2 (Or.inr ⟨ha_in, by simp, by dsimp; omega⟩),
        by unfold oppMode; simp [hdep_pos]⟩
    · simp only [h3, ↓reduceIte]
      exact ⟨(mem_localModes_iff P.bIdx _).2 (Or.inl rfl), by simp [oppMode]⟩
  let vs := (localModes (groups (getMatch P.bIdx.val))).filter (oppMode c.a c.depth)
  have hvs_nd : vs.Nodup := (localModes_nodup P.bIdx).filter _
  have hcard_sum : (Nat.card (LinExt AD2) : ℝ) = (vs.map fun v => cellVol P (99, 0) v).sum := by
    have hnat : Nat.card (LinExt AD2) = ∑ v ∈ vs.toFinset,
        (Finset.univ.filter fun L' : LinExt AD2 => rMode2 L' = v).card := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := (Finset.univ : Finset (LinExt AD2))) (t := vs.toFinset) (g := rMode2)
      have hfilt : (Finset.univ.filter fun L' : LinExt AD2 => rMode2 L' ∈ vs.toFinset) =
          Finset.univ := by
        ext L'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
          vs, List.mem_filter]
        exact ⟨fun _ => trivial, fun _ => hrMode_valid L'⟩
      rw [hfilt] at h; exact h.symm
    rw [hnat, Nat.cast_sum, ← List.sum_toFinset (fun v => cellVol P (99, 0) v) hvs_nd]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [List.mem_toFinset] at hv; obtain ⟨hvm, hopp⟩ := List.mem_filter.1 hv
    have := hfib_eq v hvm hopp; rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    exact this
  rw [hcard_sum]
  exact sum_baseIdx_eq_vs P c.a c.depth cells hcell_nodup
    (fun i hi => let hm := hcell_modes_top _ (List.getElem_mem hi); ⟨hm.1, hm.2.1⟩)
    hcell_ex_top

/-- Side lower bound `V_side ≤ Nat.card (LinExt (AddSlot2 (cutQ2 ...) ... E_side E_side))`. -/
private lemma rank2_side_le {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f) (c : Chop)
    (hdepth_le1 : c.depth ≤ 1)
    (cells : List ((LocalMode × LocalMode) × Nat × List Int))
    (hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells)
    (isLeft : Bool) :
    let E_D : Finset α := lowerDist S
    let I_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
      if c.subset.contains k then cohortSetL P k else ∅
    let J_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
      if !c.subset.contains k then cohortSetL P k else ∅
    let E_side : Finset α := if isLeft then E_D \ I_coh else E_D \ J_coh
    let hE_side : E_side ⊆ lowerDist S := by
      dsimp only [E_side]; split_ifs <;> exact Finset.sdiff_subset
    let x : Nat → ℝ := fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2
    let V_side : ℝ := if isLeft then
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode c.a c.depth uv.2 &&
            (uv.1.2 == 0 || (uv.1.2 > 0 && c.subset.contains uv.1.1)) then x i else 0).sum
      else
      ((List.range cells.length).map fun i =>
        let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
        if oppMode c.a c.depth uv.2 &&
            (uv.1.2 == 0 || (uv.1.2 > 0 && !c.subset.contains uv.1.1)) then x i else 0).sum
    V_side ≤ (Nat.card (LinExt (AddSlot2 (cutQ2 P c.a c.depth) ⟨.inl 0⟩
      (cutLift2 P c.a c.depth E_side) (cutLift2 P c.a c.depth E_side)
      Finset.Subset.rfl (cutLift2_lt P c.a c.depth E_side hE_side))) : ℝ) := by
  classical
  intro E_D I_coh J_coh E_side hE_side x V_side
  have hcell_nodup_top : (cells.map (·.1)).Nodup := by
    rw [← hcells_eq]; exact cellRows_map_fst_nodup P.aIdx P.bIdx
  have hcell_modes_top : ∀ ci ∈ cells,
      ci.1.1 ∈ localModes (groups (getMatch P.aIdx.val)) ∧
      ci.1.2 ∈ localModes (groups (getMatch P.bIdx.val)) ∧
      0 < (extOrders.filter fun o => acceptsLocal (groups (getMatch P.aIdx.val)) ci.1.1 o &&
        acceptsLocal (groups (getMatch P.bIdx.val)) ci.1.2 o.reverse).length := by
    rw [← hcells_eq]; intro ci hci; exact mem_cellRows_modes _ _ hci
  let Q2 := cutQ2 P c.a c.depth
  let liftD := cutLift2 P c.a c.depth
  let hlift_lt := cutLift2_lt P c.a c.depth
  let slot2Equiv := cutSlot2Equiv P c.a c.depth
  let hcell2_embed := cutSlot2_embed P c.a c.depth hdepth_le1
  let E_I : Finset α := E_D \ I_coh
  let E_J : Finset α := E_D \ J_coh
  let AS2 :=
    AddSlot2 Q2 ⟨.inl 0⟩ (liftD E_side) (liftD E_side) Finset.Subset.rfl (hlift_lt E_side hE_side)
  let _ : Fintype (LinExt AS2) := Fintype.ofFinite _
  let rMode2 (L' : LinExt AS2) : LocalMode :=
    if ∃ u : {y : α // y ∉ S}, u.1 ∈ upperDist S ∧ L'.Before ⟨.inr ⟨.inr u⟩⟩ ⟨.inr ⟨.inl 1⟩⟩ then
      (c.a, 1)
    else (99, 0)
  let lMode2 (L' : LinExt AS2) : LocalMode :=
    if h : ∃ k < (groups (getMatch P.aIdx.val)).length,
        ∃ d : {y : α // y ∉ S}, d.1 ∈ cohortSetL P k ∧ L'.Before ⟨.inl 0⟩ ⟨.inr ⟨.inr d⟩⟩ then
      if ∃ d : {y : α // y ∉ S}, d.1 ∈ lowerDist S ∧ L'.Before ⟨.inl 1⟩ ⟨.inr ⟨.inr d⟩⟩ then
        (h.choose, 2)
      else (h.choose, 1)
    else (99, 0)
  let activeIdx := (List.range cells.length).filter fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    oppMode c.a c.depth uv.2 &&
      (uv.1.2 == 0 || (uv.1.2 > 0 && (c.subset.contains uv.1.1 == isLeft)))
  have hV_rew : V_side = (activeIdx.map fun i => x i).sum := by
    have hgen : ∀ (l : List Nat) (p : Nat → Bool) (g : Nat → ℝ),
        (l.map fun i => if p i then g i else 0).sum = ((l.filter p).map g).sum := by
      intro l p g
      induction l with | nil => simp | cons a tl ih => by_cases hpa : p a <;> simp [hpa, ih]
    dsimp only [V_side, activeIdx]
    cases isLeft
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hgen (List.range cells.length) _ x
    · simp only [↓reduceIte]
      exact hgen (List.range cells.length) _ x
  rw [hV_rew]
  have hfib_le : ∀ i ∈ activeIdx,
      x i ≤ ((Finset.univ.filter fun L' : LinExt AS2 =>
        (lMode2 L', rMode2 L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card : ℝ) := by
    intro i hi
    simp only [activeIdx, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨hil, hopp, hu_cases⟩ := hi
    have hgi : cells[i]?.getD (((99, 0), (99, 0)), 0, []) = cells[i] := by
      simp [List.getElem?_eq_getElem hil]
    rw [hgi] at hopp hu_cases
    set u := cells[i].1.1
    set v := cells[i].1.2
    obtain ⟨hu', hv', hpos'⟩ := hcell_modes_top _ (List.getElem_mem hil)
    obtain ⟨o, ho_filt⟩ := List.exists_mem_of_length_pos hpos'
    obtain ⟨ho_ext, hacc_o⟩ := List.mem_filter.1 ho_filt
    simp only [Bool.and_eq_true] at hacc_o
    let π := listToPerm o ho_ext
    have hacc_π : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
        acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true := by
      rwa [permToList_listToPerm o ho_ext]
    have hx_eq : x i = (Nat.card {L : LinExt α //
        ordOf4 f L = π ∧ leftModeOf P L = u ∧ rightModeOf P L = v} : ℝ) := by
      dsimp only [x]; rw [hgi]; exact cellVol_eq_card P hu' hv' hacc_π
    rw [hx_eq, hgi]
    have hdisjE : u.2 > 0 → Disjoint E_side (cohortSetL P u.1) := by
      intro hupos
      have hhit : c.subset.contains u.1 = isLeft := by
        rcases hu_cases with h0 | ⟨_, hh⟩; omega; exact hh
      have hu_in : u.1 < (groups (getMatch P.aIdx.val)).length := by
        rcases (mem_localModes_iff P.aIdx u).1 hu' with h99 | ⟨hlt, _, _⟩
        · rw [h99] at hupos; omega
        · exact hlt
      rw [Finset.disjoint_left]; intro d hdE hdc
      dsimp only [E_side] at hdE
      cases isLeft
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff] at hdE
        exact hdE.2 (Finset.mem_biUnion.2 ⟨u.1, Finset.mem_range.2 hu_in, by
          simp only [hhit, Bool.not_false, ↓reduceIte]; exact hdc⟩)
      · simp only [↓reduceIte, Finset.mem_sdiff] at hdE
        exact hdE.2 (Finset.mem_biUnion.2 ⟨u.1, Finset.mem_range.2 hu_in, by
          simp only [hhit, ↓reduceIte]; exact hdc⟩)
    let e := slot2Equiv (liftD E_side) (hlift_lt E_side hE_side) π
    let emb : {L : LinExt α // ordOf4 f L = π ∧ leftModeOf P L = u ∧ rightModeOf P L = v} →
        {L' : LinExt AS2 // (lMode2 L', rMode2 L') = (u, v)} := fun ⟨L, hord, hL, hR⟩ =>
      let h := hcell2_embed E_side hE_side u v π L hord hL hR hdisjE hopp
      ⟨h.choose, Prod.ext (by
        have hL'eq := h.choose_spec
        have hLprops := leftModeOf_props P L; simp only [hord, hL] at hLprops
        have hiffD0 : ∀ d : {y : α // y ∉ S},
            h.choose.Before ⟨.inl 0⟩ ⟨.inr ⟨.inr d⟩⟩ ↔ L.Before (f (π 0)).1 d.1 := fun d => by
          change (h.choose.1 ⟨.inl 0⟩).val < (h.choose.1 ⟨.inr ⟨.inr d⟩⟩).val ↔ _
          rw [hL'eq]; rfl
        have hiffD1 : (∃ d : {y : α // y ∉ S}, d.1 ∈ lowerDist S ∧
            h.choose.Before ⟨.inl 1⟩ ⟨.inr ⟨.inr d⟩⟩) ↔
            (∃ d ∈ lowerDist S, L.Before (f (π 1)).1 d) := by
          constructor
          · rintro ⟨d, hd, hlt⟩
            refine ⟨d.1, hd, ?_⟩
            change (h.choose.1 ⟨.inl 1⟩).val < (h.choose.1 ⟨.inr ⟨.inr d⟩⟩).val at hlt
            rw [hL'eq] at hlt; exact hlt
          · rintro ⟨d, hd, hlt⟩
            refine ⟨⟨d, (mem_lowerDist.1 hd).1⟩, hd, ?_⟩
            change (h.choose.1 ⟨.inl 1⟩).val < (h.choose.1 ⟨.inr ⟨.inr ⟨d, _⟩⟩⟩).val
            rw [hL'eq]; exact hlt
        unfold lMode2
        by_cases hu0 : u.2 = 0
        · have hu99 : u = (99, 0) := by
            rcases (mem_localModes_iff P.aIdx u).1 hu' with h99 | ⟨_, h1, _⟩; exact h99; omega
          have hno : ¬ ∃ k < (groups (getMatch P.aIdx.val)).length,
              ∃ d : {y : α // y ∉ S}, d.1 ∈ cohortSetL P k ∧
                h.choose.Before ⟨.inl 0⟩ ⟨.inr ⟨.inr d⟩⟩ := by
            rintro ⟨k, _, d, hdc, hlt⟩
            have hdD : d.1 ∈ lowerDist S := (Finset.mem_filter.1 hdc).1
            have hbef := hLprops.2.2.1 d.1 hdD (by omega)
            simp only [hu0] at hbef
            exact L.before_asymm ((hiffD0 d).1 hlt) hbef
          simp only [hno, ↓reduceDIte, hu99]
        · have hu_in : u.1 < (groups (getMatch P.aIdx.val)).length := by
            rcases (mem_localModes_iff P.aIdx u).1 hu' with h99 | ⟨hlt, _, _⟩
            · rw [h99] at hu0; omega
            · exact hlt
          have hexD : ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d := by
            by_contra hno
            have : (leftModeOf P L).2 = 0 := by unfold leftModeOf; rw [hord]; simp [hno]
            rw [hL] at this; exact hu0 this
          obtain ⟨d₀, hd₀D, hd₀gt⟩ := hexD
          have hd₀c : d₀ ∈ cohortSetL P u.1 := hLprops.2.2.2 d₀ hd₀D hd₀gt
          have hexK : ∃ k < (groups (getMatch P.aIdx.val)).length,
              ∃ d : {y : α // y ∉ S}, d.1 ∈ cohortSetL P k ∧
                h.choose.Before ⟨.inl 0⟩ ⟨.inr ⟨.inr d⟩⟩ :=
            ⟨u.1, hu_in, ⟨d₀, (mem_lowerDist.1 hd₀D).1⟩, hd₀c, (hiffD0 _).2 hd₀gt⟩
          simp only [hexK, ↓reduceDIte, hiffD1]
          obtain ⟨hk_lt, d₁, hd₁c, hd₁gt⟩ := hexK.choose_spec
          have hd₁u : d₁.1 ∈ cohortSetL P u.1 :=
            hLprops.2.2.2 d₁.1 (Finset.mem_filter.1 hd₁c).1 ((hiffD0 d₁).1 hd₁gt)
          have hk_eq : hexK.choose = u.1 := by
            by_contra hne
            exact Finset.disjoint_left.1 (cohortSetL_disj P hne hk_lt hu_in) hd₁c hd₁u
          rw [hk_eq]
          by_cases hex1 : ∃ d ∈ lowerDist S, L.Before (f (π 1)).1 d
          · simp only [hex1, ↓reduceIte]
            have hu2' : u.2 = 2 := by
              rw [← hL]; unfold leftModeOf; rw [hord]
              simp [show ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d from ⟨d₀, hd₀D, hd₀gt⟩, hex1]
            exact Prod.ext rfl hu2'.symm
          · simp only [hex1, ↓reduceIte]
            have hu1' : u.2 = 1 := by
              rw [← hL]; unfold leftModeOf; rw [hord]
              simp [show ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d from ⟨d₀, hd₀D, hd₀gt⟩, hex1]
            exact Prod.ext rfl hu1'.symm) (by
        have hL'eq := h.choose_spec
        have hiff3 : (∃ y : {x : α // x ∉ S}, y.1 ∈ upperDist S ∧
            h.choose.Before ⟨.inr ⟨.inr y⟩⟩ ⟨.inr ⟨.inl 1⟩⟩) ↔
            (∃ y ∈ upperDist S, L.Before y (f (π 3)).1) := by
          constructor
          · rintro ⟨y, hy, hlt⟩
            refine ⟨y.1, hy, ?_⟩
            change (h.choose.1 ⟨.inr ⟨.inr y⟩⟩).val < (h.choose.1 ⟨.inr ⟨.inl 1⟩⟩).val at hlt
            rw [hL'eq] at hlt; exact hlt
          · rintro ⟨y, hy, hlt⟩
            refine ⟨⟨y, (mem_upperDist.1 hy).1⟩, hy, ?_⟩
            change (h.choose.1 ⟨.inr ⟨.inr ⟨y, _⟩⟩⟩).val < (h.choose.1 ⟨.inr ⟨.inl 1⟩⟩).val
            rw [hL'eq]; exact hlt
        unfold rMode2; simp only [hiff3]
        by_cases h3 : ∃ y ∈ upperDist S, L.Before y (f (π 3)).1
        · simp only [h3, ↓reduceIte]
          have hvpos : 1 ≤ v.2 := by
            rw [← hR]; unfold rightModeOf; rw [hord]; simp only [h3, ↓reduceIte]; split_ifs <;> simp
          have hopp' := hopp; unfold oppMode at hopp'
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hopp'
          rcases hopp' with h0 | ⟨hva, hle⟩
          · omega
          · exact Prod.ext hva.symm (by omega)
        · simp only [h3, ↓reduceIte]; rw [← hR]; unfold rightModeOf; rw [hord]; simp [h3])⟩
    have hemb_inj : Function.Injective emb := by
      intro ⟨L₁, h1o, h1L, h1R⟩ ⟨L₂, h2o, h2L, h2R⟩ hEq
      have hEq1 := congrArg (fun z => z.1.1) hEq
      have hA := (hcell2_embed E_side hE_side u v π L₁ h1o h1L h1R hdisjE hopp).choose_spec
      have hB := (hcell2_embed E_side hE_side u v π L₂ h2o h2L h2R hdisjE hopp).choose_spec
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro a; apply Fin.ext
      have hval :=
        congrArg (fun σ : AS2 ≃ Fin (Fintype.card AS2) =>
          (σ (e a)).val) (hA.symm.trans (hEq1.trans hB))
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast] at hval
      change (L₁.1 (e.symm (e a))).val = (L₂.1 (e.symm (e a))).val at hval
      rwa [Equiv.symm_apply_apply] at hval
    have hcard_le := Nat.card_le_card_of_injective emb hemb_inj
    rw [Nat.card_eq_fintype_card (α := {L' : LinExt AS2 // _}), Fintype.card_subtype] at hcard_le
    exact_mod_cast hcard_le
  have hact_nd : activeIdx.Nodup := (List.nodup_range).filter _
  have hcell_nodup : (cells.map (·.1)).Nodup := hcell_nodup_top
  have hsum_le : (activeIdx.map fun i => x i).sum ≤
      ∑ i ∈ activeIdx.toFinset,
        ((Finset.univ.filter fun L' : LinExt AS2 =>
          (lMode2 L', rMode2 L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card : ℝ) := by
    rw [← List.sum_toFinset _ hact_nd]
    exact Finset.sum_le_sum fun i hi => hfib_le i (List.mem_toFinset.1 hi)
  have hdisj_fib : (activeIdx.toFinset : Set Nat).PairwiseDisjoint fun i =>
      Finset.univ.filter fun L' : LinExt AS2 =>
        (lMode2 L', rMode2 L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
    intro i hi j hj hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_filter]; intro L' _ h1 h2
    have hil : i < cells.length := (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hi)).1)
    have hjl : j < cells.length := (List.mem_range.1 (List.mem_filter.1 (List.mem_toFinset.1 hj)).1)
    have hEq : (cells.map (·.1))[i]'(by simpa using hil) =
        (cells.map (·.1))[j]'(by simpa using hjl) := by
      have h1' := h1.symm.trans h2
      simpa [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hjl] using h1'
    exact hne (congrArg (Fin.val : Fin (cells.map (·.1)).length → Nat)
      ((List.nodup_iff_injective_getElem.1 hcell_nodup)
        (a₁ := ⟨i, by simpa using hil⟩) (a₂ := ⟨j, by simpa using hjl⟩) hEq))
  have htot_nat : ∑ i ∈ activeIdx.toFinset,
      (Finset.univ.filter fun L' : LinExt AS2 =>
        (lMode2 L', rMode2 L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card ≤
      Nat.card (LinExt AS2) := by
    rw [← Finset.card_biUnion hdisj_fib, Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  have htot_r : ∑ i ∈ activeIdx.toFinset,
      ((Finset.univ.filter fun L' : LinExt AS2 =>
        (lMode2 L', rMode2 L') = (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1).card : ℝ) ≤
      (Nat.card (LinExt AS2) : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast htot_nat
  exact hsum_le.trans htot_r

private lemma rank2_term_eq (isLeft b_opp b_hit : Bool) (d : Nat) (xv : ℝ) :
    (((if isLeft then
        (1 : Int) * ((if (b_opp && decide (d > 0)) && (b_hit == isLeft) then 1 else 0) +
          (if b_opp && d == 0 then 1 else 0)) -
        (4 : Int) * (if b_opp && d == 0 then 1 else 0)
      else
        (1 : Int) * ((if (b_opp && decide (d > 0)) && (b_hit == isLeft) then 1 else 0) +
          (if b_opp && d == 0 then 1 else 0)) -
        (4 : Int) * (if b_opp && d == 0 then 1 else 0) : Int) : ℝ)) * xv =
    (if b_opp && (d == 0 || (decide (d > 0) && (b_hit == isLeft))) then xv else 0) +
    (-4 : ℝ) * (if b_opp && d == 0 then xv else 0) := by
  cases isLeft <;> cases b_opp <;> cases b_hit <;> rcases d with _ | d <;> simp <;> ring

/-- **Left-Side Rank-2 Cut Soundness (`c.side = 0`, `c.kind = 2`, `h ≤ 1`, `p=4,q=1,r=4,s=1`)**:
via `DisjSlot2Base`, `AddSlot2`, `card_linExt_addSlot2`, and `marked_gap_rank2_two`. -/
private lemma rank2_left_cut_sound {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (c : Chop) (hcut : checkCut (getMatch P.aIdx.val) (getMatch P.bIdx.val) c = true)
    (hside : c.side = 0) (hkind : c.kind = 2) :
    let cells := cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val)
    let desc := cells.map (·.1)
    let x : Nat → ℝ := fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2
    rowDot (rowOf c true desc) x ≤ 0 ∨ rowDot (rowOf c false desc) x ≤ 0 := by
  classical
  dsimp only
  generalize hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells
  let desc := cells.map (·.1)
  let x : Nat → ℝ := fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    cellVol P uv.1 uv.2
  unfold checkCut at hcut
  simp only [hside, hkind, show (2 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, List.contains_iff_mem] at hcut
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hv_mem⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    ⟨⟨⟨⟨⟨_, hdepth_le1⟩, hp4⟩, hq1⟩, hr4⟩, hs1⟩⟩ := hcut
  let Q2 := cutQ2 P c.a c.depth
  let liftD := cutLift2 P c.a c.depth
  let hlift_lt := cutLift2_lt P c.a c.depth
  let E_D : Finset α := lowerDist S
  let I_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
    if c.subset.contains k then cohortSetL P k else ∅
  let J_coh : Finset α := (Finset.range (groups (getMatch P.aIdx.val)).length).biUnion fun k =>
    if !c.subset.contains k then cohortSetL P k else ∅
  let E_I : Finset α := E_D \ I_coh
  let E_J : Finset α := E_D \ J_coh
  have hE_I_sub : E_I ⊆ lowerDist S := Finset.sdiff_subset
  have hE_J_sub : E_J ⊆ lowerDist S := Finset.sdiff_subset
  have hE_union : liftD E_I ∪ liftD E_J = liftD E_D := by
    ext ⟨v⟩
    simp only [Finset.mem_union, liftD, cutLift2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases v with _ | y
    · simp
    · simp only [E_I, E_J, Finset.mem_sdiff]
      constructor
      · rintro (⟨hD, _⟩ | ⟨hD, _⟩) <;> exact hD
      · intro hD
        by_contra hnot; push Not at hnot
        have hI := hnot.1 hD; have hJ := hnot.2 hD
        obtain ⟨k₁, hk₁, h1⟩ := Finset.mem_biUnion.1 hI
        obtain ⟨k₂, hk₂, h2⟩ := Finset.mem_biUnion.1 hJ
        split_ifs at h1 with hc1 <;> [skip; exact False.elim (Finset.notMem_empty _ h1)]
        split_ifs at h2 with hc2 <;> [skip; exact False.elim (Finset.notMem_empty _ h2)]
        have hne : k₁ ≠ k₂ := fun h => by
          subst h; rw [hc1] at hc2; exact Bool.noConfusion hc2
        exact Finset.disjoint_left.1
          (cohortSetL_disj P hne (Finset.mem_range.1 hk₁) (Finset.mem_range.1 hk₂)) h1 h2
  let WI : ℝ := (Nat.card (LinExt (AddSlot2 Q2 ⟨.inl 0⟩ (liftD E_I) (liftD E_I)
    Finset.Subset.rfl (hlift_lt E_I hE_I_sub))) : ℝ)
  let WJ : ℝ := (Nat.card (LinExt (AddSlot2 Q2 ⟨.inl 0⟩ (liftD E_J) (liftD E_J)
    Finset.Subset.rfl (hlift_lt E_J hE_J_sub))) : ℝ)
  let WD : ℝ := (Nat.card (LinExt (AddSlot2 Q2 ⟨.inl 0⟩ (liftD E_D) (liftD E_D)
    Finset.Subset.rfl (hlift_lt E_D Finset.Subset.rfl))) : ℝ)
  have hsqrt_prod : (Real.sqrt WI - Real.sqrt WD) * (Real.sqrt WJ - Real.sqrt WD) ≤ WD := by
    have hraw := marked_gap_rank2_two (⟨.inl 0⟩ : Q2) (liftD E_I) (liftD E_J)
      (hlift_lt E_I hE_I_sub) (hlift_lt E_J hE_J_sub)
    let M : ℝ := ((Fintype.card Q2 + 2 : ℕ) : ℝ) * ((Fintype.card Q2 + 1 : ℕ) : ℝ) *
      (Nat.card (LinExt Q2) : ℝ)
    have hM_nn : 0 ≤ M := by positivity
    have hcard_eq : ∀ (E : Finset Q2) (hE : ∀ q ∈ E, q < (⟨.inl 0⟩ : Q2)),
        (Nat.card (LinExt (AddSlot2 Q2 ⟨.inl 0⟩ E E Finset.Subset.rfl hE)) : ℝ) =
        M * (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) E y ^ 2) / 2) := by
      intro E hE
      rw [card_linExt_addSlot2 (⟨.inl 0⟩ : Q2) E E Finset.Subset.rfl hE]
      have hsimp : (fun y => gap (⟨.inl 0⟩ : Q2) E y * gap (⟨.inl 0⟩ : Q2) E y -
          gap (⟨.inl 0⟩ : Q2) E y ^ 2 / 2) = fun y =>
            (1 / 2 : ℝ) * (gap (⟨.inl 0⟩ : Q2) E y ^ 2) := by
        funext y; ring
      rw [hsimp]
      have hlin : polyExpect (fun y => (1 / 2 : ℝ) * (gap (⟨.inl 0⟩ : Q2) E y ^ 2)) =
          polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) E y ^ 2) / 2 := by
        unfold polyExpect
        rw [MeasureTheory.integral_const_mul]; ring
      rw [hlin]
    have hWI : WI = M * (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_I) y ^ 2) / 2) :=
      hcard_eq _ _
    have hWJ : WJ = M * (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_J) y ^ 2) / 2) :=
      hcard_eq _ _
    have hWD : WD =
      M * (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_I ∪ liftD E_J) y ^ 2) / 2) := by
      dsimp only [WD]; rw [hcard_eq _ _, ← hE_union]
    rw [hWI, hWJ, hWD, Real.sqrt_mul hM_nn, Real.sqrt_mul hM_nn, Real.sqrt_mul hM_nn]
    have hfac : (Real.sqrt M *
      Real.sqrt (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_I) y ^ 2) / 2) -
          Real.sqrt M *
            Real.sqrt (polyExpect (fun y =>
              gap (⟨.inl 0⟩ : Q2) (liftD E_I ∪ liftD E_J) y ^ 2) / 2)) *
        (Real.sqrt M * Real.sqrt (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_J) y ^ 2) / 2) -
          Real.sqrt M *
            Real.sqrt (polyExpect (fun y =>
              gap (⟨.inl 0⟩ : Q2) (liftD E_I ∪ liftD E_J) y ^ 2) / 2)) =
        (Real.sqrt M) ^ 2 *
          ((Real.sqrt (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_I) y ^ 2) / 2) -
              Real.sqrt (polyExpect (fun y =>
                gap (⟨.inl 0⟩ : Q2) (liftD E_I ∪ liftD E_J) y ^ 2) / 2)) *
            (Real.sqrt (polyExpect (fun y => gap (⟨.inl 0⟩ : Q2) (liftD E_J) y ^ 2) / 2) -
              Real.sqrt (polyExpect (fun y =>
                gap (⟨.inl 0⟩ : Q2) (liftD E_I ∪ liftD E_J) y ^ 2) / 2))) := by
      ring
    rw [hfac, Real.sq_sqrt hM_nn]
    exact mul_le_mul_of_nonneg_left hraw hM_nn
  let C_sum : ℝ := ((List.range cells.length).map fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    if oppMode c.a c.depth uv.2 && uv.1.2 == 0 then x i else 0).sum
  let VI_sum : ℝ := ((List.range cells.length).map fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    if oppMode c.a c.depth uv.2 &&
      (uv.1.2 == 0 || (uv.1.2 > 0 && c.subset.contains uv.1.1)) then x i else 0).sum
  let VJ_sum : ℝ := ((List.range cells.length).map fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    if oppMode c.a c.depth uv.2 &&
      (uv.1.2 == 0 || (uv.1.2 > 0 && !c.subset.contains uv.1.1)) then x i else 0).sum
  have hWD_eq : WD = C_sum := rank2_WD_eq P c hv_mem hdepth_le1 cells hcells_eq
  have hVI_le : VI_sum ≤ WI := by
    have := rank2_side_le P c hdepth_le1 cells hcells_eq true
    dsimp only at this; simp only [↓reduceIte] at this; exact this
  have hVJ_le : VJ_sum ≤ WJ := by
    have := rank2_side_le P c hdepth_le1 cells hcells_eq false
    dsimp only at this; simp only [Bool.false_eq_true, ↓reduceIte] at this; exact this
  have hC_nn : 0 ≤ C_sum := List.sum_nonneg fun y hy => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    dsimp only; split_ifs; exact cellVol_nonneg P _ _; exact le_rfl
  have hVI_le4_or_VJ_le4 : VI_sum ≤ 4 * C_sum ∨ VJ_sum ≤ 4 * C_sum := by
    by_contra hnot; push Not at hnot
    have hWI_gt : 4 * WD < WI := by linarith only [hnot.1, hVI_le, hWD_eq]
    have hWJ_gt : 4 * WD < WJ := by linarith only [hnot.2, hVJ_le, hWD_eq]
    have hWD_nn : 0 ≤ WD := hWD_eq ▸ hC_nn
    have hsq1 : 2 * Real.sqrt WD < Real.sqrt WI := by
      have hsq : (2 * Real.sqrt WD) ^ 2 < (Real.sqrt WI) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hWD_nn, Real.sq_sqrt (by linarith only [hWI_gt, hWD_nn])]
        linarith only [hWI_gt]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    have hsq2 : 2 * Real.sqrt WD < Real.sqrt WJ := by
      have hsq : (2 * Real.sqrt WD) ^ 2 < (Real.sqrt WJ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hWD_nn, Real.sq_sqrt (by linarith only [hWJ_gt, hWD_nn])]
        linarith only [hWJ_gt]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    have h1 : Real.sqrt WD < Real.sqrt WI - Real.sqrt WD := by linarith only [hsq1]
    have h2 : Real.sqrt WD < Real.sqrt WJ - Real.sqrt WD := by linarith only [hsq2]
    have hmul : Real.sqrt WD * Real.sqrt WD <
      (Real.sqrt WI - Real.sqrt WD) * (Real.sqrt WJ - Real.sqrt WD) :=
      mul_lt_mul'' h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hWD_nn] at hmul
    linarith only [hmul, hsqrt_prod]
  -- Match `rowDot (rowOf c true/false desc) x` with `VI_sum - 4 * C_sum` / `VJ_sum - 4 * C_sum`!
  have hrow_eq : ∀ isLeft : Bool,
      rowDot (rowOf c isLeft desc) x = (if isLeft then VI_sum else VJ_sum) - 4 * C_sum := by
    intro isLeft
    unfold rowDot rowOf; simp only [List.length_map, desc]
    have hsub : ∀ i ∈ List.range cells.length,
        (((desc.map fun (a1, a2) =>
          let (k, d) := if c.side == 0 then a1 else a2
          let (l, e) := if c.side == 0 then a2 else a1
          let opp := e == 0 || (l == c.a && e ≤ c.depth)
          let base : Int := if opp && d == 0 then 1 else 0
          let eligible := opp && (if c.kind == 1 then d == 1 else d > 0)
          let hit := c.subset.contains k
          let exc : Int := if eligible && hit == isLeft then 1 else 0
          let total := if c.kind == 2 then exc + base else exc
          if isLeft then (c.q : Int) * total - (c.p : Int) * base
          else (c.s : Int) * total - (c.r : Int) * base)[i]?.getD 0 : Int) : ℝ) * x i =
        (if oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
            ((cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 0 ||
              ((cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 > 0 &&
                (c.subset.contains (cells[i]?.getD (((99, 0), (99, 0)), 0,
                  [])).1.1.1 == isLeft))) then
          x i else 0) +
        (-4) * (if oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2 &&
            (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 == 0 then x i else 0) := by
      intro i hi
      have hil := List.mem_range.1 hi
      have hget : desc[i]? = some (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
        simp [desc, List.getElem?_map, List.getElem?_eq_getElem hil]
      simp only [List.getElem?_map, hget, Option.map_some, Option.getD_some, hside, hkind,
        hp4, hq1, hr4, hs1, beq_self_eq_true, ↓reduceIte, show (2 == 1) = false by decide,
        Bool.false_eq_true]
      exact rank2_term_eq isLeft
        (oppMode c.a c.depth (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2)
        (c.subset.contains (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.1)
        (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1.2 (x i)
    have hsum_add : ∀ (l : List Nat) (f1 f2 : Nat → ℝ),
        (l.map fun i => f1 i + f2 i).sum = (l.map f1).sum + (l.map f2).sum := by
      intro l f1 f2; induction l with | nil => simp | cons a tl ih => simp [ih]; ring
    have hsum_mul : ∀ (l : List Nat) (k : ℝ) (f1 : Nat → ℝ),
        (l.map fun i => k * f1 i).sum = k * (l.map f1).sum := by
      intro l k f1; induction l with | nil => simp | cons a tl ih => simp [ih]; ring
    rw [List.map_congr_left hsub, hsum_add, hsum_mul]
    cases isLeft <;> simp [VI_sum, VJ_sum, C_sum] <;> ring
  rw [hrow_eq true, hrow_eq false]; simp only [↓reduceIte, Bool.false_eq_true]
  rcases hVI_le4_or_VJ_le4 with h1 | h2
  · left; linarith only [h1]
  · right; linarith only [h2]

/-- **Full Cut Disjunction Soundness (`side = 0` directly, `side = 1` via `OrderDual`)**. -/
private lemma cut_disjunction_sound {S : Finset α} {f : Fin 4 ≃ S} (P : DisjProfile4 S f)
    (c : Chop) (hcut : checkCut (getMatch P.aIdx.val) (getMatch P.bIdx.val) c = true) :
    let cells := cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val)
    let desc := cells.map (·.1)
    let x : Nat → ℝ := fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2
    rowDot (rowOf c true desc) x ≤ 0 ∨ rowDot (rowOf c false desc) x ≤ 0 := by
  have hside_le : c.side ≤ 1 := by
    unfold checkCut at hcut
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcut
    exact hcut.1.1.1.1.1.1.1.1.1.1
  have hkind_cases : c.kind = 1 ∨ c.kind = 2 := by
    unfold checkCut at hcut
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcut
    by_cases h1 : c.kind = 1
    · exact Or.inl h1
    · right
      have h2 := hcut.2
      simp only [h1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h2
      exact h2.1.1.1.1.1
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hside_le with hside0 | hside1
  · rcases hkind_cases with hk1 | hk2
    · exact rank1_left_cut_sound P c hcut hside0 hk1
    · exact rank2_left_cut_sound P c hcut hside0 hk2
  · -- `c.side = 1`: flip to `dualProfile4 P` with `c' = { c with side := 0 }`!
    let c' : Chop := { c with side := 0 }
    let P' := dualProfile4 P
    have hcut' : checkCut (getMatch P'.aIdx.val) (getMatch P'.bIdx.val) c' = true := by
      change checkCut (getMatch P.bIdx.val) (getMatch P.aIdx.val) c' = true
      unfold checkCut at hcut ⊢
      simpa [c', hside1] using hcut
    have hdual_res0 :
        let cells' := cellRows (getMatch P'.aIdx.val) (getMatch P'.bIdx.val)
        let desc' := cells'.map (·.1)
        let x' : Nat → ℝ := fun i =>
          let uv := (cells'[i]?.getD (((99, 0), (99, 0)), 0, [])).1
          cellVol P' uv.1 uv.2
        rowDot (rowOf c' true desc') x' ≤ 0 ∨ rowDot (rowOf c' false desc') x' ≤ 0 := by
      rcases hkind_cases with hk1 | hk2
      · exact rank1_left_cut_sound P' c' hcut' rfl hk1
      · exact rank2_left_cut_sound P' c' hcut' rfl hk2
    dsimp only at hdual_res0 ⊢
    generalize hcells_eq : cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells
    generalize hcells'_eq : cellRows (getMatch P'.aIdx.val) (getMatch P'.bIdx.val) =
      cells' at hdual_res0
    let desc := cells.map (·.1)
    let x : Nat → ℝ := fun i =>
      let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P uv.1 uv.2
    let desc' := cells'.map (·.1)
    let x' : Nat → ℝ := fun i =>
      let uv := (cells'[i]?.getD (((99, 0), (99, 0)), 0, [])).1
      cellVol P' uv.1 uv.2
    have hdual_res : rowDot (rowOf c' true desc') x' ≤ 0 ∨ rowDot (rowOf c' false desc') x' ≤ 0 :=
      hdual_res0
    have hnd_cells : desc.Nodup := by
      dsimp only [desc]; rw [← hcells_eq]; exact cellRows_map_fst_nodup P.aIdx P.bIdx
    have hnd_cells' : desc'.Nodup := by
      dsimp only [desc']; rw [← hcells'_eq]; exact cellRows_map_fst_nodup P'.aIdx P'.bIdx
    have hmodes_cells : ∀ ci ∈ cells,
        ci.1.1 ∈ localModes (groups (getMatch P.aIdx.val)) ∧
        ci.1.2 ∈ localModes (groups (getMatch P.bIdx.val)) ∧
        0 < (extOrders.filter fun o => acceptsLocal (groups (getMatch P.aIdx.val)) ci.1.1 o &&
          acceptsLocal (groups (getMatch P.bIdx.val)) ci.1.2 o.reverse).length := by
      rw [← hcells_eq]; intro ci hci; exact mem_cellRows_modes _ _ hci
    have hmodes_cells' : ∀ ci ∈ cells',
        ci.1.1 ∈ localModes (groups (getMatch P'.aIdx.val)) ∧
        ci.1.2 ∈ localModes (groups (getMatch P'.bIdx.val)) ∧
        0 < (extOrders.filter fun o => acceptsLocal (groups (getMatch P'.aIdx.val)) ci.1.1 o &&
          acceptsLocal (groups (getMatch P'.bIdx.val)) ci.1.2 o.reverse).length := by
      rw [← hcells'_eq]; intro ci hci; exact mem_cellRows_modes _ _ hci
    -- Prove `rowDot (rowOf c isLeft desc) x = rowDot (rowOf c' isLeft desc') x'`!
    have hrow_dual_eq : ∀ isLeft : Bool,
        rowDot (rowOf c isLeft desc) x = rowDot (rowOf c' isLeft desc') x' := by
      intro isLeft
      -- `desc'.map Prod.swap` is a permutation of `desc` (proved in 5 lines, no `decide`!).
      have hswap_perm : (desc'.map Prod.swap).Perm desc := by
        have hnd1 : (desc'.map Prod.swap).Nodup := hnd_cells'.map Prod.swap_injective
        have hrev_list : ∀ π : Equiv.Perm (Fin 4),
            permToList (Fin.revPerm.trans π) = (permToList π).reverse := fun π => by
          simp [permToList, Fin.revPerm, Fin.rev]
        refine (List.perm_ext_iff_of_nodup hnd1 hnd_cells).2 fun ⟨u, v⟩ => ?_
        constructor
        · intro hmem
          obtain ⟨⟨v', u'⟩, hmem', hsw⟩ := List.mem_map.1 hmem
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsw.symm
          obtain ⟨entry, hentry, hfst⟩ := List.mem_map.1 hmem'
          obtain ⟨hv, hu, hpos⟩ := hmodes_cells' _ hentry
          rw [hfst] at hv hu hpos
          obtain ⟨o, ho_filt⟩ := List.exists_mem_of_length_pos hpos
          obtain ⟨ho_ext, hacc⟩ := List.mem_filter.1 ho_filt
          simp only [Bool.and_eq_true] at hacc
          let π := Fin.revPerm.trans (listToPerm o ho_ext)
          have haccL : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true := by
            rw [hrev_list, permToList_listToPerm o ho_ext]; exact hacc.2
          have haccR : acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse =
            true := by
            rw [hrev_list, List.reverse_reverse, permToList_listToPerm o ho_ext]; exact hacc.1
          obtain ⟨n, s, hc⟩ := exists_mem_cellRows_of_perm
            (getMatch P.aIdx.val) (getMatch P.bIdx.val) hu hv haccL haccR
          rw [hcells_eq] at hc
          exact List.mem_map.2 ⟨_, hc, rfl⟩
        · intro hmem
          obtain ⟨entry, hentry, hfst⟩ := List.mem_map.1 hmem
          obtain ⟨hu, hv, hpos⟩ := hmodes_cells _ hentry
          rw [hfst] at hu hv hpos
          obtain ⟨o, ho_filt⟩ := List.exists_mem_of_length_pos hpos
          obtain ⟨ho_ext, hacc⟩ := List.mem_filter.1 ho_filt
          simp only [Bool.and_eq_true] at hacc
          let π := Fin.revPerm.trans (listToPerm o ho_ext)
          have haccL : acceptsLocal (groups (getMatch P'.aIdx.val)) v (permToList π) = true := by
            change acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π) = true
            rw [hrev_list, permToList_listToPerm o ho_ext]; exact hacc.2
          have haccR : acceptsLocal (groups (getMatch P'.bIdx.val)) u (permToList π).reverse =
            true := by
            change acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π).reverse = true
            rw [hrev_list, List.reverse_reverse, permToList_listToPerm o ho_ext]; exact hacc.1
          obtain ⟨n, s, hc⟩ := exists_mem_cellRows_of_perm
            (getMatch P'.aIdx.val) (getMatch P'.bIdx.val) hv hu haccL haccR
          rw [hcells'_eq] at hc
          exact List.mem_map.2 ⟨(v, u), List.mem_map.2 ⟨_, hc, rfl⟩, rfl⟩
      let coeff (uv : LocalMode × LocalMode) : ℝ :=
        let (k, d) := uv.2; let (l, e) := uv.1
        let opp := e == 0 || (l == c.a && e ≤ c.depth)
        let base : Int := if opp && d == 0 then 1 else 0
        let eligible := opp && (if c.kind == 1 then d == 1 else d > 0)
        let hit := c.subset.contains k
        let exc : Int := if eligible && hit == isLeft then 1 else 0
        let total := if c.kind == 2 then exc + base else exc
        ((if isLeft then (c.q : Int) * total - (c.p : Int) * base
          else (c.s : Int) * total - (c.r : Int) * base : Int) : ℝ)
      let F (uv : LocalMode × LocalMode) : ℝ := coeff uv * cellVol P uv.1 uv.2
      have hLHS : rowDot (rowOf c isLeft desc) x = (desc.map F).sum := by
        unfold rowDot rowOf; simp only [List.length_map, desc]
        have hgen : ∀ (l : List ((LocalMode × LocalMode) × Nat × List Int))
            (g : (LocalMode × LocalMode) → ℝ),
            ((List.range l.length).map fun i => g (l[i]?.getD (((99, 0), (99, 0)), 0, [])).1).sum =
              ((l.map (·.1)).map g).sum := by
          intro l g; induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
              List.map_map, Function.comp_def, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ]
            congr 1; simpa [List.map_map, Function.comp_def] using ih
        have h1 : ∀ i ∈ List.range cells.length,
            (((desc.map fun (a1, a2) =>
              let (k, d) := if c.side == 0 then a1 else a2
              let (l, e) := if c.side == 0 then a2 else a1
              let opp := e == 0 || (l == c.a && e ≤ c.depth)
              let base : Int := if opp && d == 0 then 1 else 0
              let eligible := opp && (if c.kind == 1 then d == 1 else d > 0)
              let hit := c.subset.contains k
              let exc : Int := if eligible && hit == isLeft then 1 else 0
              let total := if c.kind == 2 then exc + base else exc
              if isLeft then (c.q : Int) * total - (c.p : Int) * base
              else (c.s : Int) * total - (c.r : Int) * base)[i]?.getD 0 : Int) : ℝ) * x i =
            F (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
          intro i hi
          have hil := List.mem_range.1 hi
          have hget : desc[i]? = some (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
            simp [desc, List.getElem?_map, List.getElem?_eq_getElem hil]
          simp only [List.getElem?_map, hget, Option.map_some, Option.getD_some, hside1,
            show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, F, coeff, x]
        rw [List.map_congr_left h1, hgen cells F]
      have hRHS : rowDot (rowOf c' isLeft desc') x' = ((desc'.map Prod.swap).map F).sum := by
        unfold rowDot rowOf; simp only [List.length_map, desc']
        have hgen : ∀ (l : List ((LocalMode × LocalMode) × Nat × List Int))
            (g : (LocalMode × LocalMode) → ℝ),
            ((List.range l.length).map fun i => g (l[i]?.getD (((99, 0), (99, 0)), 0, [])).1).sum =
              ((l.map (·.1)).map g).sum := by
          intro l g; induction l with
          | nil => simp
          | cons a tl ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
              List.map_map, Function.comp_def, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ]
            congr 1; simpa [List.map_map, Function.comp_def] using ih
        have h1 : ∀ i ∈ List.range cells'.length,
            (((desc'.map fun (a1, a2) =>
              let (k, d) := if c'.side == 0 then a1 else a2
              let (l, e) := if c'.side == 0 then a2 else a1
              let opp := e == 0 || (l == c'.a && e ≤ c'.depth)
              let base : Int := if opp && d == 0 then 1 else 0
              let eligible := opp && (if c'.kind == 1 then d == 1 else d > 0)
              let hit := c'.subset.contains k
              let exc : Int := if eligible && hit == isLeft then 1 else 0
              let total := if c'.kind == 2 then exc + base else exc
              if isLeft then (c'.q : Int) * total - (c'.p : Int) * base
              else (c'.s : Int) * total - (c'.r : Int) * base)[i]?.getD 0 : Int) : ℝ) * x' i =
            F (cells'[i]?.getD (((99, 0), (99, 0)), 0, [])).1.swap := by
          intro i hi
          have hil := List.mem_range.1 hi
          have hget : desc'[i]? = some (cells'[i]?.getD (((99, 0), (99, 0)), 0, [])).1 := by
            simp [desc', List.getElem?_map, List.getElem?_eq_getElem hil]
          obtain ⟨hv', hu', _⟩ := hmodes_cells' _ (List.getElem_mem hil)
          have hgi : cells'[i]?.getD (((99, 0), (99, 0)), 0, []) = cells'[i] := by
            simp [List.getElem?_eq_getElem hil]
          have hvol : cellVol P' cells'[i].1.1 cells'[i].1.2 =
            cellVol P cells'[i].1.2 cells'[i].1.1 :=
            cellVol_dual_eq P cells'[i].1.2 cells'[i].1.1 hu' hv'
          simp only [List.getElem?_map, hget, Option.map_some, Option.getD_some, hgi,
            c', beq_self_eq_true, ↓reduceIte, F, coeff, x', Prod.swap, hvol]
        rw [List.map_congr_left h1, hgen cells' (fun vu => F vu.swap)]
        simp only [List.map_map, Function.comp_def]
      rw [hLHS, hRHS]
      exact (hswap_perm.map F).sum_eq.symm
    rw [hrow_dual_eq true, hrow_dual_eq false]; exact hdual_res

end SyntheticSlotCuts

/-! ### Section 4: Exact 4-Label Theorem and Unconditional Size Reduction -/

section FourDisjointMain

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

private theorem four_disjoint_exact4 {S : Finset α} (hS : IsDesignatedAntichain S)
    (hcard : S.card = 4) (hdisj : HasDisjointOmissions S) (hcaps : HasSideCaps S 2 2) :
    HasBalanceMargin S (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
  classical
  let _ : Fintype (LinExt α) := Fintype.ofFinite _
  let Z : ℝ := (Nat.card (LinExt α) : ℝ)
  have hZ_pos : 0 < Z := by dsimp only [Z]; exact_mod_cast card_linExt_pos (α := α)
  have hbase_ge : 1 / (((Fintype.card α).choose 4 *
      (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) ≤
      prob (IsBaseline S) := by
    have h := baseline_prob_ge_choose hS; rwa [hcard] at h
  let β : ℝ := prob (IsBaseline S)
  let θ : ℝ := 1 / 3 - β / 9
  have hθ : 1 - β ≤ 3 * θ := by
    have hβ_nn : 0 ≤ β := prob_nonneg _
    dsimp only [θ]; linarith only [hβ_nn]
  have hmargin_ge : 1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) ≤
      (1 - θ) / 2 := by
    dsimp only [θ]
    have h1 : (1 - (1 / 3 - β / 9)) / 2 = 1 / 3 + β / 18 := by ring
    have h2 : 1 / (18 * (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) =
        (1 / (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) / 18 := by ring
    rw [h1, h2]; linarith only [hbase_ge]
  rcases exists_canonical_order_or_margin (unbiasedOn_baseline hS) hθ with hbal | ⟨σ, hσ⟩
  · obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hbal
    exact ⟨x, hx, y, hy, hne, hmargin_ge.trans h1, hmargin_ge.trans h2⟩
  exfalso
  let f : Fin 4 ≃ S := (finCongr hcard.symm).trans σ
  let P : DisjProfile4 S f := mkDisjProfile4 hS hdisj hcaps f
  obtain ⟨cells, hcells_eq⟩ :
      ∃ cells, cellRows (getMatch P.aIdx.val) (getMatch P.bIdx.val) = cells := ⟨_, rfl⟩
  let x : Nat → ℝ := fun i =>
    let uv := (cells[i]?.getD (((99, 0), (99, 0)), 0, [])).1
    cellVol P uv.1 uv.2
  -- Show `x 0 = C0` where `24 * C0 = Nat.card {L // IsBaseline S L}` and `C0 > 0`:
  have hhead : cells.head? = some (((99, 0), (99, 0)), 24, [0, 0, 0, 0, 0, 0]) := by
    rw [← hcells_eq]; exact cellRows_head_eq (getMatch P.aIdx.val) (getMatch P.bIdx.val)
  have hcell0 : cells[0]? = some (((99, 0), (99, 0)), 24, [0, 0, 0, 0, 0, 0]) := by
    cases hc : cells with
    | nil => rw [hc] at hhead; simp at hhead
    | cons c cs =>
        rw [hc] at hhead; simp only [List.head?_cons, Option.some.injEq] at hhead
        simp [hhead]
  have hx0_eq : x 0 = cellVol P (99, 0) (99, 0) := by dsimp only [x]; rw [hcell0]; rfl
  have hbase_iff : ∀ L : LinExt α, IsBaseline S L ↔
      leftModeOf P L = (99, 0) ∧ rightModeOf P L = (99, 0) := by
    intro L
    let π := ordOf4 f L
    have hord := (ordOf4_spec f L π).1 rfl
    constructor
    · rintro ⟨hD, hU⟩
      constructor
      · unfold leftModeOf
        have hno : ¬ ∃ d ∈ lowerDist S, L.Before (f (π 0)).1 d := by
          rintro ⟨d, hd, hlt⟩; exact L.before_asymm hlt (hD d hd (f (π 0)).1 (f (π 0)).2)
        simp [π, hno]
      · unfold rightModeOf
        have hno : ¬ ∃ u ∈ upperDist S, L.Before u (f (π 3)).1 := by
          rintro ⟨u, hu, hlt⟩; exact L.before_asymm hlt (hU u hu (f (π 3)).1 (f (π 3)).2)
        simp [π, hno]
    · rintro ⟨hL, hR⟩
      have hLp := leftModeOf_props P L; simp only [hL] at hLp
      have hRp := rightModeOf_props P L; simp only [hR] at hRp
      refine ⟨fun d hd t ht => ?_, fun u hu t ht => ?_⟩
      · have h0 := hLp.2.2.1 d hd (by decide)
        let k := π.symm (f.symm ⟨t, ht⟩)
        have htk : (f (π k)).1 = t := by simp [k]
        rw [← htk]
        rcases eq_or_lt_of_le (Fin.zero_le k) with h0k | hlt
        · exact h0k ▸ h0
        · exact L.before_trans h0 (hord 0 k hlt)
      · have h3 := hRp.2.2.1 u hu (by decide)
        let k := π.symm (f.symm ⟨t, ht⟩)
        have htk : (f (π k)).1 = t := by simp [k]
        rw [← htk]
        rcases eq_or_lt_of_le (Fin.le_last k) with hk3 | hlt
        · exact hk3 ▸ h3
        · exact L.before_trans (hord k 3 hlt) h3
  have hbase_card : (Nat.card {L : LinExt α // IsBaseline S L} : ℝ) = 24 * x 0 := by
    have hsum : (Finset.univ.filter fun L : LinExt α => IsBaseline S L).card =
        ∑ π : Equiv.Perm (Fin 4),
          (Finset.univ.filter fun L : LinExt α =>
            ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧ rightModeOf P L = (99, 0)).card := by
      have h := Finset.sum_card_fiberwise_eq_card_filter
        (s := Finset.univ.filter fun L : LinExt α => IsBaseline S L)
        (t := (Finset.univ : Finset (Equiv.Perm (Fin 4)))) (g := ordOf4 f)
      have hfilt : ((Finset.univ.filter fun L : LinExt α => IsBaseline S L).filter
          fun L => ordOf4 f L ∈ Finset.univ) = Finset.univ.filter fun L => IsBaseline S L := by simp
      rw [hfilt] at h; rw [← h]; refine Finset.sum_congr rfl fun π _ => ?_
      apply congrArg Finset.card; ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbase_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsum, Nat.cast_sum, hx0_eq]
    have hterm : ∀ π : Equiv.Perm (Fin 4),
        ((Finset.univ.filter fun L : LinExt α =>
          ordOf4 f L = π ∧ leftModeOf P L = (99, 0) ∧ rightModeOf P L = (99, 0)).card : ℝ) =
        cellVol P (99, 0) (99, 0) := fun π => by
      have h1 := cellVol_eq_card P ((mem_localModes_iff P.aIdx _).2 (Or.inl rfl))
        ((mem_localModes_iff P.bIdx _).2 (Or.inl rfl)) (by simp [acceptsLocal]) (π := π)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1; exact h1.symm
    rw [Finset.sum_congr rfl fun π _ => hterm π, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
    norm_num
  have hx0_pos : 0 < x 0 := by
    have hβ_pos : 0 < β := by
      have h1 : 0 < (1 : ℝ) / (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) := by
        apply div_pos one_pos
        have hn4 : 4 ≤ Fintype.card α := by
          have := Finset.card_le_univ S; omega
        have hc1 : 0 < (Fintype.card α).choose 4 := Nat.choose_pos hn4
        have hc2 : 0 < (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) :=
          Nat.choose_pos (Nat.div_le_self _ 2)
        exact_mod_cast Nat.mul_pos hc1 hc2
      exact h1.trans_le hbase_ge
    have hβ_eq : β = 24 * x 0 / Z := by
      dsimp only [β, Z]; unfold prob; rw [hbase_card]
    rw [hβ_eq, div_pos_iff_of_pos_right hZ_pos] at hβ_pos
    linarith only [hβ_pos]
  -- Evaluate `rowDot ((rows0 cells)[p]?.getD []) x = Z - 3 * ∑_L signOf L (f a) (f b) < 8 * x 0`!
  have hcell_nodup : (cells.map (·.1)).Nodup := by
    rw [← hcells_eq]; exact cellRows_map_fst_nodup P.aIdx P.bIdx
  have hstrict : ∀ p < 6, rowDot ((rows0 cells)[p]?.getD []) x < 8 * x 0 := by
    intro p hp
    have hp_pair : ∃ a b : Fin 4, a < b ∧ pairs[p]? = some (a.val, b.val) := by
      interval_cases p
      · exact ⟨0, 1, by decide, rfl⟩
      · exact ⟨0, 2, by decide, rfl⟩
      · exact ⟨0, 3, by decide, rfl⟩
      · exact ⟨1, 2, by decide, rfl⟩
      · exact ⟨1, 3, by decide, rfl⟩
      · exact ⟨2, 3, by decide, rfl⟩
    obtain ⟨a, b, hab, hpair_p⟩ := hp_pair
    have hbias : θ < signedBias (f a).1 (f b).1 :=
      hσ (finCongr hcard.symm a) (finCongr hcard.symm b) hab
    have hne : (f a).1 ≠ (f b).1 := fun h => hab.ne (f.injective (Subtype.ext h))
    rw [signedBias_eq_avg_sign hne] at hbias
    have hZ_eq : (Fintype.card (LinExt α) : ℝ) = Z := by
      dsimp only [Z]; rw [Nat.card_eq_fintype_card]
    rw [hZ_eq] at hbias
    have hβ_eq : β = 24 * x 0 / Z := by dsimp only [β, Z]; unfold prob; rw [hbase_card]
    have hmul : Z - 3 * ∑ L : LinExt α, signOf L (f a).1 (f b).1 < 8 * x 0 := by
      have h1 : θ * Z < ∑ L : LinExt α, signOf L (f a).1 (f b).1 := (lt_div_iff₀ hZ_pos).1 hbias
      have h2 : 3 * (θ * Z) = Z - 8 * x 0 := by
        dsimp only [θ]; rw [hβ_eq]
        have hneZ : Z ≠ 0 := hZ_pos.ne'
        field_simp [hneZ]; ring
      linarith only [h1, h2]
    -- Rewrite `Z - 3 * ∑ L, signOf L (f a) (f b)` as `rowDot ((rows0 cells)[p]?.getD []) x`!
    have hrow_eq : rowDot ((rows0 cells)[p]?.getD []) x =
        Z - 3 * ∑ L : LinExt α, signOf L (f a).1 (f b).1 := by
      have hrow_p : (rows0 cells)[p]?.getD [] =
          cells.map fun (_, n, s) => (n : Int) - 3 * (s[p]?.getD 0) := by
        unfold rows0; simp [List.getElem?_map, List.getElem?_range hp]
      rw [hrow_p]; unfold rowDot; simp only [List.length_map]
      -- Partition `LinExt α` by `(leftModeOf P L, rightModeOf P L)` into `cells.map (·.1)`:
      have hmem_cells : ∀ L : LinExt α, (leftModeOf P L, rightModeOf P L) ∈ cells.map (·.1) := by
        intro L
        have hLp := leftModeOf_props P L; have hRp := rightModeOf_props P L
        obtain ⟨n, s, hc⟩ := exists_mem_cellRows_of_perm _ _ hLp.1 hRp.1 hLp.2.1 hRp.2.1
        rw [hcells_eq] at hc
        exact List.mem_map.2 ⟨_, hc, rfl⟩
      have hZ_sum : Z - 3 * ∑ L : LinExt α, signOf L (f a).1 (f b).1 =
          ∑ L : LinExt α, (1 - 3 * signOf L (f a).1 (f b).1) := by
        have h1 : Z = ∑ _L : LinExt α, (1 : ℝ) := by rw [← hZ_eq]; simp
        rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hZ_sum]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (LinExt α)))
        (t := (cells.map (·.1)).toFinset)
        (g := fun L => (leftModeOf P L, rightModeOf P L))
        (fun L _ => List.mem_toFinset.2 (hmem_cells L))
        (fun L => (1 : ℝ) - 3 * signOf L (f a).1 (f b).1)
      rw [← hfib, List.sum_toFinset _ hcell_nodup]
      -- Convert `List.range cells.length` sum into `(cells.map (·.1))` sum and match each cell!
      have hrange_eq : ((List.range cells.length).map fun i =>
          ((((cells.map fun (_, n, s) => (n : Int) - 3 * (s[p]?.getD 0))[i]?.getD 0 : Int) : ℝ) *
            x i)).sum =
          (cells.map fun c => (((c.2.1 : Int) - 3 * (c.2.2[p]?.getD 0) : Int) : ℝ) *
            cellVol P c.1.1 c.1.2).sum := by
        have hgen : ∀ (l : List ((LocalMode × LocalMode) × Nat × List Int)),
            ((List.range l.length).map fun i =>
              ((((l.map fun (_, n, s) => (n : Int) - 3 * (s[p]?.getD 0))[i]?.getD 0 : Int) : ℝ) *
                cellVol P (l[i]?.getD (((99, 0), (99, 0)), 0, [])).1.1
                  (l[i]?.getD (((99, 0), (99, 0)), 0, [])).1.2)).sum =
            (l.map fun c => (((c.2.1 : Int) - 3 * (c.2.2[p]?.getD 0) : Int) : ℝ) *
              cellVol P c.1.1 c.1.2).sum := by
          intro l; induction l with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
              List.map_map, Function.comp_def, List.getElem?_cons_zero, Option.getD_some,
              List.getElem?_cons_succ, ih]
        exact hgen cells
      rw [hrange_eq, List.map_map]
      congr 1; apply List.map_congr_left
      intro ci hci
      -- Show for each `ci = ((u, v), n, s) ∈ cells`:
      -- `(n - 3 * s[p]) * cellVol P u v = ∑ L with (lMode, rMode) = (u, v), (1 - 3 * signOf L (f a)
      -- (f b))`!
      have hci_spec := mem_cellRows_spec _ _ (hcells_eq.symm ▸ hci)
      rcases ci with ⟨⟨u, v⟩, n, s⟩
      dsimp only at hci_spec
      obtain ⟨hu, hv, rfl, rfl⟩ := hci_spec
      dsimp only [Function.comp_def]
      set fs := extOrders.filter (fun o =>
        acceptsLocal (groups (getMatch P.aIdx.val)) u o &&
        acceptsLocal (groups (getMatch P.bIdx.val)) v o.reverse)
      have hfib_pi := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun L : LinExt α => (leftModeOf P L, rightModeOf P L) = (u, v))
        (t := (Finset.univ : Finset (Equiv.Perm (Fin 4))))
        (g := ordOf4 f) (fun _ _ => Finset.mem_univ _)
        (fun L => (1 : ℝ) - 3 * signOf L (f a).1 (f b).1)
      rw [← hfib_pi]
      -- Each `π : Equiv.Perm (Fin 4)` contributes `(1 - 3 * sign(π)) * cellVol P u v` if
      -- `permToList π ∈ fs`, else `0`!
      have hpi_term : ∀ π : Equiv.Perm (Fin 4),
          ∑ L ∈ (Finset.univ.filter fun L : LinExt α =>
            (leftModeOf P L, rightModeOf P L) = (u, v)).filter
              (fun L => ordOf4 f L = π), (1 - 3 * signOf L (f a).1 (f b).1) =
          if permToList π ∈ fs then
            (1 - 3 * (if before a.val b.val (permToList π) then (1 : ℝ) else -1)) * cellVol P u v
          else 0 := by
        intro π
        by_cases hmem : permToList π ∈ fs
        · simp only [hmem, ↓reduceIte]
          have hacc : acceptsLocal (groups (getMatch P.aIdx.val)) u (permToList π) = true ∧
              acceptsLocal (groups (getMatch P.bIdx.val)) v (permToList π).reverse = true := by
            have := (List.mem_filter.1 hmem).2; simpa [Bool.and_eq_true] using this
          have hsign : ∀ L ∈ (Finset.univ.filter fun L : LinExt α =>
              (leftModeOf P L, rightModeOf P L) = (u, v)).filter (fun L => ordOf4 f L = π),
              (1 : ℝ) - 3 * signOf L (f a).1 (f b).1 =
              1 - 3 * (if before a.val b.val (permToList π) then (1 : ℝ) else -1) := by
            intro L hL
            have hord := (ordOf4_spec f L π).1 (Finset.mem_filter.1 hL).2
            rw [before_permToList π a b hab.ne]
            unfold signOf
            by_cases hlt : π.symm a < π.symm b
            · have hb : L.Before (f a).1 (f b).1 := by simpa using hord (π.symm a) (π.symm b) hlt
              simp [hlt, hb]
            · have hgt : π.symm b < π.symm a :=
                lt_of_le_of_ne (not_lt.1 hlt) (fun h => hab.ne (π.symm.injective h).symm)
              have hb : ¬ L.Before (f a).1 (f b).1 :=
                L.before_asymm (by simpa using hord (π.symm b) (π.symm a) hgt)
              simp [hlt, hb]
          rw [Finset.sum_congr rfl hsign, Finset.sum_const, nsmul_eq_mul, mul_comm]
          congr 1
          have hcv := cellVol_eq_card P hu hv hacc
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcv
          rw [hcv]
          apply congrArg Nat.cast; apply congrArg Finset.card; ext L
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        · simp only [hmem, ↓reduceIte]
          have hemp : ((Finset.univ.filter fun L : LinExt α =>
              (leftModeOf P L, rightModeOf P L) = (u, v)).filter (fun L => ordOf4 f L = π)) =
                ∅ := by
            ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and]
            rintro hEq rfl
            obtain ⟨hL, hR⟩ := Prod.mk.inj hEq
            have hLp2 := (leftModeOf_props P L).2.1; have hRp2 := (rightModeOf_props P L).2.1
            rw [hL] at hLp2; rw [hR] at hRp2
            exact hmem (List.mem_filter.2 ⟨permToList_mem_extOrders _, by simp [hLp2, hRp2]⟩)
          rw [hemp, Finset.sum_empty]
      rw [Finset.sum_congr rfl fun π _ => hpi_term π]
      have hsp_eq : ((pairs.map fun (i, j) =>
          (fs.map fun o => if before i j o then (1 : Int) else -1).sum)[p]?.getD 0) =
          (fs.map fun o => if before a.val b.val o then (1 : Int) else -1).sum := by
        rw [List.getElem?_map, hpair_p]; rfl
      rw [hsp_eq]
      -- Match the `Finset.univ` sum over `π` with `fs.map ...` via the bijection `permToList`:
      have hfs_nd : fs.Nodup := (by decide : extOrders.Nodup).filter _
      have hsum_fs : (∑ π : Equiv.Perm (Fin 4),
            if permToList π ∈ fs then
              (1 - 3 * (if before a.val b.val (permToList π) then (1 : ℝ) else -1)) * cellVol P u v
            else 0) =
          (fs.map fun o =>
            (1 - 3 * (if before a.val b.val o then (1 : ℝ) else -1)) * cellVol P u v).sum := by
        rw [← Finset.sum_filter, ← List.sum_toFinset _ hfs_nd]
        refine Finset.sum_bij (fun π _ => permToList π)
          (fun π hπ => List.mem_toFinset.2 (Finset.mem_filter.1 hπ).2)
          (fun π₁ _ π₂ _ h => permToList_injective h)
          (fun o ho => by
            have hof := List.mem_toFinset.1 ho
            have hoe := (List.mem_filter.1 hof).1
            exact ⟨listToPerm o hoe,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [permToList_listToPerm]⟩,
              permToList_listToPerm o hoe⟩)
          (fun _ _ => rfl)
      rw [hsum_fs]
      -- Pull `cellVol P u v` out and cast `fs.length - 3 * sum`:
      have hgen_sum : ∀ l : List (List Nat),
          (l.map fun o =>
            (1 - 3 * (if before a.val b.val o then (1 : ℝ) else -1)) * cellVol P u v).sum =
          (((l.length : Int) -
            3 * (l.map fun o => if before a.val b.val o then (1 : Int) else -1).sum : Int) : ℝ) *
            cellVol P u v := by
        intro l; induction l with
        | nil => simp
        | cons o tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Int.cast_sub,
            Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add]
          split_ifs <;> push_cast <;> ring
      exact (hgen_sum fs).symm
    linarith only [hrow_eq, hmul]
  have hvalid_cuts : ∀ c : Chop, checkCut (getMatch P.aIdx.val) (getMatch P.bIdx.val) c = true →
      rowDot (rowOf c true (cells.map (·.1))) x ≤ 0 ∨
      rowDot (rowOf c false (cells.map (·.1))) x ≤ 0 := by
    intro c hc
    have h := cut_disjunction_sound P c hc
    dsimp only at h; simpa only [hcells_eq] using h
  refine fourDisjoint_profile_sound P.aIdx P.bIdx x
    (fun i _ => cellVol_nonneg P _ _) hx0_pos ?_ ?_
  · intro p hp; simpa only [hcells_eq] using hstrict p hp
  · intro c hc; simpa only [hcells_eq] using hvalid_cuts c hc

private lemma choose_margin_dom (n : ℕ) (hn : 5 ≤ n) :
    n ≤ 3 * (n.choose 4 * (n - 4).choose ((n - 4) / 2)) := by
  have hc4 : n ≤ n.choose 4 := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.choose_succ_succ]
      have h3 : 1 ≤ k.choose 3 := Nat.choose_pos (by omega)
      have h4 : k.choose (Nat.succ 3) = k.choose 4 := rfl
      omega
  have hc2 : 1 ≤ (n - 4).choose ((n - 4) / 2) := Nat.choose_pos (Nat.div_le_self _ 2)
  have h1 : n ≤ n.choose 4 * (n - 4).choose ((n - 4) / 2) :=
    hc4.trans (Nat.le_mul_of_pos_right _ hc2)
  omega

/-- **Unconditional Four-Label Disjoint-Omission Balance Theorem**
  (`balance-four-disjoint-full.md`):
in ANY finite `n`-element poset `α` (arbitrary neutral relations, arbitrary cohort sizes, arbitrary
`D`/`U` incomparabilities), every designated antichain `T` with `4 ≤ T.card` and
`HasDisjointOmissions T` contains a pair whose orientation probabilities both exceed
`1 / 3 + 1 / (18 * C(n, 4) * C(n - 4, ⌊(n - 4) / 2⌋))`. -/
theorem four_disjoint_omissions_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 4 ≤ T.card) (hdisj : HasDisjointOmissions T) :
    HasBalanceMargin T (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
  classical
  have hn4 : 4 ≤ Fintype.card α := hcard.trans (Finset.card_le_univ T)
  have hdenom_pos : (0 : ℝ) < (((Fintype.card α).choose 4 *
      (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hn4) (Nat.choose_pos (Nat.div_le_self _ 2))
  -- Case 1: `T` has a pair of twins → `P[a ≺ b] = 1/2`!
  by_cases htwins : ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ ∀ x ∉ T, (x < a ↔ x < b) ∧ (a < x ↔ b < x)
  · obtain ⟨a, ha, b, hb, hne, htw⟩ := htwins
    have h1 := twin_prob_before_eq_half hT ha hb hne htw
    have h2 : prob (fun L : LinExt α => L.Before b a) = 1 / 2 := by
      have hs := prob_before_add (α := α) hne; linarith only [h1, hs]
    have h1ge : (1 : ℝ) ≤ (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hn4) (Nat.choose_pos (Nat.div_le_self _ 2))
    have hle_half : 1 / 3 + 1 / (18 * (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) ≤ 1 / 2 := by
      have hinv : 1 / (18 * (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) ≤ 1 / 18 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [h1ge]
      linarith only [hinv]
    exact ⟨a, ha, b, hb, hne, by linarith only [h1, hle_half], by linarith only [h2, hle_half]⟩
  -- Helper: if some lower distinguisher omits ≥ 3 labels and there are no twins, extract a
  -- one-sided cap-1 triple `S ⊆ T` and apply `cap_one_sided_triple_balance`!
  have hlarge_lower : ∀ (d₀ : α), d₀ ∈ lowerDist T → 3 ≤ (omissionSet T d₀).card →
      HasBalanceMargin T (1 / 3 + 1 / (18 *
        ((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
    intro d₀ hd₀ h3
    obtain ⟨S, hS_sub, hScard⟩ := Finset.exists_subset_card_eq h3
    have hST : S ⊆ T := hS_sub.trans fun t ht => (mem_omissionSet.1 ht).1
    have hcap0 : ∀ d ∈ lowerDist S, (omissionSet S d).card ≤ 0 := by
      intro d hdS
      have hdT : d ∈ lowerDist T := lowerDist_subset_of_subset hT hST hdS
      have hne_om : omissionSet T d ≠ omissionSet T d₀ := by
        intro hEq
        obtain ⟨_, s, hsS, hds⟩ := mem_lowerDist.1 hdS
        have hs_om : s ∈ omissionSet T d := hEq ▸ hS_sub hsS
        exact (mem_omissionSet.1 hs_om).2.1 hds.le
      have hdisj_d := hdisj.1 d hdT d₀ hd₀ hne_om
      have hemp : omissionSet S d = ∅ := by
        rw [omissionSet_subset_eq_inter hST, Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact Finset.disjoint_left.1 hdisj_d (Finset.mem_inter.1 ht).1 (hS_sub (Finset.mem_inter.1
          ht).2)
      simp [hemp]
    have hcap1 : ∀ u ∈ upperDist S, (omissionSet S u).card ≤ 1 := by
      intro u huS
      have huT : u ∈ upperDist T := upperDist_subset_of_subset hT hST huS
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      by_contra hne
      have haS : a ∈ S := (mem_omissionSet.1 ha).1
      have hbS : b ∈ S := (mem_omissionSet.1 hb).1
      have ha_d0 : a ∈ omissionSet T d₀ := hS_sub haS
      have hb_d0 : b ∈ omissionSet T d₀ := hS_sub hbS
      have ha_u : a ∈ omissionSet T u := mem_omissionSet.2 ⟨hST haS, (mem_omissionSet.1 ha).2⟩
      have hb_u : b ∈ omissionSet T u := mem_omissionSet.2 ⟨hST hbS, (mem_omissionSet.1 hb).2⟩
      -- Show `a` and `b` are twins in `T`, contradicting `htwins`!
      refine htwins ⟨a, hST haS, b, hST hbS, hne, fun x hxT => ?_⟩
      rcases mem_outsider_cases hxT with hxD | hxU | hxN
      · have hnot_lt_ab : ¬ a < x ∧ ¬ b < x := ⟨fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) hxD (mem_upperDist.2 ⟨hxT, a,
              hST haS, h⟩),
          fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) hxD (mem_upperDist.2 ⟨hxT, b,
              hST hbS, h⟩)⟩
        refine ⟨?_, ⟨fun h => False.elim (hnot_lt_ab.1 h), fun h => False.elim (hnot_lt_ab.2 h)⟩⟩
        have hom_iff : a ∈ omissionSet T x ↔ b ∈ omissionSet T x := by
          by_cases hEq : omissionSet T x = omissionSet T d₀
          · rw [hEq]; exact ⟨fun _ => hb_d0, fun _ => ha_d0⟩
          · have hd := hdisj.1 x hxD d₀ hd₀ hEq
            exact ⟨fun h => False.elim (Finset.disjoint_left.1 hd h ha_d0),
                   fun h => False.elim (Finset.disjoint_left.1 hd h hb_d0)⟩
        constructor
        · intro hxa
          have hno : a ∉ omissionSet T x := fun hi => (mem_omissionSet.1 hi).2.1 hxa.le
          exact lt_of_mem_lowerDist_not_mem_omission hT hxD (hST hbS) (fun hb' =>
            hno (hom_iff.2 hb'))
        · intro hxb
          have hno : b ∉ omissionSet T x := fun hi => (mem_omissionSet.1 hi).2.1 hxb.le
          exact lt_of_mem_lowerDist_not_mem_omission hT hxD (hST haS) (fun ha' =>
            hno (hom_iff.1 ha'))
      · have hnot_gt_ab : ¬ x < a ∧ ¬ x < b := ⟨fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) (mem_lowerDist.2 ⟨hxT, a,
              hST haS, h⟩) hxU,
          fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT) (mem_lowerDist.2 ⟨hxT, b,
              hST hbS, h⟩) hxU⟩
        refine ⟨⟨fun h => False.elim (hnot_gt_ab.1 h), fun h => False.elim (hnot_gt_ab.2 h)⟩, ?_⟩
        have hom_iff : a ∈ omissionSet T x ↔ b ∈ omissionSet T x := by
          by_cases hEq : omissionSet T x = omissionSet T u
          · rw [hEq]; exact ⟨fun _ => hb_u, fun _ => ha_u⟩
          · have hd := hdisj.2 x hxU u huT hEq
            exact ⟨fun h => False.elim (Finset.disjoint_left.1 hd h ha_u),
                   fun h => False.elim (Finset.disjoint_left.1 hd h hb_u)⟩
        constructor
        · intro hax
          have hno : a ∉ omissionSet T x := fun hi => (mem_omissionSet.1 hi).2.2 hax.le
          exact lt_of_mem_upperDist_not_mem_omission hT hxU (hST hbS) (fun hb' =>
            hno (hom_iff.2 hb'))
        · intro hbx
          have hno : b ∉ omissionSet T x := fun hi => (mem_omissionSet.1 hi).2.2 hbx.le
          exact lt_of_mem_upperDist_not_mem_omission hT hxU (hST haS) (fun ha' =>
            hno (hom_iff.1 ha'))
      · have hiA := (mem_neutral.1 hxN).2 a (hST haS)
        have hiB := (mem_neutral.1 hxN).2 b (hST hbS)
        exact ⟨⟨fun h => False.elim (hiA.1 h.le), fun h => False.elim (hiB.1 h.le)⟩,
               ⟨fun h => False.elim (hiA.2 h.le), fun h => False.elim (hiB.2 h.le)⟩⟩
    have hbal_S : HasBalanceMargin S (1 / 3 + 1 / (6 * (Fintype.card α : ℝ))) := by
      apply hasBalanceMargin_of_dual
      have hcaps' : HasSideCaps (S.map OrderDual.toDual.toEmbedding) 1 0 :=
        hasSideCaps_dual ⟨hcap0, hcap1⟩
      have hcard' : 3 ≤ (S.map OrderDual.toDual.toEmbedding).card := by simp [hScard]
      simpa [Fintype.card_orderDual] using
        cap_one_sided_triple_balance (isDesignatedAntichain_dual (hT.subset hST)) hcaps' hcard'
    have hn5 : 5 ≤ Fintype.card α := by
      have hdnot : d₀ ∉ T := (mem_lowerDist.1 hd₀).1
      have h5 : (insert d₀ T).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hdnot] at h5; omega
    have hdom : 1 / 3 + 1 / (18 * (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) ≤
        1 / 3 + 1 / (6 * (Fintype.card α : ℝ)) := by
      have hnat := choose_margin_dom (Fintype.card α) hn5
      have hr : (Fintype.card α : ℝ) ≤ 3 * (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hdiv : 1 / (18 * (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) ≤
          1 / (6 * (Fintype.card α : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hr]
      linarith only [hdiv]
    obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hbal_S.mono hST
    exact ⟨x, hx, y, hy, hne, hdom.trans h1, hdom.trans h2⟩
  -- Case 2a: some lower distinguisher omits ≥ 3 labels:
  by_cases hbigL : ∃ d₀ ∈ lowerDist T, 3 ≤ (omissionSet T d₀).card
  · obtain ⟨d₀, hd₀, h3⟩ := hbigL; exact hlarge_lower d₀ hd₀ h3
  -- Case 2b: some upper distinguisher omits ≥ 3 labels (by `OrderDual`!):
  by_cases hbigR : ∃ u₀ ∈ upperDist T, 3 ≤ (omissionSet T u₀).card
  · obtain ⟨u₀, hu₀, h3⟩ := hbigR
    apply hasBalanceMargin_of_dual
    let T' := T.map OrderDual.toDual.toEmbedding
    have hT' : IsDesignatedAntichain T' := isDesignatedAntichain_dual hT
    have hcard' : 4 ≤ T'.card := by simp [T', hcard]
    have hom : ∀ x : α, omissionSet T' (OrderDual.toDual x) =
        (omissionSet T x).map OrderDual.toDual.toEmbedding := by
      intro x; ext t'; simp only [T', mem_omissionSet, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨⟨t, ht, hEq⟩, h1, h2⟩; cases hEq; exact ⟨t, ⟨ht, h2, h1⟩, rfl⟩
      · rintro ⟨t, ⟨ht, h1, h2⟩, hEq⟩; cases hEq; exact ⟨⟨t, ht, rfl⟩, h2, h1⟩
    have hld : ∀ x : αᵒᵈ, x ∈ lowerDist T' ↔ OrderDual.ofDual x ∈ upperDist T := by
      intro x; simp only [T', mem_lowerDist, mem_upperDist, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩ => ⟨fun hm => hnot ⟨_, hm, rfl⟩, t, ht, hlt⟩,
             fun ⟨hnot, t, ht, hlt⟩ => ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
               _, ⟨t, ht, rfl⟩, hlt⟩⟩
    have hud : ∀ x : αᵒᵈ, x ∈ upperDist T' ↔ OrderDual.ofDual x ∈ lowerDist T := by
      intro x; simp only [T', mem_upperDist, mem_lowerDist, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ⟨hnot, _, ⟨t, ht, rfl⟩, hlt⟩ => ⟨fun hm => hnot ⟨_, hm, rfl⟩, t, ht, hlt⟩,
             fun ⟨hnot, t, ht, hlt⟩ => ⟨by rintro ⟨y, hy, hyx⟩; exact hnot (by cases hyx; exact hy),
               _, ⟨t, ht, rfl⟩, hlt⟩⟩
    have hdisj' : HasDisjointOmissions T' := by
      refine ⟨fun d₁ hd₁ d₂ hd₂ hne => ?_, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
      · have h1 := hom (OrderDual.ofDual d₁); rw [OrderDual.toDual_ofDual] at h1
        have h2 := hom (OrderDual.ofDual d₂); rw [OrderDual.toDual_ofDual] at h2
        rw [h1, h2] at hne ⊢
        exact (Finset.disjoint_map _).2 (hdisj.2 _ ((hld _).1 hd₁) _ ((hld _).1 hd₂) (fun h =>
          hne (by rw [h])))
      · have h1 := hom (OrderDual.ofDual u₁); rw [OrderDual.toDual_ofDual] at h1
        have h2 := hom (OrderDual.ofDual u₂); rw [OrderDual.toDual_ofDual] at h2
        rw [h1, h2] at hne ⊢
        exact (Finset.disjoint_map _).2 (hdisj.1 _ ((hud _).1 hu₁) _ ((hud _).1 hu₂) (fun h =>
          hne (by rw [h])))
    have htwins' : ¬ ∃ a ∈ T', ∃ b ∈ T', a ≠ b ∧ ∀ x ∉ T', (x < a ↔ x < b) ∧ (a < x ↔ b < x) := by
      rintro ⟨a', ha', b', hb', hne', htw'⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hb'
      refine htwins ⟨a, ha, b, hb, fun h => hne' (congrArg OrderDual.toDual h), fun x hxT => ?_⟩
      have hx' : OrderDual.toDual x ∉ T' := fun h => by
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.1 h; exact hxT (by cases hyx; exact hy)
      have h := htw' (OrderDual.toDual x) hx'
      exact ⟨h.2, h.1⟩
    -- Repeat the exact triple extraction on `T'` with `d₀' = OrderDual.toDual u₀`:
    have hd₀' : OrderDual.toDual u₀ ∈ lowerDist T' := (hld _).2 hu₀
    have h3' : 3 ≤
      (omissionSet T' (OrderDual.toDual u₀)).card := by rw [hom, Finset.card_map]; exact h3
    obtain ⟨S', hS'_sub, hS'card⟩ := Finset.exists_subset_card_eq h3'
    have hS'T' : S' ⊆ T' := hS'_sub.trans fun t ht => (mem_omissionSet.1 ht).1
    have hcap0' : ∀ d ∈ lowerDist S', (omissionSet S' d).card ≤ 0 := by
      intro d hdS
      have hdT : d ∈ lowerDist T' := lowerDist_subset_of_subset hT' hS'T' hdS
      have hne_om : omissionSet T' d ≠ omissionSet T' (OrderDual.toDual u₀) := by
        intro hEq; obtain ⟨_, s, hsS, hds⟩ := mem_lowerDist.1 hdS
        exact (mem_omissionSet.1 (hEq ▸ hS'_sub hsS)).2.1 hds.le
      have hdisj_d := hdisj'.1 d hdT _ hd₀' hne_om
      have hemp : omissionSet S' d = ∅ := by
        rw [omissionSet_subset_eq_inter hS'T', Finset.eq_empty_iff_forall_notMem]
        intro t ht
        exact Finset.disjoint_left.1 hdisj_d (Finset.mem_inter.1 ht).1 (hS'_sub (Finset.mem_inter.1
          ht).2)
      simp [hemp]
    have hcap1' : ∀ u ∈ upperDist S', (omissionSet S' u).card ≤ 1 := by
      intro u huS
      have huT : u ∈ upperDist T' := upperDist_subset_of_subset hT' hS'T' huS
      refine Finset.card_le_one.2 fun a ha b hb => ?_
      by_contra hne
      have haS : a ∈ S' := (mem_omissionSet.1 ha).1
      have hbS : b ∈ S' := (mem_omissionSet.1 hb).1
      have ha_d0 : a ∈ omissionSet T' (OrderDual.toDual u₀) := hS'_sub haS
      have hb_d0 : b ∈ omissionSet T' (OrderDual.toDual u₀) := hS'_sub hbS
      have ha_u : a ∈ omissionSet T' u := mem_omissionSet.2 ⟨hS'T' haS, (mem_omissionSet.1 ha).2⟩
      have hb_u : b ∈ omissionSet T' u := mem_omissionSet.2 ⟨hS'T' hbS, (mem_omissionSet.1 hb).2⟩
      refine htwins' ⟨a, hS'T' haS, b, hS'T' hbS, hne, fun x hxT => ?_⟩
      rcases mem_outsider_cases hxT with hxD | hxU | hxN
      · have hnot : ¬ a < x ∧ ¬ b < x := ⟨fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT') hxD (mem_upperDist.2 ⟨hxT, a,
              hS'T' haS, h⟩),
          fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT') hxD (mem_upperDist.2 ⟨hxT, b,
              hS'T' hbS, h⟩)⟩
        refine ⟨?_, ⟨fun h => False.elim (hnot.1 h), fun h => False.elim (hnot.2 h)⟩⟩
        have hom_iff : a ∈ omissionSet T' x ↔ b ∈ omissionSet T' x := by
          by_cases hEq : omissionSet T' x = omissionSet T' (OrderDual.toDual u₀)
          · rw [hEq]; exact ⟨fun _ => hb_d0, fun _ => ha_d0⟩
          · have hd := hdisj'.1 x hxD _ hd₀' hEq
            exact ⟨fun h => False.elim (Finset.disjoint_left.1 hd h ha_d0),
                   fun h => False.elim (Finset.disjoint_left.1 hd h hb_d0)⟩
        exact ⟨fun hxa => lt_of_mem_lowerDist_not_mem_omission hT' hxD (hS'T' hbS)
            (fun hb' => (mem_omissionSet.1 (hom_iff.2 hb')).2.1 hxa.le),
          fun hxb => lt_of_mem_lowerDist_not_mem_omission hT' hxD (hS'T' haS)
            (fun ha' => (mem_omissionSet.1 (hom_iff.1 ha')).2.1 hxb.le)⟩
      · have hnot : ¬ x < a ∧ ¬ x < b := ⟨fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT') (mem_lowerDist.2 ⟨hxT, a,
              hS'T' haS, h⟩) hxU,
          fun h =>
            Finset.disjoint_left.1 (disjoint_lowerDist_upperDist hT') (mem_lowerDist.2 ⟨hxT, b,
              hS'T' hbS, h⟩) hxU⟩
        refine ⟨⟨fun h => False.elim (hnot.1 h), fun h => False.elim (hnot.2 h)⟩, ?_⟩
        have hom_iff : a ∈ omissionSet T' x ↔ b ∈ omissionSet T' x := by
          by_cases hEq : omissionSet T' x = omissionSet T' u
          · rw [hEq]; exact ⟨fun _ => hb_u, fun _ => ha_u⟩
          · have hd := hdisj'.2 x hxU u huT hEq
            exact ⟨fun h => False.elim (Finset.disjoint_left.1 hd h ha_u),
                   fun h => False.elim (Finset.disjoint_left.1 hd h hb_u)⟩
        exact ⟨fun hax => lt_of_mem_upperDist_not_mem_omission hT' hxU (hS'T' hbS)
            (fun hb' => (mem_omissionSet.1 (hom_iff.2 hb')).2.2 hax.le),
          fun hbx => lt_of_mem_upperDist_not_mem_omission hT' hxU (hS'T' haS)
            (fun ha' => (mem_omissionSet.1 (hom_iff.1 ha')).2.2 hbx.le)⟩
      · have hiA := (mem_neutral.1 hxN).2 a (hS'T' haS)
        have hiB := (mem_neutral.1 hxN).2 b (hS'T' hbS)
        exact ⟨⟨fun h => False.elim (hiA.1 h.le), fun h => False.elim (hiB.1 h.le)⟩,
               ⟨fun h => False.elim (hiA.2 h.le), fun h => False.elim (hiB.2 h.le)⟩⟩
    have hbal_S' : HasBalanceMargin S' (1 / 3 + 1 / (6 * (Fintype.card α : ℝ))) := by
      apply hasBalanceMargin_of_dual
      have hcaps'' : HasSideCaps (S'.map OrderDual.toDual.toEmbedding) 1 0 :=
        hasSideCaps_dual ⟨hcap0', hcap1'⟩
      have hcard'' : 3 ≤ (S'.map OrderDual.toDual.toEmbedding).card := by simp [hS'card]
      simpa [Fintype.card_orderDual] using
        cap_one_sided_triple_balance (isDesignatedAntichain_dual (hT'.subset hS'T')) hcaps'' hcard''
    have hn5 : 5 ≤ Fintype.card α := by
      have hunot : u₀ ∉ T := (mem_upperDist.1 hu₀).1
      have h5 : (insert u₀ T).card ≤ Fintype.card α := Finset.card_le_univ _
      rw [Finset.card_insert_of_notMem hunot] at h5; omega
    have hdom : 1 / 3 + 1 / (18 * (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) ≤
        1 / 3 + 1 / (6 * (Fintype.card α : ℝ)) := by
      have hnat := choose_margin_dom (Fintype.card α) hn5
      have hr : (Fintype.card α : ℝ) ≤ 3 * (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hdiv : 1 / (18 * (((Fintype.card α).choose 4 *
          (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) ≤
          1 / (6 * (Fintype.card α : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hr]
      linarith only [hdiv]
    obtain ⟨x, hx, y, hy, hne, h1, h2⟩ := hbal_S'.mono hS'T'
    exact ⟨x, hx, y, hy, hne, hdom.trans h1, hdom.trans h2⟩
  -- Case 3: all omission sets have size ≤ 2! Pick any 4-subset `S ⊆ T`:
  push Not at hbigL hbigR
  have hcaps : HasSideCaps T 2 2 :=
    ⟨fun d hd => by have := hbigL d hd; omega, fun u hu => by have := hbigR u hu; omega⟩
  obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq hcard
  have hdisjS : HasDisjointOmissions S := by
    refine ⟨fun d₁ hd₁ d₂ hd₂ hne => ?_, fun u₁ hu₁ u₂ hu₂ hne => ?_⟩
    · rw [omissionSet_subset_eq_inter hST, omissionSet_subset_eq_inter hST] at hne ⊢
      have hneT : omissionSet T d₁ ≠ omissionSet T d₂ := fun h => hne (by rw [h])
      exact (hdisj.1 d₁ (lowerDist_subset_of_subset hT hST hd₁)
        d₂ (lowerDist_subset_of_subset hT hST hd₂) hneT).mono
        Finset.inter_subset_left Finset.inter_subset_left
    · rw [omissionSet_subset_eq_inter hST, omissionSet_subset_eq_inter hST] at hne ⊢
      have hneT : omissionSet T u₁ ≠ omissionSet T u₂ := fun h => hne (by rw [h])
      exact (hdisj.2 u₁ (upperDist_subset_of_subset hT hST hu₁)
        u₂ (upperDist_subset_of_subset hT hST hu₂) hneT).mono
        Finset.inter_subset_left Finset.inter_subset_left
  exact (four_disjoint_exact4 (hT.subset hST) hScard hdisjS (hcaps.subset hT hST)).mono hST

/-- Strict `1 / 3` balance corollary of `four_disjoint_omissions_balance`. -/
theorem four_disjoint_omissions_strict_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcard : 4 ≤ T.card) (hdisj : HasDisjointOmissions T) :
    HasStrictBalance T := by
  have hn4 : 4 ≤ Fintype.card α := hcard.trans (Finset.card_le_univ T)
  have hpos : (0 : ℝ) < 1 / (18 *
      (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
    apply div_pos one_pos
    have : (0 : ℝ) < (((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.choose_pos hn4) (Nat.choose_pos (Nat.div_le_self _ 2))
    positivity
  exact hasStrictBalance_of_margin (lt_add_of_pos_right _ hpos)
    (four_disjoint_omissions_balance hT hcard hdisj)

end FourDisjointMain

/-! ### Section 5: Flagged Overlap Graph and Overlap-Budget Transfer -/

section OverlapBudgetTransfer

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]

/-- The flagged overlap graph on a designated antichain `T` (`balance-overlap-thresholds.md`):
distinct `x, y ∈ T` are adjacent iff `{x, y}` occurs as a size-2 omission type on one side and
intersects another distinct nonempty omission type on that same side. -/
def flaggedGraph (T : Finset α) : SimpleGraph T where
  Adj x y := x ≠ y ∧
    ((∃ d₁ ∈ lowerDist T, ∃ d₂ ∈ lowerDist T,
        omissionSet T d₁ = {x.1, y.1} ∧ omissionSet T d₁ ≠ omissionSet T d₂ ∧
        (omissionSet T d₁ ∩ omissionSet T d₂).Nonempty) ∨
     (∃ u₁ ∈ upperDist T, ∃ u₂ ∈ upperDist T,
        omissionSet T u₁ = {x.1, y.1} ∧ omissionSet T u₁ ≠ omissionSet T u₂ ∧
        (omissionSet T u₁ ∩ omissionSet T u₂).Nonempty))
  symm := ⟨fun x y ⟨hne, h⟩ =>
    ⟨hne.symm, h.imp
      (fun ⟨d₁, h1, d₂, h2, hEq, hne', hi⟩ =>
        ⟨d₁, h1, d₂, h2, by rw [hEq, Finset.pair_comm], hne', hi⟩)
      (fun ⟨u₁, h1, u₂, h2, hEq, hne', hi⟩ =>
        ⟨u₁, h1, u₂, h2, by rw [hEq, Finset.pair_comm], hne', hi⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Exact inheritance (`balance-four-disjoint-full.md`, `balance-overlap-thresholds.md`):
for `HasSideCaps T 2 2`, any subset `S ⊆ T` independent in `flaggedGraph T` satisfies
`HasDisjointOmissions S`. -/
theorem hasDisjointOmissions_of_indep_flagged {T S : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hST : S ⊆ T)
    (hind : ∀ x : S, ∀ y : S, x ≠ y → ¬ (flaggedGraph T).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩) :
    HasDisjointOmissions S := by
  classical
  have hside : ∀ (D : Finset α) (hD_sub : ∀ d ∈ D, (omissionSet T d).card ≤ 2)
      (hflag : ∀ d₁ ∈ D, ∀ d₂ ∈ D, ∀ x y : S, x ≠ y →
        omissionSet T d₁ = {x.1, y.1} → omissionSet T d₁ ≠ omissionSet T d₂ →
        (omissionSet T d₁ ∩ omissionSet T d₂).Nonempty → False),
      ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        omissionSet S d₁ ≠ omissionSet S d₂ → Disjoint (omissionSet S d₁) (omissionSet S d₂) := by
    intro D hD_sub hflag d₁ hd₁ d₂ hd₂ hneS
    rw [Finset.disjoint_left]; intro a ha1 ha2
    have haS : a ∈ S := (mem_omissionSet.1 ha1).1
    have haT1 : a ∈ omissionSet T d₁ :=
      (Finset.mem_inter.1 (omissionSet_subset_eq_inter hST d₁ ▸ ha1)).1
    have haT2 : a ∈ omissionSet T d₂ :=
      (Finset.mem_inter.1 (omissionSet_subset_eq_inter hST d₂ ▸ ha2)).1
    have hneT : omissionSet T d₁ ≠ omissionSet T d₂ := fun hEq =>
      hneS (by rw [omissionSet_subset_eq_inter hST, omissionSet_subset_eq_inter hST, hEq])
    -- At least one of `omissionSet S d₁` or `omissionSet S d₂` contains a second element `b ≠ a`:
    have hex : (∃ b ∈ omissionSet S d₁, b ≠ a) ∨ (∃ b ∈ omissionSet S d₂, b ≠ a) := by
      by_contra hno; push Not at hno
      have h1 : omissionSet S d₁ = {a} := by
        ext t; simp only [Finset.mem_singleton]
        exact ⟨fun ht => hno.1 t ht, fun h => h ▸ ha1⟩
      have h2 : omissionSet S d₂ = {a} := by
        ext t; simp only [Finset.mem_singleton]
        exact ⟨fun ht => hno.2 t ht, fun h => h ▸ ha2⟩
      exact hneS (h1.trans h2.symm)
    rcases hex with ⟨b, hb1, hba⟩ | ⟨b, hb2, hba⟩
    · have hbS : b ∈ S := (mem_omissionSet.1 hb1).1
      have hbT1 : b ∈ omissionSet T d₁ :=
        (Finset.mem_inter.1 (omissionSet_subset_eq_inter hST d₁ ▸ hb1)).1
      have hsub : ({a, b} : Finset α) ⊆ omissionSet T d₁ := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl; exact haT1; exact hbT1
      have hEq1 : omissionSet T d₁ = {a, b} :=
        (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hba.symm]; exact hD_sub d₁ hd₁)).symm
      exact hflag d₁ hd₁ d₂ hd₂ ⟨a, haS⟩ ⟨b, hbS⟩ (fun h => hba (congrArg Subtype.val h).symm)
        hEq1 hneT ⟨a, Finset.mem_inter.2 ⟨haT1, haT2⟩⟩
    · have hbS : b ∈ S := (mem_omissionSet.1 hb2).1
      have hbT2 : b ∈ omissionSet T d₂ :=
        (Finset.mem_inter.1 (omissionSet_subset_eq_inter hST d₂ ▸ hb2)).1
      have hsub : ({a, b} : Finset α) ⊆ omissionSet T d₂ := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl; exact haT2; exact hbT2
      have hEq2 : omissionSet T d₂ = {a, b} :=
        (Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hba.symm]; exact hD_sub d₂ hd₂)).symm
      exact hflag d₂ hd₂ d₁ hd₁ ⟨a, haS⟩ ⟨b, hbS⟩ (fun h => hba (congrArg Subtype.val h).symm)
        hEq2 hneT.symm ⟨a, Finset.mem_inter.2 ⟨haT2, haT1⟩⟩
  refine ⟨fun d₁ hd₁ d₂ hd₂ hne => hside (lowerDist T) hcaps.1
      (fun x hx y hy a b hab hEq hne' hi =>
        hind a b hab ⟨fun h => hab (Subtype.ext (congrArg (Subtype.val : T → α) h)),
          Or.inl ⟨x, hx, y, hy, hEq, hne', hi⟩⟩)
      d₁ (lowerDist_subset_of_subset hT hST hd₁) d₂ (lowerDist_subset_of_subset hT hST hd₂) hne,
    fun u₁ hu₁ u₂ hu₂ hne => hside (upperDist T) hcaps.2
      (fun x hx y hy a b hab hEq hne' hi =>
        hind a b hab ⟨fun h => hab (Subtype.ext (congrArg (Subtype.val : T → α) h)),
          Or.inr ⟨x, hx, y, hy, hEq, hne', hi⟩⟩)
      u₁ (upperDist_subset_of_subset hT hST hu₁) u₂ (upperDist_subset_of_subset hT hST hu₂) hne⟩

/-- **Independent 4-Set Flagged Transfer**: any independent 4-subset `S ⊆ T` of `flaggedGraph T`
yields the four-label disjoint-omission balance margin in `T`. -/
theorem indep_four_flagged_balance {T S : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hST : S ⊆ T) (hcard : 4 ≤ S.card)
    (hind : ∀ x : S, ∀ y : S, x ≠ y → ¬ (flaggedGraph T).Adj ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩) :
    HasBalanceMargin T (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) :=
  (four_disjoint_omissions_balance (hT.subset hST) hcard
    (hasDisjointOmissions_of_indep_flagged hT hcaps hST hind)).mono hST

/-- **Overlap-Budget Balance Theorem (`|T| ≥ k + 4`)** (`balance-overlap-thresholds.md`):
if `HasSideCaps T 2 2` and `K ⊆ T` is a vertex cover of `flaggedGraph T` with `K.card + 4 ≤ T.card`,
then `T` satisfies the four-label disjoint-omission balance margin. -/
theorem overlap_budget_balance {T K : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2) (hKT : K ⊆ T) (hsize : K.card + 4 ≤ T.card)
    (hcover : ∀ x y : T, (flaggedGraph T).Adj x y → x.1 ∈ K ∨ y.1 ∈ K) :
    HasBalanceMargin T (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
  let S : Finset α := T \ K
  have hST : S ⊆ T := Finset.sdiff_subset
  have hScard : 4 ≤ S.card := by
    have : S.card = T.card - K.card := Finset.card_sdiff_of_subset hKT; omega
  refine indep_four_flagged_balance hT hcaps hST hScard fun x y _ hadj => ?_
  rcases hcover ⟨x.1, hST x.2⟩ ⟨y.1, hST y.2⟩ hadj with hxK | hyK
  · exact (Finset.mem_sdiff.1 x.2).2 hxK
  · exact (Finset.mem_sdiff.1 y.2).2 hyK

/-- **Conflict-Count Balance Theorem** (`balance-overlap-thresholds.md`):
if `HasSideCaps T 2 2` and the flagged overlap graph has at most `m` edges with `m + 4 ≤ T.card`
(in particular, `|T| ≥ 5` with `≤ 1` flagged pair, `|T| ≥ 6` with `≤ 2`, etc.), then `T` satisfies
the four-label disjoint-omission balance margin. -/
theorem conflict_count_balance {T : Finset α} (hT : IsDesignatedAntichain T)
    (hcaps : HasSideCaps T 2 2)
    [DecidableRel (flaggedGraph T).Adj]
    (hsize : (flaggedGraph T).edgeFinset.card + 4 ≤ T.card) :
    HasBalanceMargin T (1 / 3 + 1 / (18 *
      ((Fintype.card α).choose 4 *
        (Fintype.card α - 4).choose ((Fintype.card α - 4) / 2) : ℕ) : ℝ)) := by
  classical
  -- Pick one endpoint from each edge of `flaggedGraph T` to form a vertex cover `K` of size `≤ #E`.
  have hpick : ∀ e ∈ (flaggedGraph T).edgeFinset, ∃ x : T, x ∈ e := fun e he => by
    have hmem : e ∈ (flaggedGraph T).edgeSet := (SimpleGraph.mem_edgeFinset).1 he
    induction e using Sym2.ind with
    | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
  let pick (e : Sym2 T) : Option α :=
    if he : e ∈ (flaggedGraph T).edgeFinset then some (Classical.choose (hpick e he)).1 else none
  let K : Finset α := (flaggedGraph T).edgeFinset.biUnion fun e =>
    if he : e ∈ (flaggedGraph T).edgeFinset then {(Classical.choose (hpick e he)).1} else ∅
  have hKT : K ⊆ T := by
    intro a ha
    obtain ⟨e, he, hae⟩ := Finset.mem_biUnion.1 ha
    simp only [he, ↓reduceDIte, Finset.mem_singleton] at hae
    exact hae ▸ (Classical.choose (hpick e he)).2
  have hKcard : K.card ≤ (flaggedGraph T).edgeFinset.card := by
    calc K.card
        ≤ ∑ e ∈ (flaggedGraph T).edgeFinset,
            (if he : e ∈ (flaggedGraph T).edgeFinset then
              ({(Classical.choose (hpick e he)).1} : Finset α) else ∅).card :=
                Finset.card_biUnion_le
      _ = ∑ _e ∈ (flaggedGraph T).edgeFinset, 1 := by
          refine Finset.sum_congr rfl fun e he => ?_; simp [he]
      _ = (flaggedGraph T).edgeFinset.card := by simp
  refine overlap_budget_balance hT hcaps hKT (by omega) fun x y hadj => ?_
  have he : s(x, y) ∈ (flaggedGraph T).edgeFinset := (SimpleGraph.mem_edgeFinset).2 hadj
  have hmem : Classical.choose (hpick s(x, y) he) ∈ s(x, y) :=
    Classical.choose_spec (hpick s(x, y) he)
  have hKmem : (Classical.choose (hpick s(x, y) he)).1 ∈ K := by
    refine Finset.mem_biUnion.2 ⟨s(x, y), he, ?_⟩
    simp [he]
  rcases Sym2.mem_iff.1 hmem with hx | hy
  · left; exact hx ▸ hKmem
  · right; exact hy ▸ hKmem

end OverlapBudgetTransfer

end DesignatedAntichainBalance
