import MathProofs.URMTreewidth.State
import MathProofs.URMTreewidth.Glue
import Mathlib.Data.Finset.Sort

/-!
# Virtual Reachability, Subtree Realizations, and Canonical State Projection

Bridges global graph-theoretic bottleneck rank certificates (`Certificate.lean`) with the
canonical local bag states (`State.lean`) along a nice tree decomposition (`NiceTD.lean`):
1. `BagState.cast`, `bottleneckVal_congr_reachStep`, and `mmJoinList_bag_eq_mmJoinBag`:
   clean transport and congruence helpers eliminating boilerplate across DP transitions.
2. `VirtStep` / `VirtReach`: reachability combining real subtree steps (`ReachStep`) with
   virtual outside jumps supported by a rational bag table `outQ : B → B → WithBot ℚ`,
   together with all preservation/equivalence lemmas (`virtReach_iff_reachAt_empty`,
   `virtReach_introV`, `virtReach_forgetV`, `virtReach_introE_move`,
   `virtReach_boundary_iff`, `virtReach_join_left`, `virtReach_comp_strictMonoOn`).
3. `Realizes G w td s k`: witness predicate certifying that a bag state `s` at subtree `td`
   is realized by an actual partial matching `M ⊆ td.introEdges` of weight `k`, saturated
   set `S ⊆ td.allVerts`, rational rank function `r : V → ℚ`, and strictly monotone level
   embedding `φ : Fin s.numLevels → ℚ`, together with `realizes_rescale`, all five
   inductive lifting lemmas (`realizes_leaf`, `realizes_introV`, `realizes_forgetV`,
   `realizes_introE`, `realizes_join`), and `realizes_root_isUniquelyRestricted`.
4. `projState G M r td E_out`: canonical bag state projected from any global bottleneck
   certificate `(M, r)` at any valid subtree context `(td, E_out)`.
-/

namespace URMTreewidth

open Finset Relation

section Helpers

variable {V : Type*} [LinearOrder V]

/-- Clean equality transport for `BagState` along `h : B₁ = B₂`. -/
def BagState.cast {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) : BagState B₂ :=
  h ▸ s

omit [LinearOrder V] in
theorem BagState.cast_numLevels {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) :
    (s.cast h).numLevels = s.numLevels := by
  subst h; rfl

omit [LinearOrder V] in
theorem BagState.cast_sat {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) (u : B₂) :
    (s.cast h).sat u = s.sat ⟨u.1, h ▸ u.2⟩ := by
  subst h; rfl

omit [LinearOrder V] in
theorem BagState.cast_matchedIn {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) (u : B₂) :
    (s.cast h).matchedIn u = s.matchedIn ⟨u.1, h ▸ u.2⟩ := by
  subst h; rfl

omit [LinearOrder V] in
theorem BagState.cast_rank {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) (u : B₂) :
    WithBot.map (Fin.cast (s.cast_numLevels h)) ((s.cast h).rank u) =
      s.rank ⟨u.1, h ▸ u.2⟩ := by
  subst h; dsimp only [BagState.cast]
  cases s.rank u <;> rfl

omit [LinearOrder V] in
theorem BagState.cast_inTab {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) (u v : B₂) :
    WithBot.map (Fin.cast (s.cast_numLevels h)) ((s.cast h).inTab u v) =
      s.inTab ⟨u.1, h ▸ u.2⟩ ⟨v.1, h ▸ v.2⟩ := by
  subst h; dsimp only [BagState.cast]
  cases s.inTab u v <;> rfl

omit [LinearOrder V] in
theorem BagState.cast_outTab {B₁ B₂ : Finset V} (h : B₁ = B₂) (s : BagState B₁) (u v : B₂) :
    WithBot.map (Fin.cast (s.cast_numLevels h)) ((s.cast h).outTab u v) =
      s.outTab ⟨u.1, h ▸ u.2⟩ ⟨v.1, h ▸ v.2⟩ := by
  subst h; dsimp only [BagState.cast]
  cases s.outTab u v <;> rfl

/-- Two `WithBot ℚ` values are equal if and only if they have the same rational lower bounds. -/
theorem withBot_rat_eq_of_le_iff {x y : WithBot ℚ}
    (h : ∀ τ : ℚ, (τ : WithBot ℚ) ≤ x ↔ (τ : WithBot ℚ) ≤ y) : x = y := by
  cases x with
  | bot =>
    cases y with
    | bot => rfl
    | coe q =>
      have := (h q).2 le_rfl
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe q) this)
  | coe q =>
    cases y with
    | bot =>
      have := (h q).1 le_rfl
      exact False.elim (not_le_of_gt (WithBot.bot_lt_coe q) this)
    | coe q' =>
      exact congrArg WithBot.some
        (le_antisymm (WithBot.coe_le_coe.1 ((h q).1 le_rfl))
          (WithBot.coe_le_coe.1 ((h q').2 le_rfl)))

/-- Two `bottleneckVal` calls with equivalent `ReachStep` relations are equal. -/
theorem bottleneckVal_congr_reachStep {G : SimpleGraph V}
    {E₁ E₂ : Set (Sym2 V)} {S₁ S₂ : Finset V} {r₁ r₂ : V → ℚ}
    (hstep : ∀ τ a b, ReachStep G E₁ S₁ r₁ τ a b ↔ ReachStep G E₂ S₂ r₂ τ a b)
    (u v : V) :
    bottleneckVal G E₁ S₁ r₁ u v = bottleneckVal G E₂ S₂ r₂ u v := by
  by_cases huv : u = v
  · rw [huv, bottleneckVal_diag, bottleneckVal_diag]
  · refine withBot_rat_eq_of_le_iff fun τ => ?_
    have h1 := reachAt_iff_bottleneckVal (G := G) (E := E₁) (S := S₁) (r := r₁)
      (τ := τ) (u := u) (v := v)
    have h2 := reachAt_iff_bottleneckVal (G := G) (E := E₂) (S := S₂) (r := r₂)
      (τ := τ) (u := u) (v := v)
    simp only [huv, false_or] at h1 h2
    rw [← h1, ← h2]
    exact ⟨ReflTransGen.mono (fun a b hs => (hstep τ a b).1 hs) _ _,
      ReflTransGen.mono (fun a b hs => (hstep τ a b).2 hs) _ _⟩

/-- `mmJoinList B.toList` of two ambient tables zeroed outside `B` equals `mmJoinBag B` of
their restrictions to `B`. -/
theorem mmJoinList_bag_eq_mmJoinBag (B : Finset V)
    (T₁ T₂ : V → V → WithBot ℚ) (U₁ U₂ : B → B → WithBot ℚ)
    (h₁ : ∀ x y : B, T₁ x.1 y.1 = U₁ x y)
    (h₂ : ∀ x y : B, T₂ x.1 y.1 = U₂ x y)
    (x y : B) :
    mmJoinList B.toList
      (fun a b => if a ∈ B ∧ b ∈ B then T₁ a b else ⊥)
      (fun a b => if a ∈ B ∧ b ∈ B then T₂ a b else ⊥) x.1 y.1 =
      mmJoinBag B U₁ U₂ x y := by
  by_cases hxy : x = y
  · subst hxy; unfold mmJoinBag mmJoinList; rw [mmCloseList_diag, mmCloseList_diag]
  · have hxy1 : x.1 ≠ y.1 := fun eq => hxy (Subtype.ext eq)
    refine withBot_rat_eq_of_le_iff fun τ => ?_
    have hTmem : ∀ a b, (τ : WithBot ℚ) ≤ max
        (if a ∈ B ∧ b ∈ B then T₁ a b else ⊥)
        (if a ∈ B ∧ b ∈ B then T₂ a b else ⊥) →
        a ∈ B.toList ∧ b ∈ B.toList := by
      intro a b hle
      by_contra hnot
      have hB : ¬ (a ∈ B ∧ b ∈ B) := fun h => hnot ⟨mem_toList.2 h.1, mem_toList.2 h.2⟩
      simp only [hB, ↓reduceIte, max_self] at hle
      exact not_le_of_gt (WithBot.bot_lt_coe τ) hle
    have hL := mmCloseList_spec_subset B.toList
      (fun a b => max (if a ∈ B ∧ b ∈ B then T₁ a b else ⊥)
        (if a ∈ B ∧ b ∈ B then T₂ a b else ⊥)) τ x.1 y.1 hTmem
    have hR := mmJoinBag_spec B U₁ U₂ τ x y
    simp only [hxy1, hxy, false_or] at hL hR
    unfold mmJoinList
    rw [hL, hR]
    constructor
    · intro hr
      have hgen : ∀ z (hz : z ∈ B),
          ReflTransGen (fun a b => (τ : WithBot ℚ) ≤ max
            (if a ∈ B ∧ b ∈ B then T₁ a b else ⊥)
            (if a ∈ B ∧ b ∈ B then T₂ a b else ⊥)) x.1 z →
          ReflTransGen (fun a b : B => (τ : WithBot ℚ) ≤ max (U₁ a b) (U₂ a b)) x ⟨z, hz⟩ := by
        intro z hz hr'
        induction hr' with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          have hAB : a ∈ B ∧ b ∈ B := by
            have := hTmem a b hab; exact ⟨mem_toList.1 this.1, mem_toList.1 this.2⟩
          simp only [hAB] at hab
          refine (ih hAB.1).tail ?_
          rwa [h₁ ⟨a, hAB.1⟩ ⟨b, hAB.2⟩, h₂ ⟨a, hAB.1⟩ ⟨b, hAB.2⟩] at hab
      exact hgen y.1 y.2 hr
    · intro hr
      have hgen : ∀ z : B,
          ReflTransGen (fun a b : B => (τ : WithBot ℚ) ≤ max (U₁ a b) (U₂ a b)) x z →
          ReflTransGen (fun a b => (τ : WithBot ℚ) ≤ max
            (if a ∈ B ∧ b ∈ B then T₁ a b else ⊥)
            (if a ∈ B ∧ b ∈ B then T₂ a b else ⊥)) x.1 z.1 := by
        intro z hr'
        induction hr' with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          refine ih.tail ?_
          simp only [a.2, b.2, and_self, ↓reduceIte]
          rwa [h₁ a b, h₂ a b]
      exact hgen y hr

end Helpers

section VirtReach

variable {V : Type*} [LinearOrder V]

/-- Virtual reachability step combining real graph steps in `(G, E, S, r)` with virtual
outside jumps between vertices of bag `B` supported by `outQ : B → B → WithBot ℚ`. -/
def VirtStep (G : SimpleGraph V) (E : Set (Sym2 V)) (S B : Finset V) (r : V → ℚ)
    (outQ : B → B → WithBot ℚ) (τ : ℚ) (a b : V) : Prop :=
  ReachStep G E S r τ a b ∨
    ∃ (ha : a ∈ B) (hb : b ∈ B), (τ : WithBot ℚ) ≤ outQ ⟨a, ha⟩ ⟨b, hb⟩

/-- Virtual reachability relation `ReflTransGen (VirtStep ...)`. -/
def VirtReach (G : SimpleGraph V) (E : Set (Sym2 V)) (S B : Finset V) (r : V → ℚ)
    (outQ : B → B → WithBot ℚ) (τ : ℚ) (u v : V) : Prop :=
  ReflTransGen (VirtStep G E S B r outQ τ) u v

/-- Virtual jump relation induced by `outQ : B → B → WithBot ℚ` at threshold `τ`. -/
def VirtJump (B : Finset V) (outQ : B → B → WithBot ℚ) (τ : ℚ) (a b : V) : Prop :=
  ∃ (ha : a ∈ B) (hb : b ∈ B), (τ : WithBot ℚ) ≤ outQ ⟨a, ha⟩ ⟨b, hb⟩

omit [LinearOrder V] in
theorem virtReach_iff_reachAt_empty {G : SimpleGraph V} {E : Set (Sym2 V)} {S : Finset V}
    {r : V → ℚ} {outQ : (∅ : Finset V) → (∅ : Finset V) → WithBot ℚ} {τ : ℚ} {u v : V} :
    VirtReach G E S ∅ r outQ τ u v ↔ ReachAt G E S r τ u v := by
  have hrel : VirtStep G E S ∅ r outQ τ = ReachStep G E S r τ := by
    funext a b
    apply propext
    exact ⟨fun h => h.elim id fun ⟨ha, _⟩ => False.elim (notMem_empty a ha), Or.inl⟩
  rw [VirtReach, ReachAt, hrel]

omit [LinearOrder V] in
theorem virtReach_mono_outQ {G : SimpleGraph V} {E : Set (Sym2 V)} {S B : Finset V}
    {r : V → ℚ} {outQ₁ outQ₂ : B → B → WithBot ℚ} {τ : ℚ} {u v : V}
    (hle : ∀ x y : B, outQ₁ x y ≤ outQ₂ x y)
    (h : VirtReach G E S B r outQ₁ τ u v) :
    VirtReach G E S B r outQ₂ τ u v :=
  ReflTransGen.mono
    (fun _ _ hs => hs.imp id fun ⟨ha, hb, hτ⟩ => ⟨ha, hb, hτ.trans (hle _ _)⟩)
    _ _ h

omit [LinearOrder V] in
/-- Strict monotone rescaling of `r` and `outQ` preserves `VirtReach`. -/
theorem virtReach_comp_strictMonoOn {G : SimpleGraph V} {E : Set (Sym2 V)} {S B : Finset V}
    {r : V → ℚ} {outQ : B → B → WithBot ℚ} {H : ℚ → ℚ} {Q : Finset ℚ}
    (hH : StrictMonoOn H (↑Q : Set ℚ))
    (hSQ : ∀ w ∈ S, r w ∈ Q)
    (houtQ : ∀ x y : B, ∀ q : ℚ, outQ x y = ↑q → q ∈ Q)
    {τ : ℚ} (hτQ : τ ∈ Q) {u v : V} :
    VirtReach G E S B (H ∘ r) (fun x y => WithBot.map H (outQ x y)) (H τ) u v ↔
      VirtReach G E S B r outQ τ u v := by
  have hstep : ∀ a b : V,
      VirtStep G E S B (H ∘ r) (fun x y => WithBot.map H (outQ x y)) (H τ) a b ↔
        VirtStep G E S B r outQ τ a b := by
    intro a b
    constructor
    · rintro (hs | ⟨ha, hb, hle⟩)
      · exact Or.inl ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
          (hH.le_iff_le hτQ (hSQ a hs.1)).1 hs.2.2.2.2.1,
          (hH.le_iff_le hτQ (hSQ b hs.2.1)).1 hs.2.2.2.2.2⟩
      · dsimp only at hle
        refine Or.inr ⟨ha, hb, ?_⟩
        cases ho : outQ ⟨a, ha⟩ ⟨b, hb⟩ with
        | bot =>
          rw [ho] at hle
          exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (H τ)) hle)
        | coe q =>
          rw [ho, WithBot.map_coe] at hle
          exact WithBot.coe_le_coe.2
            ((hH.le_iff_le hτQ (houtQ ⟨a, ha⟩ ⟨b, hb⟩ q ho)).1 (WithBot.coe_le_coe.1 hle))
    · rintro (hs | ⟨ha, hb, hle⟩)
      · exact Or.inl ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
          (hH.le_iff_le hτQ (hSQ a hs.1)).2 hs.2.2.2.2.1,
          (hH.le_iff_le hτQ (hSQ b hs.2.1)).2 hs.2.2.2.2.2⟩
      · refine Or.inr ⟨ha, hb, ?_⟩
        dsimp only
        cases ho : outQ ⟨a, ha⟩ ⟨b, hb⟩ with
        | bot =>
          rw [ho] at hle
          exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)
        | coe q =>
          rw [ho] at hle
          rw [WithBot.map_coe]
          exact WithBot.coe_le_coe.2
            ((hH.le_iff_le hτQ (houtQ ⟨a, ha⟩ ⟨b, hb⟩ q ho)).2 (WithBot.coe_le_coe.1 hle))
  constructor
  · exact ReflTransGen.mono (fun a b hs => (hstep a b).1 hs) _ _
  · exact ReflTransGen.mono (fun a b hs => (hstep a b).2 hs) _ _

/-- A chain of virtual jumps in a max-min transitive table collapses to a single jump (or
equality). -/
theorem reflTransGen_virtJump_iff {B : Finset V} {outQ : B → B → WithBot ℚ}
    (hout : IsBagMMTable B outQ) {τ : ℚ} {a b : V} :
    ReflTransGen (VirtJump B outQ τ) a b ↔ a = b ∨ VirtJump B outQ τ a b := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | @tail x y _ hxy ih =>
      rcases ih with rfl | ⟨ha, hx, hax⟩
      · exact Or.inr hxy
      · rcases hxy with ⟨hx', hy, hxy⟩
        by_cases hay : a = y
        · exact Or.inl hay
        · refine Or.inr ⟨ha, hy, (le_min hax hxy).trans ?_⟩
          exact hout.trans ⟨a, ha⟩ ⟨x, hx⟩ ⟨y, hy⟩ (fun eq => hay (congrArg Subtype.val eq))
  · rintro (rfl | h)
    · exact .refl
    · exact .single h

/-- At `introV v c` (`v ∉ c.allVerts`), adding `v` to the bag with a max-min transitive
`outQ_p` extending `outQ_c` on `c.bag` creates no new virtual paths between vertices of
`c.allVerts`. -/
theorem virtReach_introV {G : SimpleGraph V} {E : Set (Sym2 V)} {S_c S_p B : Finset V}
    {v : V} {A_c : Finset V} {r_c r_p : V → ℚ}
    {outQ_c : B → B → WithBot ℚ} {outQ_p : ↥(insert v B) → ↥(insert v B) → WithBot ℚ}
    (hB_sub : B ⊆ A_c) (hv_not : v ∉ A_c)
    (hE_vert : ∀ a b, s(a, b) ∈ E → a ∈ A_c ∧ b ∈ A_c)
    (hS_eq : ∀ w ∈ A_c, w ∈ S_p ↔ w ∈ S_c)
    (hr_eq : ∀ w ∈ A_c, r_p w = r_c w)
    (hout_mm : IsBagMMTable (insert v B) outQ_p)
    (hout_eq : ∀ x y : B,
      outQ_p ⟨x.1, mem_insert_of_mem x.2⟩ ⟨y.1, mem_insert_of_mem y.2⟩ = outQ_c x y)
    {τ : ℚ} {x y : V} (hx : x ∈ A_c) (hy : y ∈ A_c)
    (h : VirtReach G E S_p (insert v B) r_p outQ_p τ x y) :
    VirtReach G E S_c B r_c outQ_c τ x y := by
  let R₁ := ReachStep G E S_p r_p τ
  let R₂ := VirtJump (insert v B) outQ_p τ
  let B' : V → Prop := fun z => z ∈ B ∨ z = x ∨ z = y
  have hsw1 : ∀ {a b c : V}, R₁ a b → R₂ b c → B' b := by
    intro a b c hab hbc
    have hbA : b ∈ A_c := (hE_vert a b hab.2.2.1).2
    rcases mem_insert.1 hbc.1 with rfl | hbB
    · exact False.elim (hv_not hbA)
    · exact Or.inl hbB
  have hsw2 : ∀ {a b c : V}, R₂ a b → R₁ b c → B' b := by
    intro a b c hab hbc
    have hbA : b ∈ A_c := (hE_vert b c hbc.2.2.1).1
    rcases mem_insert.1 hab.2.1 with rfl | hbB
    · exact False.elim (hv_not hbA)
    · exact Or.inl hbB
  have hsum : ReflTransGen (Summary B' R₁ R₂) x y :=
    (thresholdJoin (B := B') @hsw1 @hsw2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).1 h
  have hB'_sub : ∀ z, B' z → z ∈ A_c := by
    rintro z (hz | rfl | rfl)
    · exact hB_sub hz
    · exact hx
    · exact hy
  have hR₁_imp : ∀ {a b : V}, R₁ a b → ReachStep G E S_c r_c τ a b := by
    intro a b hab
    have ⟨haA, hbA⟩ := hE_vert a b hab.2.2.1
    exact ⟨(hS_eq a haA).1 hab.1, (hS_eq b hbA).1 hab.2.1, hab.2.2.1, hab.2.2.2.1,
      hr_eq a haA ▸ hab.2.2.2.2.1, hr_eq b hbA ▸ hab.2.2.2.2.2⟩
  have hgen : ∀ z, ReflTransGen (Summary B' R₁ R₂) x z →
      VirtReach G E S_c B r_c outQ_c τ x z := by
    intro z hr
    induction hr with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      rcases hab with ⟨haB', hbB', h1 | h2⟩
      · exact ih.trans (ReflTransGen.mono (fun p q hs => Or.inl (hR₁_imp hs)) _ _ h1)
      · rcases (reflTransGen_virtJump_iff hout_mm).1 h2 with rfl | ⟨haI, hbI, hle⟩
        · exact ih
        · have haB : a ∈ B := by
            rcases mem_insert.1 haI with rfl | h'
            · exact False.elim (hv_not (hB'_sub _ haB'))
            · exact h'
          have hbB : b ∈ B := by
            rcases mem_insert.1 hbI with rfl | h'
            · exact False.elim (hv_not (hB'_sub _ hbB'))
            · exact h'
          refine ih.tail (Or.inr ⟨haB, hbB, ?_⟩)
          rw [← hout_eq ⟨a, haB⟩ ⟨b, hbB⟩]
          exact hle
  exact hgen y hsum

/-- At `forgetV v c`, virtual reachability on `c.bag.erase v` embeds into virtual reachability
on `c.bag`. -/
theorem virtReach_forgetV {G : SimpleGraph V} {E : Set (Sym2 V)} {S B : Finset V}
    {v : V} {r : V → ℚ}
    {outQ_p : ↥(B.erase v) → ↥(B.erase v) → WithBot ℚ} {outQ_c : B → B → WithBot ℚ}
    (hout_eq : ∀ x y : ↥(B.erase v),
      outQ_c ⟨x.1, erase_subset v B x.2⟩ ⟨y.1, erase_subset v B y.2⟩ = outQ_p x y)
    {τ : ℚ} {x y : V}
    (h : VirtReach G E S (B.erase v) r outQ_p τ x y) :
    VirtReach G E S B r outQ_c τ x y := by
  refine ReflTransGen.mono (fun a b hs => ?_) _ _ h
  rcases hs with hs | ⟨ha, hb, hle⟩
  · exact Or.inl hs
  · refine Or.inr ⟨erase_subset v B ha, erase_subset v B hb, ?_⟩
    rw [hout_eq ⟨a, ha⟩ ⟨b, hb⟩]
    exact hle

/-- At `introE u v c` (`u, v ∈ B`, `u ≠ v`), moving edge `e = s(u, v)` from `outQ_c` into `E`
preserves `VirtReach` whenever `outQ_c = mmJoinBag B outQ_p (edgeTab B u v w_e)`. -/
theorem virtReach_introE_move {G : SimpleGraph V} {E : Set (Sym2 V)} {S B : Finset V}
    {r : V → ℚ} {u v : B} (huv : G.Adj u.1 v.1)
    {outQ_p outQ_c : B → B → WithBot ℚ}
    (hw_eq : ∀ w_e : WithBot ℚ,
      (w_e = if u.1 ∈ S ∧ v.1 ∈ S then ↑(min (r u.1) (r v.1)) else ⊥) →
      outQ_c = mmJoinBag B outQ_p (edgeTab B u v w_e))
    {τ : ℚ} {x y : V}
    (h : VirtReach G (insert s(u.1, v.1) E) S B r outQ_p τ x y) :
    VirtReach G E S B r outQ_c τ x y := by
  let w_e : WithBot ℚ := if u.1 ∈ S ∧ v.1 ∈ S then ↑(min (r u.1) (r v.1)) else ⊥
  have houtc : outQ_c = mmJoinBag B outQ_p (edgeTab B u v w_e) := hw_eq w_e rfl
  refine ReflTransGen.trans_induction_on h (fun _ => .refl) (fun {a b} hs => ?_)
    (fun _ _ h1 h2 => h1.trans h2)
  rcases hs with hs | ⟨ha, hb, hle⟩
  · rcases Set.mem_insert_iff.1 hs.2.2.1 with heq | heE
    · have hmin : (τ : WithBot ℚ) ≤ w_e := by
        rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [w_e, hs.1, hs.2.1, and_self, ↓reduceIte]
          exact WithBot.coe_le_coe.2 (le_min hs.2.2.2.2.1 hs.2.2.2.2.2)
        · simp only [w_e, hs.1, hs.2.1, and_self, ↓reduceIte]
          exact WithBot.coe_le_coe.2 (le_min hs.2.2.2.2.2 hs.2.2.2.2.1)
      have hne : u ≠ v := fun eq => huv.ne (congrArg Subtype.val eq)
      rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine .single (Or.inr ⟨u.2, v.2, ?_⟩)
        rw [houtc]
        have hstep : (τ : WithBot ℚ) ≤ max (outQ_p u v) (edgeTab B u v w_e u v) := by
          refine le_max_of_le_right ?_
          simpa [edgeTab, hne] using hmin
        rcases (mmJoinBag_spec B outQ_p (edgeTab B u v w_e) τ u v).2 (.single hstep) with
          he | hle'
        · exact False.elim (hne he)
        · exact hle'
      · refine .single (Or.inr ⟨v.2, u.2, ?_⟩)
        rw [houtc]
        have hstep : (τ : WithBot ℚ) ≤ max (outQ_p v u) (edgeTab B u v w_e v u) := by
          refine le_max_of_le_right ?_
          simpa [edgeTab, Ne.symm hne] using hmin
        rcases (mmJoinBag_spec B outQ_p (edgeTab B u v w_e) τ v u).2 (.single hstep) with
          he | hle'
        · exact False.elim (hne he.symm)
        · exact hle'
    · exact .single (Or.inl ⟨hs.1, hs.2.1, heE, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
  · by_cases hab : (⟨a, ha⟩ : B) = ⟨b, hb⟩
    · have : a = b := congrArg Subtype.val hab
      subst this; exact .refl
    · refine .single (Or.inr ⟨ha, hb, ?_⟩)
      rw [houtc]
      have hstep : (τ : WithBot ℚ) ≤ max (outQ_p ⟨a, ha⟩ ⟨b, hb⟩)
          (edgeTab B u v w_e ⟨a, ha⟩ ⟨b, hb⟩) := le_max_of_le_left hle
      rcases (mmJoinBag_spec B outQ_p (edgeTab B u v w_e) τ ⟨a, ha⟩ ⟨b, hb⟩).2
        (.single hstep) with he | hle'
      · exact False.elim (hab he)
      · exact hle'

/-- At `introE u v c` or `join a b`, virtual reachability between `u, v ∈ B` using `E` and
`outQ` at threshold `τ` is equivalent to `u = v ∨ ↑τ ≤ mmJoinBag B inQ outQ u v`. -/
theorem virtReach_boundary_iff {G : SimpleGraph V} {E : Set (Sym2 V)} {S B : Finset V}
    {r : V → ℚ} {inQ outQ : B → B → WithBot ℚ}
    (hinQ : ∀ x y : B, inQ x y = bottleneckVal G E S r x.1 y.1)
    {τ : ℚ} {u v : B} :
    VirtReach G E S B r outQ τ u.1 v.1 ↔
      u = v ∨ (τ : WithBot ℚ) ≤ mmJoinBag B inQ outQ u v := by
  let R₁ := ReachStep G E S r τ
  let R₂ := VirtJump B outQ τ
  have hsw1 : ∀ {a b c : V}, R₁ a b → R₂ b c → b ∈ B := fun _ hbc => hbc.1
  have hsw2 : ∀ {a b c : V}, R₂ a b → R₁ b c → b ∈ B := fun hab _ => hab.2.1
  have hjoin := thresholdJoin (B := (· ∈ B)) @hsw1 @hsw2 u.2 v.2
  change ReflTransGen (Two R₁ R₂) u.1 v.1 ↔ _
  rw [hjoin, mmJoinBag_spec]
  constructor
  · intro h
    have hgen : ∀ w (hw : w ∈ B),
        ReflTransGen (Summary (· ∈ B) R₁ R₂) u.1 w →
          ReflTransGen (fun x y : B => (τ : WithBot ℚ) ≤ max (inQ x y) (outQ x y)) u ⟨w, hw⟩ := by
      intro w hw hr
      induction hr with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        rcases hab with ⟨haB, hbB, hr1 | hr2⟩
        · rcases reachAt_iff_bottleneckVal.1 hr1 with rfl | hle
          · exact ih haB
          · refine (ih haB).tail (le_max_of_le_left ?_)
            rw [hinQ]; exact hle
        · have hsub : ∀ p q (hp : p ∈ B) (hq : q ∈ B), ReflTransGen R₂ p q →
              ReflTransGen (fun x y : B => (τ : WithBot ℚ) ≤ max (inQ x y) (outQ x y))
                ⟨p, hp⟩ ⟨q, hq⟩ := by
            intro p q hp hq h2
            induction h2 with
            | refl => exact .refl
            | @tail s t _ hst ih2 =>
              exact (ih2 hst.1).tail (le_max_of_le_right hst.2.2)
          exact (ih haB).trans (hsub a b haB hbB hr2)
    exact hgen v.1 v.2 h
  · intro h
    have hgen : ∀ w : B,
        ReflTransGen (fun x y : B => (τ : WithBot ℚ) ≤ max (inQ x y) (outQ x y)) u w →
          ReflTransGen (Summary (· ∈ B) R₁ R₂) u.1 w.1 := by
      intro w hr
      induction hr with
      | refl => exact .refl
      | @tail a b _ hab ih =>
        rcases le_max_iff.1 hab with hle | hle
        · rw [hinQ] at hle
          exact ih.tail ⟨a.2, b.2, Or.inl (reachAt_iff_bottleneckVal.2 (Or.inr hle))⟩
        · exact ih.tail ⟨a.2, b.2, Or.inr (.single ⟨a.2, b.2, hle⟩)⟩
    exact hgen v h

/-- At `join a b`, when `outQ_a = mmJoinBag B outQ_p inQ_b` and `a.allVerts ∩ b.allVerts ⊆ B`,
any virtual path in `(E_a ∪ E_b) ∪ outQ_p` between two vertices `x, y ∈ a.allVerts` projects
to a virtual path in `E_a ∪ outQ_a`. -/
theorem virtReach_join_left {G : SimpleGraph V} {E_a E_b : Set (Sym2 V)}
    {S_a S_b S B A_a A_b : Finset V} {r : V → ℚ}
    {inQ_b outQ_p outQ_a : B → B → WithBot ℚ}
    (hB_a : B ⊆ A_a) (hB_b : B ⊆ A_b) (hinter : A_a ∩ A_b ⊆ B)
    (hEa : ∀ p q, s(p, q) ∈ E_a → p ∈ A_a ∧ q ∈ A_a)
    (hEb : ∀ p q, s(p, q) ∈ E_b → p ∈ A_b ∧ q ∈ A_b)
    (hSa : ∀ w ∈ A_a, w ∈ S ↔ w ∈ S_a)
    (hSb : ∀ w ∈ A_b, w ∈ S ↔ w ∈ S_b)
    (hinQ_b : ∀ p q : B, inQ_b p q = bottleneckVal G E_b S_b r p.1 q.1)
    (houtQ_a : outQ_a = mmJoinBag B outQ_p inQ_b)
    {τ : ℚ} {x y : V} (hx : x ∈ A_a) (hy : y ∈ A_a)
    (h : VirtReach G (E_a ∪ E_b) S B r outQ_p τ x y) :
    VirtReach G E_a S_a B r outQ_a τ x y := by
  let R₁ := ReachStep G E_a S r τ
  let R₂ := VirtStep G E_b S B r outQ_p τ
  have htwo : VirtStep G (E_a ∪ E_b) S B r outQ_p τ = Two R₁ R₂ := by
    funext p q
    apply propext
    constructor
    · rintro (hs | hv)
      · rcases hs.2.2.1 with ha | hb
        · exact Or.inl ⟨hs.1, hs.2.1, ha, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
        · exact Or.inr (Or.inl ⟨hs.1, hs.2.1, hb, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
      · exact Or.inr (Or.inr hv)
    · rintro (ha | hb | hv)
      · exact Or.inl ⟨ha.1, ha.2.1, Or.inl ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.1, ha.2.2.2.2.2⟩
      · exact Or.inl ⟨hb.1, hb.2.1, Or.inr hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2⟩
      · exact Or.inr hv
  let B' : V → Prop := fun z => z ∈ B ∨ z = x ∨ z = y
  have hR₂_verts : ∀ {p q : V}, R₂ p q → p ∈ A_b ∧ q ∈ A_b := by
    intro p q hpq
    rcases hpq with hs | ⟨hp, hq, _⟩
    · exact hEb p q hs.2.2.1
    · exact ⟨hB_b hp, hB_b hq⟩
  have hsw1 : ∀ {p q w : V}, R₁ p q → R₂ q w → B' q := fun {p q _} hpq hqw =>
    Or.inl (hinter (mem_inter.2 ⟨(hEa p q hpq.2.2.1).2, (hR₂_verts hqw).1⟩))
  have hsw2 : ∀ {p q w : V}, R₂ p q → R₁ q w → B' q := fun {_ q w} hpq hqw =>
    Or.inl (hinter (mem_inter.2 ⟨(hEa q w hqw.2.2.1).1, (hR₂_verts hpq).2⟩))
  have hsum : ReflTransGen (Summary B' R₁ R₂) x y :=
    (thresholdJoin (B := B') @hsw1 @hsw2 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).1
      (by rwa [VirtReach, htwo] at h)
  have hB'_a : ∀ z, B' z → z ∈ A_a := by
    rintro z (hz | rfl | rfl)
    · exact hB_a hz
    · exact hx
    · exact hy
  have hR₁_imp : ∀ {p q : V}, R₁ p q → ReachStep G E_a S_a r τ p q := by
    intro p q hpq
    have ⟨hpA, hqA⟩ := hEa p q hpq.2.2.1
    exact ⟨(hSa p hpA).1 hpq.1, (hSa q hqA).1 hpq.2.1, hpq.2.2.1, hpq.2.2.2.1,
      hpq.2.2.2.2.1, hpq.2.2.2.2.2⟩
  have hR₂_to_Sb : ∀ {p q : V}, R₂ p q → VirtStep G E_b S_b B r outQ_p τ p q := by
    intro p q hpq
    rcases hpq with hs | hv
    · have ⟨hpB, hqB⟩ := hEb p q hs.2.2.1
      exact Or.inl ⟨(hSb p hpB).1 hs.1, (hSb q hqB).1 hs.2.1, hs.2.2.1, hs.2.2.2.1,
        hs.2.2.2.2.1, hs.2.2.2.2.2⟩
    · exact Or.inr hv
  have hR₂_ends : ∀ {p q : V}, p ≠ q → ReflTransGen R₂ p q → p ∈ A_b ∧ q ∈ A_b := by
    intro p q hpq hr
    induction hr with
    | refl => exact False.elim (hpq rfl)
    | @tail s t _ hst ih =>
      by_cases hps : p = s
      · subst hps; exact hR₂_verts hst
      · exact ⟨(ih hps).1, (hR₂_verts hst).2⟩
  have hgen : ∀ z, ReflTransGen (Summary B' R₁ R₂) x z →
      VirtReach G E_a S_a B r outQ_a τ x z := by
    intro z hr
    induction hr with
    | refl => exact .refl
    | @tail p q _ hpq ih =>
      rcases hpq with ⟨hpB', hqB', h1 | h2⟩
      · exact ih.trans (ReflTransGen.mono (fun s t hs => Or.inl (hR₁_imp hs)) _ _ h1)
      · by_cases hpeq : p = q
        · subst hpeq; exact ih
        · have ⟨hpAb, hqAb⟩ := hR₂_ends hpeq h2
          have hpB : p ∈ B := hinter (mem_inter.2 ⟨hB'_a p hpB', hpAb⟩)
          have hqB : q ∈ B := hinter (mem_inter.2 ⟨hB'_a q hqB', hqAb⟩)
          have hv : VirtReach G E_b S_b B r outQ_p τ p q :=
            ReflTransGen.mono (fun s t hs => hR₂_to_Sb hs) _ _ h2
          have hjoin_b := (virtReach_boundary_iff hinQ_b (u := ⟨p, hpB⟩) (v := ⟨q, hqB⟩)).1 hv
          rcases hjoin_b with heq | hle
          · exact False.elim (hpeq (congrArg Subtype.val heq))
          · refine ih.tail (Or.inr ⟨hpB, hqB, ?_⟩)
            rw [houtQ_a]
            have hcomm : mmJoinBag B inQ_b outQ_p ⟨p, hpB⟩ ⟨q, hqB⟩ =
                mmJoinBag B outQ_p inQ_b ⟨p, hpB⟩ ⟨q, hqB⟩ := by
              unfold mmJoinBag mmJoinList
              have hfun : (fun s t : B => max (inQ_b s t) (outQ_p s t)) =
                  (fun s t : B => max (outQ_p s t) (inQ_b s t)) := by
                funext s t; exact max_comm _ _
              rw [hfun]
            rwa [← hcomm]
  exact hgen y hsum

end VirtReach

section SubtreeRealization

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Subtree realization witness for bag state `s` at subtree `td` with edge weights `w` and
achieved matching weight `k`. -/
structure Realizes (G : SimpleGraph V) (w : Sym2 V → ℕ) (td : NiceTD V)
    (s : BagState td.bag) (k : ℕ) : Prop where
  exists_witness :
    ∃ (M : Finset (Sym2 V)) (S : Finset V) (r : V → ℚ) (φ : Fin s.numLevels → ℚ),
      IsMatching G M ∧
      M ⊆ td.introEdges ∧
      matchWeight w M = k ∧
      S ⊆ td.allVerts ∧
      satVerts M ⊆ S ∧
      StrictMono φ ∧
      (∀ u ∈ td.allVerts \ td.bag, u ∈ S ↔ u ∈ satVerts M) ∧
      (∀ u : td.bag,
        (u.1 ∈ S ↔ s.sat u = true) ∧
        (u.1 ∈ satVerts M ↔ s.matchedIn u = true) ∧
        (if s.sat u = true then (r u.1 : WithBot ℚ) else ⊥) = WithBot.map φ (s.rank u)) ∧
      (∀ u v, s(u, v) ∈ M → r u = r v) ∧
      (∀ u v : td.bag,
        bottleneckVal G (↑td.introEdges) S r u.1 v.1 = WithBot.map φ (s.inTab u v)) ∧
      (∀ u v, s(u, v) ∈ M →
        ¬ VirtReach G ((↑td.introEdges : Set (Sym2 V)) \ {s(u, v)}) S td.bag r
          (fun x y => WithBot.map φ (s.outTab x y)) (r u) u v)

/-- Strict monotone rescaling of the rational witness preserves `Realizes` invariants. -/
theorem realizes_rescale {G : SimpleGraph V} {E : Set (Sym2 V)}
    {M : Finset (Sym2 V)} {S B : Finset V} {r : V → ℚ} {L : ℕ}
    {sat : B → Bool} {rank : B → WithBot (Fin L)}
    {inTab outTab : B → B → WithBot (Fin L)} {φ : Fin L → ℚ}
    (hMsat : satVerts M ⊆ S) (hφ : StrictMono φ)
    (hrank : ∀ u : B,
      (if sat u = true then (r u.1 : WithBot ℚ) else ⊥) = WithBot.map φ (rank u))
    (hpair : ∀ u v, s(u, v) ∈ M → r u = r v)
    (hin : ∀ u v : B, bottleneckVal G E S r u.1 v.1 = WithBot.map φ (inTab u v))
    (hbr : ∀ u v, s(u, v) ∈ M →
      ¬ VirtReach G (E \ {s(u, v)}) S B r
        (fun x y => WithBot.map φ (outTab x y)) (r u) u v)
    {H : ℚ → ℚ}
    (hH : StrictMonoOn H (↑(Finset.univ.image φ ∪ S.image r) : Set ℚ)) :
    StrictMono (H ∘ φ) ∧
    (∀ u : B,
      (if sat u = true then ((H ∘ r) u.1 : WithBot ℚ) else ⊥) =
        WithBot.map (H ∘ φ) (rank u)) ∧
    (∀ u v, s(u, v) ∈ M → (H ∘ r) u = (H ∘ r) v) ∧
    (∀ u v : B,
      bottleneckVal G E S (H ∘ r) u.1 v.1 = WithBot.map (H ∘ φ) (inTab u v)) ∧
    (∀ u v, s(u, v) ∈ M →
      ¬ VirtReach G (E \ {s(u, v)}) S B (H ∘ r)
        (fun x y => WithBot.map (H ∘ φ) (outTab x y)) ((H ∘ r) u) u v) := by
  let Q := Finset.univ.image φ ∪ S.image r
  have hHφ : StrictMono (H ∘ φ) := fun a b hab =>
    hH (mem_union_left _ (mem_image_of_mem φ (mem_univ a)))
      (mem_union_left _ (mem_image_of_mem φ (mem_univ b))) (hφ hab)
  have hmap_comp : ∀ (x : WithBot (Fin L)),
      WithBot.map (H ∘ φ) x = WithBot.map H (WithBot.map φ x) := fun x => by cases x <;> rfl
  refine ⟨hHφ, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hmap_comp, ← hrank u]
    split_ifs <;> rfl
  · intro u v huv
    exact congrArg H (hpair u v huv)
  · intro u v
    rw [hmap_comp, ← hin u v]
    exact bottleneckVal_comp_strictMonoOn
      (fun x hx y hy hxy => hH (mem_union_right _ hx) (mem_union_right _ hy) hxy) u.1 v.1
  · intro u v huv hreach
    have huS : u ∈ S := hMsat (mem_satVerts.2 ⟨s(u, v), huv, by simp⟩)
    have hfun : (fun x y : B => WithBot.map (H ∘ φ) (outTab x y)) =
        (fun x y : B => WithBot.map H (WithBot.map φ (outTab x y))) := by
      funext x y; exact hmap_comp _
    rw [hfun] at hreach
    have houtQ : ∀ x y : B, ∀ q : ℚ, WithBot.map φ (outTab x y) = ↑q → q ∈ Q := by
      intro x y q hq
      cases ho : outTab x y with
      | bot => rw [ho] at hq; cases hq
      | coe ℓ =>
        rw [ho, WithBot.map_coe] at hq
        rw [← WithBot.coe_injective hq]
        exact mem_union_left _ (mem_image_of_mem φ (mem_univ ℓ))
    exact hbr u v huv
      ((virtReach_comp_strictMonoOn hH
        (fun w hw => mem_union_right _ (mem_image_of_mem r hw))
        houtQ (mem_union_right _ (mem_image_of_mem r huS))).1 hreach)

theorem realizes_leaf (G : SimpleGraph V) (w : Sym2 V → ℕ) (s : BagState NiceTD.leaf.bag) :
    Realizes G w NiceTD.leaf s 0 := by
  have hs : s = BagState.empty := BagState.eq_empty s
  subst hs
  refine ⟨∅, ∅, fun _ => 0, Fin.elim0, IsMatching.empty G, Subset.rfl, by simp [matchWeight],
    Subset.rfl, by simp [satVerts_empty], fun i => Fin.elim0 i, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; simp [NiceTD.allVerts] at hu
  · intro u; exact False.elim (notMem_empty u.1 u.2)
  · intro u v huv; simp at huv
  · intro u; exact False.elim (notMem_empty u.1 u.2)
  · intro u v huv; simp at huv

theorem realizes_introV {G : SimpleGraph V} {t : ℕ} {w : Sym2 V → ℕ}
    {v : V} {c : NiceTD V} (hsub : NiceTD.SubtreeValid G t (NiceTD.introV v c))
    {s_p : BagState (insert v c.bag)} {s_c : BagState c.bag}
    {ι : Fin s_c.numLevels → Fin s_p.numLevels}
    (hstep : IntroVStep v s_p s_c ι) {k : ℕ}
    (hc : Realizes G w c s_c k) :
    Realizes G w (NiceTD.introV v c) s_p k := by
  rcases hc.exists_witness with
    ⟨M, S_c, r_c, φ_c, hM, hMsub, hMw, hSsub, hMsat, hφ_c, hforg, hbag, hpair, hin, hbr⟩
  obtain ⟨hι, hv_unm, hv_in, hbag_eq, htab_eq⟩ := hstep
  obtain ⟨φ_p, hφ_p, hφ_comp⟩ := extend_fin_strictMono hι hφ_c
  have hmap_comp : ∀ x : WithBot (Fin s_c.numLevels),
      WithBot.map φ_p (WithBot.map ι x) = WithBot.map φ_c x := by
    intro x; cases x with
    | bot => rfl
    | coe i => simp [hφ_comp i]
  let vB : ↥(insert v c.bag) := ⟨v, mem_insert_self v c.bag⟩
  let S_p : Finset V := if s_p.sat vB = true then insert v S_c else S_c
  let rv : ℚ := match s_p.rank vB with | ⊥ => 0 | (ℓ : Fin s_p.numLevels) => φ_p ℓ
  let r_p : V → ℚ := fun x => if x = v then rv else r_c x
  have hv_not_Sc : v ∉ S_c := fun h => hsub.1 (hSsub h)
  have hSp_eq : ∀ x ∈ c.allVerts, x ∈ S_p ↔ x ∈ S_c := by
    intro x hx
    have hxv : x ≠ v := fun h => hsub.1 (h ▸ hx)
    dsimp only [S_p]
    split_ifs <;> simp [hxv]
  have hrp_eq : ∀ x ∈ c.allVerts, r_p x = r_c x := by
    intro x hx
    have hxv : x ≠ v := fun h => hsub.1 (h ▸ hx)
    simp [r_p, hxv]
  have hv_not_M : v ∉ satVerts M := fun hvM => hv_not_Sc (hMsat hvM)
  have hv_no_reach : ∀ y : V, v ≠ y → bottleneckVal G (↑c.introEdges) S_p r_p v y = ⊥ := by
    intro y hvy
    cases hb : bottleneckVal G (↑c.introEdges) S_p r_p v y with
    | bot => rfl
    | coe q =>
      have hreach : ReachAt G (↑c.introEdges) S_p r_p q v y :=
        reachAt_iff_bottleneckVal.2 (Or.inr (le_of_eq hb.symm))
      have hvA : v ∈ c.allVerts := by
        have hstep : ∀ a b, a ≠ b → ReachAt G (↑c.introEdges) S_p r_p q a b →
            a ∈ c.allVerts := by
          intro a b hab hr
          induction hr with
          | refl => exact False.elim (hab rfl)
          | @tail p z _ hpz ih =>
            by_cases hap : a = p
            · subst hap; exact (NiceTD.endpoints_mem_allVerts hsub.2.2 hpz.2.2.1).1
            · exact ih hap
        exact hstep v y hvy hreach
      exact False.elim (hsub.1 hvA)
  refine ⟨M, S_p, r_p, φ_p, hM, hMsub, hMw, ?_, ?_, hφ_p, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    dsimp only [NiceTD.allVerts]
    dsimp only [S_p] at hx
    split_ifs at hx
    · rcases mem_insert.1 hx with rfl | hx'
      · exact mem_insert_self x c.allVerts
      · exact mem_insert_of_mem (hSsub hx')
    · exact mem_insert_of_mem (hSsub hx)
  · intro x hx
    have hxS := hMsat hx
    dsimp only [S_p]
    split_ifs
    · exact mem_insert_of_mem hxS
    · exact hxS
  · intro u hu
    dsimp only [NiceTD.allVerts, NiceTD.bag] at hu
    rw [mem_sdiff] at hu
    have huv : u ≠ v := fun h => hu.2 (h ▸ mem_insert_self v c.bag)
    have huA : u ∈ c.allVerts := by
      rcases mem_insert.1 hu.1 with rfl | h'
      · exact False.elim (huv rfl)
      · exact h'
    have huB : u ∉ c.bag := fun h => hu.2 (mem_insert_of_mem h)
    rw [hSp_eq u huA]
    exact hforg u (mem_sdiff.2 ⟨huA, huB⟩)
  · intro u
    dsimp only [NiceTD.bag] at u ⊢
    by_cases huv : u.1 = v
    · have hu_eq : u = vB := Subtype.ext huv
      subst hu_eq
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [S_p]
        split_ifs with hsat
        · simp [vB, hsat]
        · simp [vB, hv_not_Sc, hsat]
      · simp [vB, hv_not_M, hv_unm]
      · by_cases hsat : s_p.sat vB = true
        · have hne : s_p.rank vB ≠ ⊥ := (s_p.valid.rank_ne_bot vB).2 hsat
          cases hr : s_p.rank vB with
          | bot => exact False.elim (hne hr)
          | coe ℓ => simp [vB, hsat, r_p, rv, hr]
        · have heq : s_p.rank vB = ⊥ := by
            by_contra hne
            exact hsat ((s_p.valid.rank_ne_bot vB).1 hne)
          simp [hsat, heq]
    · have huB : u.1 ∈ c.bag := by
        rcases mem_insert.1 u.2 with h | h
        · exact False.elim (huv h)
        · exact h
      let u0 : c.bag := ⟨u.1, huB⟩
      have huA : u.1 ∈ c.allVerts := NiceTD.bag_subset_allVerts c huB
      have ⟨h1, h2, h3⟩ := hbag_eq u0
      have ⟨b1, b2, b3⟩ := hbag u0
      have hu_eq : u = ⟨u0.1, mem_insert_of_mem u0.2⟩ := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [hSp_eq u.1 huA, b1]; exact h1.symm ▸ Iff.rfl
      · rw [b2]; exact h2.symm ▸ Iff.rfl
      · rw [hu_eq, hrp_eq u0.1 huA]; simp only [h1, h3, hmap_comp, ← b3]
  · intro a b hab
    have ⟨ha, hb⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2 (hMsub hab)
    rw [hrp_eq a ha, hrp_eq b hb]
    exact hpair a b hab
  · intro x y
    dsimp only [NiceTD.bag, NiceTD.introEdges] at x y ⊢
    by_cases hxv : x.1 = v
    · have hx_eq : x = vB := Subtype.ext hxv
      subst hx_eq
      rw [hv_in y, WithBot.map_bot]
      by_cases hxy : v = y.1
      · rw [← hxy, bottleneckVal_diag]
      · exact hv_no_reach y.1 hxy
    · by_cases hyv : y.1 = v
      · have hy_eq : y = vB := Subtype.ext hyv
        subst hy_eq
        have hsym_in : s_p.inTab x vB = s_p.inTab vB x := s_p.valid.in_mm.symm x vB
        rw [hsym_in, hv_in x, WithBot.map_bot, bottleneckVal_symm]
        exact hv_no_reach x.1 (Ne.symm hxv)
      · have hxB : x.1 ∈ c.bag := by
          rcases mem_insert.1 x.2 with h | h
          · exact False.elim (hxv h)
          · exact h
        have hyB : y.1 ∈ c.bag := by
          rcases mem_insert.1 y.2 with h | h
          · exact False.elim (hyv h)
          · exact h
        have hEq_bv : bottleneckVal G (↑c.introEdges) S_p r_p x.1 y.1 =
            bottleneckVal G (↑c.introEdges) S_c r_c x.1 y.1 := by
          refine bottleneckVal_congr_reachStep (fun τ a b => ?_) x.1 y.1
          constructor
          · intro hs
            have ⟨haA, hbA⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2 hs.2.2.1
            exact ⟨(hSp_eq a haA).1 hs.1, (hSp_eq b hbA).1 hs.2.1, hs.2.2.1, hs.2.2.2.1,
              hrp_eq a haA ▸ hs.2.2.2.2.1, hrp_eq b hbA ▸ hs.2.2.2.2.2⟩
          · intro hs
            have ⟨haA, hbA⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2 hs.2.2.1
            exact ⟨(hSp_eq a haA).2 hs.1, (hSp_eq b hbA).2 hs.2.1, hs.2.2.1, hs.2.2.2.1,
              (hrp_eq a haA).symm ▸ hs.2.2.2.2.1, (hrp_eq b hbA).symm ▸ hs.2.2.2.2.2⟩
        have hx_eq : x = ⟨x.1, mem_insert_of_mem hxB⟩ := rfl
        have hy_eq : y = ⟨y.1, mem_insert_of_mem hyB⟩ := rfl
        rw [hEq_bv, hx_eq, hy_eq, (htab_eq ⟨x.1, hxB⟩ ⟨y.1, hyB⟩).1, hmap_comp]
        exact hin ⟨x.1, hxB⟩ ⟨y.1, hyB⟩
  · intro a b hab hreach
    have ⟨haA, hbA⟩ := NiceTD.endpoints_mem_allVerts hsub.2.2 (hMsub hab)
    have hE_vert : ∀ p q, s(p, q) ∈ (↑c.introEdges : Set (Sym2 V)) \ {s(a, b)} →
        p ∈ c.allVerts ∧ q ∈ c.allVerts :=
      fun p q hpq => NiceTD.endpoints_mem_allVerts hsub.2.2 hpq.1
    have hout_mm : IsBagMMTable (insert v c.bag) (fun x y => WithBot.map φ_p (s_p.outTab x y)) :=
      ⟨fun x => by
         have hd : s_p.outTab x x = ⊥ := s_p.valid.out_mm.diag x
         rw [hd]; rfl,
       fun x y => by
         have hs : s_p.outTab x y = s_p.outTab y x := s_p.valid.out_mm.symm x y
         rw [hs],
       fun x y z hxz => by
         have hm := withBot_map_mono hφ_p.monotone
         rw [← hm.map_min]
         exact hm (s_p.valid.out_mm.trans x y z hxz)⟩
    have hout_eq : ∀ x y : c.bag,
        WithBot.map φ_p (s_p.outTab ⟨x.1, mem_insert_of_mem x.2⟩ ⟨y.1, mem_insert_of_mem y.2⟩) =
          WithBot.map φ_c (s_c.outTab x y) := fun x y => by
      rw [(htab_eq x y).2, hmap_comp]
    change VirtReach G ((↑c.introEdges : Set (Sym2 V)) \ {s(a, b)}) S_p (insert v c.bag) r_p
      (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r_p a) a b at hreach
    rw [hrp_eq a haA] at hreach
    exact hbr a b hab
      (virtReach_introV (NiceTD.bag_subset_allVerts c) hsub.1 hE_vert hSp_eq hrp_eq
        hout_mm hout_eq haA hbA hreach)

theorem realizes_forgetV {G : SimpleGraph V} {t : ℕ} {w : Sym2 V → ℕ}
    {v : V} {c : NiceTD V} (hsub : NiceTD.SubtreeValid G t (NiceTD.forgetV v c))
    {s_p : BagState (c.bag.erase v)} {s_c : BagState c.bag}
    {ι : Fin s_p.numLevels → Fin s_c.numLevels}
    (hstep : ForgetVStep v hsub.1 s_p s_c ι) {k : ℕ}
    (hc : Realizes G w c s_c k) :
    Realizes G w (NiceTD.forgetV v c) s_p k := by
  rcases hc.exists_witness with
    ⟨M, S, r, φ_c, hM, hMsub, hMw, hSsub, hMsat, hφ_c, hforg, hbag, hpair, hin, hbr⟩
  obtain ⟨hι, hv_matched, _, hbag_eq, htab_eq⟩ := hstep
  let φ_p : Fin s_p.numLevels → ℚ := φ_c ∘ ι
  have hφ_p : StrictMono φ_p := hφ_c.comp hι
  have hmap_comp : ∀ x : WithBot (Fin s_p.numLevels),
      WithBot.map φ_p x = WithBot.map φ_c (WithBot.map ι x) := fun x => by cases x <;> rfl
  refine ⟨M, S, r, φ_p, hM, hMsub, hMw, hSsub, hMsat, hφ_p, ?_, ?_, hpair, ?_, ?_⟩
  · intro u hu
    rw [mem_sdiff] at hu
    by_cases huv : u = v
    · subst huv
      constructor
      · intro huS
        have hsat : s_c.sat ⟨u, hsub.1⟩ = true := (hbag ⟨u, hsub.1⟩).1.1 huS
        exact (hbag ⟨u, hsub.1⟩).2.1.2 (hv_matched hsat)
      · exact fun hm => hMsat hm
    · have huB : u ∉ c.bag := fun h => hu.2 (mem_erase.2 ⟨huv, h⟩)
      exact hforg u (mem_sdiff.2 ⟨hu.1, huB⟩)
  · intro u
    change (u.1 ∈ S ↔ s_p.sat u = true) ∧
      (u.1 ∈ satVerts M ↔ s_p.matchedIn u = true) ∧
      (if s_p.sat u = true then (r u.1 : WithBot ℚ) else ⊥) = WithBot.map φ_p (s_p.rank u)
    let u' : c.bag := ⟨u.1, erase_subset v c.bag u.2⟩
    have ⟨h1, h2, h3⟩ := hbag_eq u
    have ⟨b1, b2, b3⟩ := hbag u'
    refine ⟨?_, ?_, ?_⟩
    · rw [b1, h1]
    · rw [b2, h2]
    · rw [hmap_comp, ← h3, ← b3, h1]
  · intro x y
    change bottleneckVal G (↑c.introEdges) S r x.1 y.1 = WithBot.map φ_p (s_p.inTab x y)
    rw [hmap_comp, ← (htab_eq x y).1]
    exact hin ⟨x.1, erase_subset v c.bag x.2⟩ ⟨y.1, erase_subset v c.bag y.2⟩
  · intro a b hab hreach
    change VirtReach G ((↑c.introEdges : Set (Sym2 V)) \ {s(a, b)}) S (c.bag.erase v) r
      (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r a) a b at hreach
    have hout_eq : ∀ x y : ↥(c.bag.erase v),
        WithBot.map φ_c (s_c.outTab ⟨x.1, erase_subset v c.bag x.2⟩
          ⟨y.1, erase_subset v c.bag y.2⟩) = WithBot.map φ_p (s_p.outTab x y) :=
      fun x y => by rw [(htab_eq x y).2, hmap_comp]
    exact hbr a b hab (virtReach_forgetV hout_eq hreach)

omit [Fintype V] in
/-- Concrete `bottleneckVal` of a single edge `{s(u, v)}` on a bag containing `u` and `v`. -/
private lemma bottleneckVal_singleton_edge {G : SimpleGraph V} {S B : Finset V} {r : V → ℚ}
    {u v : B} (huv : G.Adj u.1 v.1) (x y : B) :
    bottleneckVal G {s(u.1, v.1)} S r x.1 y.1 =
      edgeTab B u v (if u.1 ∈ S ∧ v.1 ∈ S then ↑(min (r u.1) (r v.1)) else ⊥) x y := by
  let w_e : WithBot ℚ := if u.1 ∈ S ∧ v.1 ∈ S then ↑(min (r u.1) (r v.1)) else ⊥
  by_cases hxy : x = y
  · subst hxy; rw [bottleneckVal_diag]; simp [edgeTab]
  · have hxy1 : x.1 ≠ y.1 := fun eq => hxy (Subtype.ext eq)
    have hpair_iff : (x = u ∧ y = v) ∨ (x = v ∧ y = u) ↔ s(x.1, y.1) = s(u.1, v.1) := by
      rw [Sym2.eq_iff]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
        · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
    refine withBot_rat_eq_of_le_iff fun τ => ?_
    have h1 := reachAt_iff_bottleneckVal (G := G) (E := {s(u.1, v.1)}) (S := S)
      (r := r) (τ := τ) (u := x.1) (v := y.1)
    simp only [hxy1, false_or] at h1
    rw [← h1]
    constructor
    · intro hr
      have hstep : ∀ a b, a ≠ b → ReachAt G {s(u.1, v.1)} S r τ a b →
          s(a, b) = s(u.1, v.1) ∧ u.1 ∈ S ∧ v.1 ∈ S ∧ τ ≤ r u.1 ∧ τ ≤ r v.1 := by
        intro a b hab hr'
        induction hr' with
        | refl => exact False.elim (hab rfl)
        | @tail p q _ hpq ih =>
          have hpqe : s(p, q) = s(u.1, v.1) := Set.mem_singleton_iff.1 hpq.2.2.1
          have huv_ok : u.1 ∈ S ∧ v.1 ∈ S ∧ τ ≤ r u.1 ∧ τ ≤ r v.1 := by
            rcases Sym2.eq_iff.1 hpqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hpq.1, hpq.2.1, hpq.2.2.2.2.1, hpq.2.2.2.2.2⟩
            · exact ⟨hpq.2.1, hpq.1, hpq.2.2.2.2.2, hpq.2.2.2.2.1⟩
          by_cases hap : a = p
          · subst hap; exact ⟨hpqe, huv_ok⟩
          · have ⟨hpe, _⟩ := ih hap
            rcases Sym2.eq_iff.1 (hpe.trans hpqe.symm) with ⟨_, hq⟩ | ⟨hq, _⟩
            · exact False.elim (hpq.2.2.2.1.ne hq)
            · exact False.elim (hab hq)
      have ⟨hpe, huS, hvS, hru, hrv⟩ := hstep x.1 y.1 hxy1 hr
      have hcond := hpair_iff.2 hpe
      simp only [edgeTab, hxy, ↓reduceIte, hcond, huS, hvS, and_self]
      exact WithBot.coe_le_coe.2 (le_min hru hrv)
    · intro hle
      by_cases hcond : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
      · simp only [edgeTab, hxy, ↓reduceIte, hcond] at hle
        by_cases huvS : u.1 ∈ S ∧ v.1 ∈ S
        · simp only [huvS, and_self, ↓reduceIte] at hle
          have hmin := WithBot.coe_le_coe.1 hle
          rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .single ⟨huvS.1, huvS.2, Set.mem_singleton _, huv,
              hmin.trans (min_le_left _ _), hmin.trans (min_le_right _ _)⟩
          · exact .single ⟨huvS.2, huvS.1, by rw [Sym2.eq_swap]; exact Set.mem_singleton _,
              huv.symm, hmin.trans (min_le_right _ _), hmin.trans (min_le_left _ _)⟩
        · simp only [huvS, ↓reduceIte] at hle
          exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)
      · simp only [edgeTab, hxy, ↓reduceIte, hcond] at hle
        exact False.elim (not_le_of_gt (WithBot.bot_lt_coe τ) hle)

theorem realizes_introE {G : SimpleGraph V} {t : ℕ} {w : Sym2 V → ℕ}
    {u v : V} {c : NiceTD V} (hsub : NiceTD.SubtreeValid G t (NiceTD.introE u v c))
    {pick : Bool} {s_p s_c : BagState c.bag}
    {jo : JointOrder2 s_p.numLevels s_c.numLevels}
    (hstep : IntroEStep ⟨u, hsub.2.1⟩ ⟨v, hsub.2.2.1⟩ pick s_p s_c jo) {k : ℕ}
    (hc : Realizes G w c s_c k) :
    Realizes G w (NiceTD.introE u v c) s_p (if pick then k + w s(u, v) else k) := by
  rcases hc.exists_witness with
    ⟨M_c, S, r, φ_c, hM_c, hMsub_c, hMw_c, hSsub, hMsat_c, hφ_c, hforg, hbag, hpair_c, hin_c, hbr_c⟩
  obtain ⟨hvertex, hin_eq, hout_eq, hpick⟩ := hstep
  obtain ⟨φ_J, hφ_J, hφ_J_comp⟩ := extend_fin_strictMono jo.mono₂ hφ_c
  let φ_p : Fin s_p.numLevels → ℚ := φ_J ∘ jo.ι₁
  have hφ_p : StrictMono φ_p := hφ_J.comp jo.mono₁
  have hmap_c : ∀ x : WithBot (Fin s_c.numLevels),
      WithBot.map φ_J (WithBot.map jo.ι₂ x) = WithBot.map φ_c x := by
    intro x; cases x with | bot => rfl | coe i => simp [hφ_J_comp i]
  have hmap_p : ∀ x : WithBot (Fin s_p.numLevels),
      WithBot.map φ_J (WithBot.map jo.ι₁ x) = WithBot.map φ_p x := fun x => by cases x <;> rfl
  let uB : c.bag := ⟨u, hsub.2.1⟩
  let vB : c.bag := ⟨v, hsub.2.2.1⟩
  have hsat_eq : ∀ x : c.bag, s_p.sat x = s_c.sat x := fun x => (hvertex x).1
  have hrank_eq : ∀ x : c.bag,
      WithBot.map φ_p (s_p.rank x) = WithBot.map φ_c (s_c.rank x) := fun x => by
    rw [← hmap_p, (hvertex x).2, hmap_c]
  have hr_u : (if u ∈ S then (r u : WithBot ℚ) else ⊥) = WithBot.map φ_p (s_p.rank uB) := by
    rw [hrank_eq uB, ← (hbag uB).2.2]
    have hiff : (u ∈ S) ↔ (s_c.sat uB = true) := (hbag uB).1
    by_cases hu : u ∈ S
    · simp only [hu, hiff.1 hu, ↓reduceIte, uB]
    · have hsf : s_c.sat uB ≠ true := fun h => hu (hiff.2 h)
      simp only [hu, hsf, Bool.false_eq_true, ↓reduceIte]
  have hr_v : (if v ∈ S then (r v : WithBot ℚ) else ⊥) = WithBot.map φ_p (s_p.rank vB) := by
    rw [hrank_eq vB, ← (hbag vB).2.2]
    have hiff : (v ∈ S) ↔ (s_c.sat vB = true) := (hbag vB).1
    by_cases hv : v ∈ S
    · simp only [hv, hiff.1 hv, ↓reduceIte, vB]
    · have hsf : s_c.sat vB ≠ true := fun h => hv (hiff.2 h)
      simp only [hv, hsf, Bool.false_eq_true, ↓reduceIte]
  let w_eQ : WithBot ℚ := if u ∈ S ∧ v ∈ S then ↑(min (r u) (r v)) else ⊥
  have hw_eQ : w_eQ =
      WithBot.map φ_J (min (WithBot.map jo.ι₁ (s_p.rank uB))
        (WithBot.map jo.ι₁ (s_p.rank vB))) := by
    rw [(withBot_map_mono hφ_J.monotone).map_min, hmap_p, hmap_p, ← hr_u, ← hr_v]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [w_eQ, hu, hv]
  have houtQ_eq : (fun x y : c.bag => WithBot.map φ_c (s_c.outTab x y)) =
      mmJoinBag c.bag (fun x y => WithBot.map φ_p (s_p.outTab x y))
        (edgeTab c.bag uB vB w_eQ) := by
    funext x y
    rw [← hmap_c (s_c.outTab x y)]
    have hxy := congrFun (congrFun hout_eq x) y
    rw [hxy, ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
    congr 1
    · funext a b; exact hmap_p _
    · funext a b; rw [edgeTab_map, ← hw_eQ]
  have hinQ_eq : (fun x y : c.bag => WithBot.map φ_p (s_p.inTab x y)) =
      mmJoinBag c.bag (fun x y => WithBot.map φ_c (s_c.inTab x y))
        (edgeTab c.bag uB vB w_eQ) := by
    funext x y
    rw [← hmap_p (s_p.inTab x y)]
    have hxy := congrFun (congrFun hin_eq x) y
    rw [hxy, ← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone]
    congr 1
    · funext a b; exact hmap_c _
    · funext a b; rw [edgeTab_map, ← hw_eQ]
  have hin_p : ∀ x y : c.bag,
      bottleneckVal G (↑(insert s(u, v) c.introEdges)) S r x.1 y.1 =
        WithBot.map φ_p (s_p.inTab x y) := by
    intro x y
    have hunion : (↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) =
        (↑c.introEdges : Set (Sym2 V)) ∪ {s(u, v)} := by
      ext e; simp
    rw [hunion]
    have hsep : ∀ {a b z : V}, s(a, b) ∈ (↑c.introEdges : Set (Sym2 V)) →
        s(b, z) ∈ ({s(u, v)} : Set (Sym2 V)) → b ∈ c.bag := by
      intro a b z _ hbz
      rcases Sym2.eq_iff.1 (Set.mem_singleton_iff.1 hbz) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hsub.2.1
      · exact hsub.2.2.1
    rw [bottleneckVal_union_eq_mmJoinList hsep x.2 y.2, congrFun (congrFun hinQ_eq x) y]
    exact mmJoinList_bag_eq_mmJoinBag c.bag _ _ _ _ hin_c
      (fun a b => bottleneckVal_singleton_edge (u := uB) (v := vB) hsub.1 a b) x y
  cases pick with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpick ⊢
    refine ⟨M_c, S, r, φ_p, hM_c, hMsub_c.trans (subset_insert _ _), hMw_c,
      hSsub, hMsat_c, hφ_p, hforg, ?_, hpair_c, hin_p, ?_⟩
    · intro x
      dsimp only [NiceTD.bag] at x ⊢
      have ⟨b1, b2, b3⟩ := hbag x
      refine ⟨by rw [hsat_eq]; exact b1, by rw [hpick]; exact b2, ?_⟩
      simp only [hsat_eq, hrank_eq, b3]
    · intro a b hab hreach
      have hne : s(a, b) ≠ s(u, v) := fun eq => hsub.2.2.2.1 (eq ▸ hMsub_c hab)
      have heq_set : (↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) \ {s(a, b)} =
          insert s(u, v) ((↑c.introEdges : Set (Sym2 V)) \ {s(a, b)}) := by
        ext e; simp only [coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun rfl => Or.inl rfl) (fun he => Or.inr ⟨he, h2⟩),
          fun h => h.elim (fun he => ⟨Or.inl he, by rw [he]; exact hne.symm⟩)
            (fun ⟨he, h2⟩ => ⟨Or.inr he, h2⟩)⟩
      change VirtReach G ((↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) \ {s(a, b)}) S c.bag r
        (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r a) a b at hreach
      rw [heq_set] at hreach
      exact hbr_c a b hab
        (virtReach_introE_move (u := uB) (v := vB) hsub.1 (fun _ hw => by subst hw; exact houtQ_eq)
          hreach)
  | true =>
    simp only [↓reduceIte] at hpick ⊢
    obtain ⟨hu_sat, hv_sat, hu_unm, hv_unm, huv_rank, hbridge_lt, hmatched_eq⟩ := hpick
    let M_p := insert s(u, v) M_c
    have huv_notM : s(u, v) ∉ M_c := fun h => hsub.2.2.2.1 (hMsub_c h)
    have hu_notM : u ∉ satVerts M_c := fun h => by
      have := (hbag uB).2.1.1 h; rw [hu_unm] at this; cases this
    have hv_notM : v ∉ satVerts M_c := fun h => by
      have := (hbag vB).2.1.1 h; rw [hv_unm] at this; cases this
    have hM_p : IsMatching G M_p := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases mem_insert.1 he with rfl | he'
        · exact G.mem_edgeSet.2 hsub.1
        · exact hM_c.1 e he'
      · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
        rcases mem_insert.1 he₁ with rfl | he₁' <;> rcases mem_insert.1 he₂ with rfl | he₂'
        · exact hne rfl
        · rcases Sym2.mem_iff.1 hx₁ with rfl | rfl
          · exact hu_notM (mem_satVerts.2 ⟨e₂, he₂', hx₂⟩)
          · exact hv_notM (mem_satVerts.2 ⟨e₂, he₂', hx₂⟩)
        · rcases Sym2.mem_iff.1 hx₂ with rfl | rfl
          · exact hu_notM (mem_satVerts.2 ⟨e₁, he₁', hx₁⟩)
          · exact hv_notM (mem_satVerts.2 ⟨e₁, he₁', hx₁⟩)
        · exact hM_c.2 e₁ he₁' e₂ he₂' hne x hx₁ hx₂
    have hMw_p : matchWeight w M_p = k + w s(u, v) := by
      rw [← hMw_c]; simp only [M_p, matchWeight, sum_insert huv_notM, add_comm]
    have hsatM_p : satVerts M_p = insert u (insert v (satVerts M_c)) := by
      ext x
      simp only [M_p, mem_satVerts, mem_insert]
      constructor
      · rintro ⟨e, rfl | he, hx⟩
        · rcases Sym2.mem_iff.1 hx with rfl | rfl <;> simp
        · exact Or.inr (Or.inr ⟨e, he, hx⟩)
      · rintro (hxu | hxv | ⟨e, he, hx⟩)
        · subst hxu; exact ⟨s(x, v), Or.inl rfl, by simp⟩
        · subst hxv; exact ⟨s(u, x), Or.inl rfl, by simp⟩
        · exact ⟨e, Or.inr he, hx⟩
    have huS : u ∈ S := (hbag uB).1.2 hu_sat
    have hvS : v ∈ S := (hbag vB).1.2 hv_sat
    have hru_eq_rv : r u = r v := by
      have h1 := (hbag uB).2.2
      simp only [uB, hu_sat, ↓reduceIte] at h1
      have h2 := (hbag vB).2.2
      simp only [vB, hv_sat, ↓reduceIte] at h2
      rw [huv_rank] at h1
      exact WithBot.coe_injective (h1.trans h2.symm)
    refine ⟨M_p, S, r, φ_p, hM_p, insert_subset_insert s(u, v) hMsub_c, hMw_p,
      hSsub, by rw [hsatM_p]; exact insert_subset huS (insert_subset hvS hMsat_c),
      hφ_p, ?_, ?_, ?_, hin_p, ?_⟩
    · intro x hx
      rw [mem_sdiff] at hx
      have hxu : x ≠ u := fun h => hx.2 (h ▸ hsub.2.1)
      have hxv : x ≠ v := fun h => hx.2 (h ▸ hsub.2.2.1)
      rw [hsatM_p, mem_insert, mem_insert]
      simp only [hxu, hxv, false_or]
      exact hforg x (mem_sdiff.2 hx)
    · intro x
      dsimp only [NiceTD.bag] at x ⊢
      have ⟨b1, b2, b3⟩ := hbag x
      refine ⟨by rw [hsat_eq]; exact b1, ?_, ?_⟩
      · rw [hsatM_p, hmatched_eq x]
        simp only [mem_insert, Bool.or_eq_true, decide_eq_true_eq, Subtype.ext_iff]
        rw [b2]; tauto
      · simp only [hsat_eq, hrank_eq, b3]
    · intro a b hab
      rcases mem_insert.1 hab with heq | hab'
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hru_eq_rv
        · exact hru_eq_rv.symm
      · exact hpair_c a b hab'
    · intro a b hab hreach
      change VirtReach G ((↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) \ {s(a, b)}) S c.bag r
        (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r a) a b at hreach
      rcases mem_insert.1 hab with heq | hab'
      · have heq_set : (↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) \ {s(u, v)} =
            (↑c.introEdges : Set (Sym2 V)) := by
          ext e
          simp only [coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => False.elim (h2 h)) id,
            fun he => ⟨Or.inr he, fun h => hsub.2.2.2.1 (h ▸ he)⟩⟩
        have huv_reach : VirtReach G (↑c.introEdges) S c.bag r
            (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r u) u v := by
          rcases Sym2.eq_iff.1 heq with ⟨hau, hbv⟩ | ⟨hav, hbu⟩
          · subst a; subst b; rwa [heq_set] at hreach
          · subst a; subst b
            have hsw : s(v, u) = s(u, v) := Sym2.eq_swap
            rw [hsw, heq_set] at hreach
            rw [← hru_eq_rv] at hreach
            have hsym : ∀ {p q},
                VirtStep G (↑c.introEdges) S c.bag r
                  (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r u) p q →
                VirtStep G (↑c.introEdges) S c.bag r
                  (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r u) q p := by
              rintro p q (hs | ⟨hp, hq, hle⟩)
              · exact Or.inl ⟨hs.2.1, hs.1, by rw [Sym2.eq_swap]; exact hs.2.2.1,
                  hs.2.2.2.1.symm, hs.2.2.2.2.2, hs.2.2.2.2.1⟩
              · exact Or.inr ⟨hq, hp, by
                  dsimp only at hle ⊢
                  have hs : s_p.outTab ⟨q, hq⟩ ⟨p, hp⟩ = s_p.outTab ⟨p, hp⟩ ⟨q, hq⟩ :=
                    s_p.valid.out_mm.symm _ _
                  rwa [hs]⟩
            have hrev : ∀ p q, VirtReach G (↑c.introEdges) S c.bag r
                  (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r u) p q →
                VirtReach G (↑c.introEdges) S c.bag r
                  (fun x y => WithBot.map φ_p (s_p.outTab x y)) (r u) q p := by
              intro p q hr
              induction hr with
              | refl => exact .refl
              | tail _ hs ih => exact (ReflTransGen.single (hsym hs)).trans ih
            exact hrev v u hreach
        rcases (virtReach_boundary_iff (fun x y => (hin_c x y).symm)
            (u := uB) (v := vB)).1 huv_reach with heq_uv | hle
        · exact hsub.1.ne (congrArg Subtype.val heq_uv)
        · have hltQ : mmJoinBag c.bag (fun x y => WithBot.map φ_c (s_c.inTab x y))
              (fun x y => WithBot.map φ_p (s_p.outTab x y)) uB vB < (r u : WithBot ℚ) := by
            have hmap_lt : WithBot.map φ_J
                (mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
                  (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) uB vB) <
                WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.rank uB)) := by
              cases h1 : mmJoinBag c.bag (fun x y => WithBot.map jo.ι₂ (s_c.inTab x y))
                  (fun x y => WithBot.map jo.ι₁ (s_p.outTab x y)) uB vB with
              | bot =>
                cases h2 : WithBot.map jo.ι₁ (s_p.rank uB) with
                | bot => rw [h1, h2] at hbridge_lt; exact False.elim ((lt_irrefl _) hbridge_lt)
                | coe j => exact WithBot.bot_lt_coe _
              | coe i =>
                cases h2 : WithBot.map jo.ι₁ (s_p.rank uB) with
                | bot => rw [h1, h2] at hbridge_lt; exact False.elim (not_lt_bot hbridge_lt)
                | coe j =>
                  rw [h1, h2] at hbridge_lt
                  exact WithBot.coe_lt_coe.2 (hφ_J (WithBot.coe_lt_coe.1 hbridge_lt))
            rw [← mmJoinBag_map_mono c.bag φ_J hφ_J.monotone] at hmap_lt
            have hfun1 : (fun x y : c.bag => WithBot.map φ_J (WithBot.map jo.ι₂ (s_c.inTab x y))) =
                (fun x y => WithBot.map φ_c (s_c.inTab x y)) := by funext x y; exact hmap_c _
            have hfun2 : (fun x y : c.bag => WithBot.map φ_J (WithBot.map jo.ι₁ (s_p.outTab x y))) =
                (fun x y => WithBot.map φ_p (s_p.outTab x y)) := by funext x y; exact hmap_p _
            rw [hfun1, hfun2, hmap_p, ← hr_u] at hmap_lt
            simpa [huS] using hmap_lt
          exact not_le_of_gt hltQ hle
      · have hne : s(a, b) ≠ s(u, v) := fun eq => hsub.2.2.2.1 (eq ▸ hMsub_c hab')
        have heq_set : (↑(insert s(u, v) c.introEdges) : Set (Sym2 V)) \ {s(a, b)} =
            insert s(u, v) ((↑c.introEdges : Set (Sym2 V)) \ {s(a, b)}) := by
          ext e; simp only [coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun rfl => Or.inl rfl) (fun he => Or.inr ⟨he, h2⟩),
            fun h => h.elim (fun he => ⟨Or.inl he, by rw [he]; exact hne.symm⟩)
              (fun ⟨he, h2⟩ => ⟨Or.inr he, h2⟩)⟩
        rw [heq_set] at hreach
        exact hbr_c a b hab'
          (virtReach_introE_move (u := uB) (v := vB) hsub.1
            (fun _ hw => by subst hw; exact houtQ_eq) hreach)

/-- Transport a `Realizes` witness of subtree `b` along `h : b.bag = B` onto `s_b.cast h`. -/
private lemma realizes_cast_bag {G : SimpleGraph V} {w : Sym2 V → ℕ} {b : NiceTD V}
    {B : Finset V} (h : b.bag = B) {s_b : BagState b.bag} {k : ℕ}
    (hb : Realizes G w b s_b k) :
    ∃ (M : Finset (Sym2 V)) (S : Finset V) (r : V → ℚ) (φ : Fin (s_b.cast h).numLevels → ℚ),
      IsMatching G M ∧
      M ⊆ b.introEdges ∧
      matchWeight w M = k ∧
      S ⊆ b.allVerts ∧
      satVerts M ⊆ S ∧
      StrictMono φ ∧
      (∀ u ∈ b.allVerts \ B, u ∈ S ↔ u ∈ satVerts M) ∧
      (∀ u : B,
        (u.1 ∈ S ↔ (s_b.cast h).sat u = true) ∧
        (u.1 ∈ satVerts M ↔ (s_b.cast h).matchedIn u = true) ∧
        (if (s_b.cast h).sat u = true then (r u.1 : WithBot ℚ) else ⊥) =
          WithBot.map φ ((s_b.cast h).rank u)) ∧
      (∀ u v, s(u, v) ∈ M → r u = r v) ∧
      (∀ u v : B,
        bottleneckVal G (↑b.introEdges) S r u.1 v.1 = WithBot.map φ ((s_b.cast h).inTab u v)) ∧
      (∀ u v, s(u, v) ∈ M →
        ¬ VirtReach G ((↑b.introEdges : Set (Sym2 V)) \ {s(u, v)}) S B r
          (fun x y => WithBot.map φ ((s_b.cast h).outTab x y)) (r u) u v) := by
  subst h
  exact hb.exists_witness

theorem realizes_join {G : SimpleGraph V} {t : ℕ} {w : Sym2 V → ℕ}
    {a b : NiceTD V} (hsub : NiceTD.SubtreeValid G t (NiceTD.join a b))
    {s_p s_a : BagState a.bag} {s_b : BagState b.bag}
    {jo : JointOrder3 s_p.numLevels s_a.numLevels (s_b.cast hsub.1.symm).numLevels}
    (hstep : JoinStep s_p s_a (s_b.cast hsub.1.symm) jo) {k_a k_b : ℕ}
    (ha : Realizes G w a s_a k_a) (hb : Realizes G w b s_b k_b) :
    Realizes G w (NiceTD.join a b) s_p (k_a + k_b) := by
  obtain ⟨hbag_eq, hinter, hdisj, hsub_a, hsub_b⟩ := hsub
  let s_b' : BagState a.bag := s_b.cast hbag_eq.symm
  obtain ⟨hvert, hin_eq, hout_a_eq, hout_b_eq⟩ := hstep
  rcases ha.exists_witness with
    ⟨M_a, S_a, r_a0, φ_a0, hMa, hMa_sub, hMa_w, hSa_sub, hMa_sat, hφ_a0,
      hforg_a, hbag_a, hpair_a, hin_a0, hbr_a0⟩
  rcases realizes_cast_bag hbag_eq.symm hb with
    ⟨M_b, S_b, r_b0, φ_b0, hMb, hMb_sub, hMb_w, hSb_sub, hMb_sat, hφ_b0,
      hforg_b, hbag_b, hpair_b, hin_b0, hbr_b0⟩
  obtain ⟨H_a, hHa_mono, hHa_phi⟩ := rescale_fin_strictMono (S_a.image r_a0) hφ_a0 jo.mono₂
  obtain ⟨H_b, hHb_mono, hHb_phi⟩ := rescale_fin_strictMono (S_b.image r_b0) hφ_b0 jo.mono₃
  have hres_a := realizes_rescale hMa_sat hφ_a0 (fun u => (hbag_a u).2.2)
    hpair_a hin_a0 hbr_a0 hHa_mono
  have hres_b := realizes_rescale hMb_sat hφ_b0 (fun u => (hbag_b u).2.2)
    hpair_b hin_b0 hbr_b0 hHb_mono
  let φ_J : Fin jo.L.val → ℚ := fun j => (j.val : ℚ)
  have hφ_J : StrictMono φ_J := fun i j hij => by dsimp [φ_J]; exact_mod_cast hij
  let φ_p : Fin s_p.numLevels → ℚ := φ_J ∘ jo.ι₁
  have hφ_p : StrictMono φ_p := hφ_J.comp jo.mono₁
  have hφa_eq : H_a ∘ φ_a0 = φ_J ∘ jo.ι₂ := funext hHa_phi
  have hφb_eq : H_b ∘ φ_b0 = φ_J ∘ jo.ι₃ := funext hHb_phi
  let r_a := H_a ∘ r_a0
  let r_b := H_b ∘ r_b0
  let r : V → ℚ := fun x => if x ∈ a.allVerts then r_a x else r_b x
  let S := S_a ∪ S_b
  let M := M_a ∪ M_b
  have hmap_comp : ∀ {L : ℕ} (f : Fin L → Fin jo.L.val) (x : WithBot (Fin L)),
      WithBot.map φ_J (WithBot.map f x) = WithBot.map (φ_J ∘ f) x := fun _ x => by cases x <;> rfl
  have hS_agree_a : ∀ w ∈ a.allVerts, w ∈ S ↔ w ∈ S_a := by
    intro w hw
    simp only [S, mem_union]
    refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
    have hwB : w ∈ a.bag := hinter (mem_inter.2 ⟨hw, hSb_sub h'⟩)
    have hsb_t : s_b'.sat ⟨w, hwB⟩ = true := (hbag_b ⟨w, hwB⟩).1.1 h'
    have hsa_t : s_a.sat ⟨w, hwB⟩ = true := by
      have := hvert ⟨w, hwB⟩; rw [← this.1, this.2.1, hsb_t]
    exact (hbag_a ⟨w, hwB⟩).1.2 hsa_t
  have hS_agree_b : ∀ w ∈ b.allVerts, w ∈ S ↔ w ∈ S_b := by
    intro w hw
    simp only [S, mem_union]
    refine ⟨fun h => h.elim (fun h' => ?_) id, Or.inr⟩
    have hwB : w ∈ a.bag := hinter (mem_inter.2 ⟨hSa_sub h', hw⟩)
    have hsa_t : s_a.sat ⟨w, hwB⟩ = true := (hbag_a ⟨w, hwB⟩).1.1 h'
    have hsb_t : s_b'.sat ⟨w, hwB⟩ = true := by
      have := hvert ⟨w, hwB⟩; rw [← this.2.1, this.1, hsa_t]
    exact (hbag_b ⟨w, hwB⟩).1.2 hsb_t
  have hr_eq_a : ∀ w ∈ a.allVerts, r w = r_a w := fun w hw => by simp [r, hw]
  have hr_eq_b : ∀ w ∈ S_b, r w = r_b w := by
    intro w hw
    by_cases hwa : w ∈ a.allVerts
    · simp only [r, hwa, ↓reduceIte]
      have hwB : w ∈ a.bag := hinter (mem_inter.2 ⟨hwa, hSb_sub hw⟩)
      have hsb_t : s_b'.sat ⟨w, hwB⟩ = true := (hbag_b ⟨w, hwB⟩).1.1 hw
      have hsa_t : s_a.sat ⟨w, hwB⟩ = true := by
        have := hvert ⟨w, hwB⟩; rw [← this.1, this.2.1, hsb_t]
      have h1 : (r_a w : WithBot ℚ) = WithBot.map (φ_J ∘ jo.ι₂) (s_a.rank ⟨w, hwB⟩) := by
        have h' := hres_a.2.1 ⟨w, hwB⟩
        simp only [hsa_t, ↓reduceIte, hφa_eq] at h'
        exact h'
      have h2 : (r_b w : WithBot ℚ) = WithBot.map (φ_J ∘ jo.ι₃) (s_b'.rank ⟨w, hwB⟩) := by
        have h' := hres_b.2.1 ⟨w, hwB⟩
        change (if s_b'.sat ⟨w, hwB⟩ = true then (r_b w : WithBot ℚ) else ⊥) =
          WithBot.map (H_b ∘ φ_b0) (s_b'.rank ⟨w, hwB⟩) at h'
        simp only [hsb_t, ↓reduceIte, hφb_eq] at h'
        exact h'
      rw [← hmap_comp, ← (hvert ⟨w, hwB⟩).2.2.2.2.1] at h1
      rw [← hmap_comp, ← (hvert ⟨w, hwB⟩).2.2.2.2.2] at h2
      exact WithBot.coe_injective (h1.trans h2.symm)
    · simp [r, hwa]
  have hdisj_sat : Disjoint (satVerts M_a) (satVerts M_b) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    have hxB : x ∈ a.bag := hinter (mem_inter.2 ⟨hSa_sub (hMa_sat hxa), hSb_sub (hMb_sat hxb)⟩)
    exact (hvert ⟨x, hxB⟩).2.2.1
      ⟨(hbag_a ⟨x, hxB⟩).2.1.1 hxa, (hbag_b ⟨x, hxB⟩).2.1.1 hxb⟩
  have hM : IsMatching G M := by
    refine ⟨fun e he => (mem_union.1 he).elim (hMa.1 e) (hMb.1 e), ?_⟩
    intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
    rcases mem_union.1 he₁ with h1 | h1 <;> rcases mem_union.1 he₂ with h2 | h2
    · exact hMa.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
    · exact Finset.disjoint_left.1 hdisj_sat
        (mem_satVerts.2 ⟨e₁, h1, hx₁⟩) (mem_satVerts.2 ⟨e₂, h2, hx₂⟩)
    · exact Finset.disjoint_left.1 hdisj_sat
        (mem_satVerts.2 ⟨e₂, h2, hx₂⟩) (mem_satVerts.2 ⟨e₁, h1, hx₁⟩)
    · exact hMb.2 e₁ h1 e₂ h2 hne x hx₁ hx₂
  have hdisj_M : Disjoint M_a M_b := hdisj.mono hMa_sub hMb_sub
  have hMw : matchWeight w M = k_a + k_b := by
    rw [← hMa_w, ← hMb_w]; simp only [M, matchWeight, sum_union hdisj_M]
  have hsatM : satVerts M = satVerts M_a ∪ satVerts M_b := by
    ext x
    simp only [M, mem_satVerts, mem_union]
    constructor
    · rintro ⟨e, hea | heb, hx⟩
      · exact Or.inl ⟨e, hea, hx⟩
      · exact Or.inr ⟨e, heb, hx⟩
    · rintro (⟨e, hea, hx⟩ | ⟨e, heb, hx⟩)
      · exact ⟨e, Or.inl hea, hx⟩
      · exact ⟨e, Or.inr heb, hx⟩
  have hbv_a : ∀ x y : a.bag,
      bottleneckVal G (↑a.introEdges) S r x.1 y.1 =
        WithBot.map (φ_J ∘ jo.ι₂) (s_a.inTab x y) := by
    intro x y
    rw [← hφa_eq, ← hres_a.2.2.2.1 x y]
    refine bottleneckVal_congr_reachStep (fun τ p q => ?_) x.1 y.1
    constructor
    · intro hs
      have ⟨hp, hq⟩ := NiceTD.endpoints_mem_allVerts hsub_a hs.2.2.1
      exact ⟨(hS_agree_a p hp).1 hs.1, (hS_agree_a q hq).1 hs.2.1, hs.2.2.1, hs.2.2.2.1,
        show τ ≤ r_a p by rw [← hr_eq_a p hp]; exact hs.2.2.2.2.1,
        show τ ≤ r_a q by rw [← hr_eq_a q hq]; exact hs.2.2.2.2.2⟩
    · intro hs
      have ⟨hp, hq⟩ := NiceTD.endpoints_mem_allVerts hsub_a hs.2.2.1
      exact ⟨(hS_agree_a p hp).2 hs.1, (hS_agree_a q hq).2 hs.2.1, hs.2.2.1, hs.2.2.2.1,
        by rw [hr_eq_a p hp]; exact hs.2.2.2.2.1,
        by rw [hr_eq_a q hq]; exact hs.2.2.2.2.2⟩
  have hbv_b : ∀ x y : a.bag,
      bottleneckVal G (↑b.introEdges) S r x.1 y.1 =
        WithBot.map (φ_J ∘ jo.ι₃) (s_b'.inTab x y) := by
    intro x y
    rw [← hφb_eq, ← hres_b.2.2.2.1 x y]
    refine bottleneckVal_congr_reachStep (fun τ p q => ?_) x.1 y.1
    constructor
    · intro hs
      have ⟨hp, hq⟩ := NiceTD.endpoints_mem_allVerts hsub_b hs.2.2.1
      have hpS := (hS_agree_b p hp).1 hs.1
      have hqS := (hS_agree_b q hq).1 hs.2.1
      exact ⟨hpS, hqS, hs.2.2.1, hs.2.2.2.1,
        show τ ≤ r_b p by rw [← hr_eq_b p hpS]; exact hs.2.2.2.2.1,
        show τ ≤ r_b q by rw [← hr_eq_b q hqS]; exact hs.2.2.2.2.2⟩
    · intro hs
      have ⟨hp, hq⟩ := NiceTD.endpoints_mem_allVerts hsub_b hs.2.2.1
      exact ⟨(hS_agree_b p hp).2 hs.1, (hS_agree_b q hq).2 hs.2.1, hs.2.2.1, hs.2.2.2.1,
        by rw [hr_eq_b p hs.1]; exact hs.2.2.2.2.1,
        by rw [hr_eq_b q hs.2.1]; exact hs.2.2.2.2.2⟩
  have hin_p : ∀ x y : a.bag,
      bottleneckVal G (↑(a.introEdges ∪ b.introEdges)) S r x.1 y.1 =
        WithBot.map φ_p (s_p.inTab x y) := by
    intro x y
    rw [coe_union]
    have hsep : ∀ {p q z : V}, s(p, q) ∈ (↑a.introEdges : Set (Sym2 V)) →
        s(q, z) ∈ (↑b.introEdges : Set (Sym2 V)) → q ∈ a.bag :=
      NiceTD.join_sep ⟨hbag_eq, hinter, hdisj, hsub_a, hsub_b⟩
    rw [bottleneckVal_union_eq_mmJoinList hsep x.2 y.2]
    have hRHS : WithBot.map φ_p (s_p.inTab x y) =
        mmJoinBag a.bag
          (fun p q => WithBot.map (φ_J ∘ jo.ι₂) (s_a.inTab p q))
          (fun p q => WithBot.map (φ_J ∘ jo.ι₃) (s_b'.inTab p q)) x y := by
      have hxy := congrFun (congrFun hin_eq x) y
      rw [← hmap_comp jo.ι₁ (s_p.inTab x y), hxy, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
      congr 1 <;> funext p q <;> exact hmap_comp _ _
    rw [hRHS]
    exact mmJoinList_bag_eq_mmJoinBag a.bag _ _ _ _ hbv_a hbv_b x y
  refine ⟨M, S, r, φ_p, hM, union_subset_union hMa_sub hMb_sub, hMw,
    union_subset_union hSa_sub hSb_sub, by rw [hsatM]; exact union_subset_union hMa_sat hMb_sat,
    hφ_p, ?_, ?_, ?_, hin_p, ?_⟩
  · intro u hu
    rw [mem_sdiff] at hu
    rcases mem_union.1 hu.1 with hua | hub
    · rw [hS_agree_a u hua, hsatM, mem_union]
      have hub' : u ∉ satVerts M_b := fun h =>
        hu.2 (hinter (mem_inter.2 ⟨hua, hSb_sub (hMb_sat h)⟩))
      simp only [hub', or_false]
      exact hforg_a u (mem_sdiff.2 ⟨hua, hu.2⟩)
    · rw [hS_agree_b u hub, hsatM, mem_union]
      have hua' : u ∉ satVerts M_a := fun h =>
        hu.2 (hinter (mem_inter.2 ⟨hSa_sub (hMa_sat h), hub⟩))
      simp only [hua', false_or]
      exact hforg_b u (mem_sdiff.2 ⟨hub, hu.2⟩)
  · intro u
    change (u.1 ∈ S ↔ s_p.sat u = true) ∧
      (u.1 ∈ satVerts M ↔ s_p.matchedIn u = true) ∧
      (if s_p.sat u = true then (r u.1 : WithBot ℚ) else ⊥) = WithBot.map φ_p (s_p.rank u)
    have hv := hvert u
    have hba := hbag_a u
    have hbb := hbag_b u
    refine ⟨?_, ?_, ?_⟩
    · rw [hS_agree_a u.1 (NiceTD.bag_subset_allVerts a u.2), hba.1, hv.1]
    · rw [hsatM, mem_union, hba.2.1, hbb.2.1, hv.2.2.2.1, Bool.or_eq_true]
    · rw [hr_eq_a u.1 (NiceTD.bag_subset_allVerts a u.2), hv.1, ← hmap_comp jo.ι₁,
        hv.2.2.2.2.1, hmap_comp jo.ι₂, ← hφa_eq]
      exact hres_a.2.1 u
  · intro x y hxy
    rcases mem_union.1 hxy with hxa | hxb
    · have ⟨hx, hy⟩ := NiceTD.endpoints_mem_allVerts hsub_a (hMa_sub hxa)
      rw [hr_eq_a x hx, hr_eq_a y hy]
      exact hres_a.2.2.1 x y hxa
    · have hxS : x ∈ S_b := hMb_sat (mem_satVerts.2 ⟨s(x, y), hxb, by simp⟩)
      have hyS : y ∈ S_b := hMb_sat (mem_satVerts.2 ⟨s(x, y), hxb, by simp⟩)
      rw [hr_eq_b x hxS, hr_eq_b y hyS]
      exact hres_b.2.2.1 x y hxb
  · intro x y hxy hreach
    change VirtReach G ((↑(a.introEdges ∪ b.introEdges) : Set (Sym2 V)) \ {s(x, y)}) S a.bag r
      (fun p q => WithBot.map φ_p (s_p.outTab p q)) (r x) x y at hreach
    rcases mem_union.1 hxy with hxa | hxb
    · have hnot_b : s(x, y) ∉ b.introEdges := Finset.disjoint_left.1 hdisj (hMa_sub hxa)
      have heq_set : (↑(a.introEdges ∪ b.introEdges) : Set (Sym2 V)) \ {s(x, y)} =
          ((↑a.introEdges : Set (Sym2 V)) \ {s(x, y)}) ∪ (↑b.introEdges : Set (Sym2 V)) := by
        ext e; simp only [coe_union, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun ha => Or.inl ⟨ha, h2⟩) Or.inr,
          fun h => h.elim (fun ⟨ha, h2⟩ => ⟨Or.inl ha, h2⟩)
            (fun hb => ⟨Or.inr hb, fun eq => hnot_b (eq ▸ hb)⟩)⟩
      rw [heq_set] at hreach
      have ⟨hxA, hyA⟩ := NiceTD.endpoints_mem_allVerts hsub_a (hMa_sub hxa)
      have houtQ_a : (fun p q : a.bag => WithBot.map (φ_J ∘ jo.ι₂) (s_a.outTab p q)) =
          mmJoinBag a.bag
            (fun p q => WithBot.map φ_p (s_p.outTab p q))
            (fun p q => WithBot.map (φ_J ∘ jo.ι₃) (s_b'.inTab p q)) := by
        funext p q
        have hpq := congrFun (congrFun hout_a_eq p) q
        rw [← hmap_comp jo.ι₂, hpq, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
        congr 1 <;> funext s t <;> exact hmap_comp _ _
      have hinQ_b_r : ∀ p q : a.bag,
          WithBot.map (φ_J ∘ jo.ι₃) (s_b'.inTab p q) =
            bottleneckVal G (↑b.introEdges) S_b r p.1 q.1 := by
        intro p q
        rw [← hbv_b p q]
        refine bottleneckVal_congr_reachStep (fun τ u v => ?_) p.1 q.1
        constructor
        · intro hs
          have ⟨hu, hv⟩ := NiceTD.endpoints_mem_allVerts hsub_b hs.2.2.1
          exact ⟨(hS_agree_b u hu).1 hs.1, (hS_agree_b v hv).1 hs.2.1, hs.2.2.1,
            hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
        · intro hs
          have ⟨hu, hv⟩ := NiceTD.endpoints_mem_allVerts hsub_b hs.2.2.1
          exact ⟨(hS_agree_b u hu).2 hs.1, (hS_agree_b v hv).2 hs.2.1, hs.2.2.1,
            hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      have hreach_ra := virtReach_join_left (NiceTD.bag_subset_allVerts a)
        (hbag_eq ▸ NiceTD.bag_subset_allVerts b) hinter
        (fun p q hpq => NiceTD.endpoints_mem_allVerts hsub_a hpq.1)
        (fun p q hpq => NiceTD.endpoints_mem_allVerts hsub_b hpq)
        hS_agree_a hS_agree_b hinQ_b_r houtQ_a hxA hyA hreach
      have hreach_ra' : VirtReach G ((↑a.introEdges : Set (Sym2 V)) \ {s(x, y)}) S_a a.bag r_a
          (fun p q => WithBot.map (H_a ∘ φ_a0) (s_a.outTab p q)) (r_a x) x y := by
        rw [hφa_eq, ← hr_eq_a x hxA]
        refine ReflTransGen.mono (fun p q hs => ?_) _ _ hreach_ra
        rcases hs with hs | hv
        · exact Or.inl ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
            hr_eq_a p (hSa_sub hs.1) ▸ hs.2.2.2.2.1,
            hr_eq_a q (hSa_sub hs.2.1) ▸ hs.2.2.2.2.2⟩
        · exact Or.inr hv
      exact hres_a.2.2.2.2 x y hxa hreach_ra'
    · have hnot_a : s(x, y) ∉ a.introEdges := Finset.disjoint_right.1 hdisj (hMb_sub hxb)
      have heq_set : (↑(a.introEdges ∪ b.introEdges) : Set (Sym2 V)) \ {s(x, y)} =
          ((↑b.introEdges : Set (Sym2 V)) \ {s(x, y)}) ∪ (↑a.introEdges : Set (Sym2 V)) := by
        ext e; simp only [coe_union, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inr (fun hb => Or.inl ⟨hb, h2⟩),
          fun h => h.elim (fun ⟨hb, h2⟩ => ⟨Or.inr hb, h2⟩)
            (fun ha => ⟨Or.inl ha, fun eq => hnot_a (eq ▸ ha)⟩)⟩
      rw [heq_set] at hreach
      have ⟨hxB, hyB⟩ := NiceTD.endpoints_mem_allVerts hsub_b (hMb_sub hxb)
      have houtQ_b : (fun p q : a.bag => WithBot.map (φ_J ∘ jo.ι₃) (s_b'.outTab p q)) =
          mmJoinBag a.bag
            (fun p q => WithBot.map φ_p (s_p.outTab p q))
            (fun p q => WithBot.map (φ_J ∘ jo.ι₂) (s_a.inTab p q)) := by
        funext p q
        have hpq := congrFun (congrFun hout_b_eq p) q
        rw [← hmap_comp jo.ι₃, hpq, ← mmJoinBag_map_mono a.bag φ_J hφ_J.monotone]
        congr 1 <;> funext s t <;> exact hmap_comp _ _
      have hinQ_a_r : ∀ p q : a.bag,
          WithBot.map (φ_J ∘ jo.ι₂) (s_a.inTab p q) =
            bottleneckVal G (↑a.introEdges) S_a r p.1 q.1 := by
        intro p q
        rw [← hbv_a p q]
        refine bottleneckVal_congr_reachStep (fun τ u v => ?_) p.1 q.1
        constructor
        · intro hs
          have ⟨hu, hv⟩ := NiceTD.endpoints_mem_allVerts hsub_a hs.2.2.1
          exact ⟨(hS_agree_a u hu).1 hs.1, (hS_agree_a v hv).1 hs.2.1, hs.2.2.1,
            hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
        · intro hs
          have ⟨hu, hv⟩ := NiceTD.endpoints_mem_allVerts hsub_a hs.2.2.1
          exact ⟨(hS_agree_a u hu).2 hs.1, (hS_agree_a v hv).2 hs.2.1, hs.2.2.1,
            hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
      have hinter' : b.allVerts ∩ a.allVerts ⊆ a.bag := by rw [inter_comm]; exact hinter
      have hreach_rb := virtReach_join_left (hbag_eq ▸ NiceTD.bag_subset_allVerts b)
        (NiceTD.bag_subset_allVerts a) hinter'
        (fun p q hpq => NiceTD.endpoints_mem_allVerts hsub_b hpq.1)
        (fun p q hpq => NiceTD.endpoints_mem_allVerts hsub_a hpq)
        hS_agree_b hS_agree_a hinQ_a_r houtQ_b hxB hyB hreach
      have hxS : x ∈ S_b := hMb_sat (mem_satVerts.2 ⟨s(x, y), hxb, by simp⟩)
      have hreach_rb' : VirtReach G ((↑b.introEdges : Set (Sym2 V)) \ {s(x, y)}) S_b a.bag r_b
          (fun p q => WithBot.map (H_b ∘ φ_b0) (s_b'.outTab p q)) (r_b x) x y := by
        rw [hφb_eq, ← hr_eq_b x hxS]
        refine ReflTransGen.mono (fun p q hs => ?_) _ _ hreach_rb
        rcases hs with hs | hv
        · exact Or.inl ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
            hr_eq_b p hs.1 ▸ hs.2.2.2.2.1,
            hr_eq_b q hs.2.1 ▸ hs.2.2.2.2.2⟩
        · exact Or.inr hv
      exact hres_b.2.2.2.2 x y hxb hreach_rb'

/-- At the empty root of a valid nice tree decomposition, any realized weight `k` is achieved
by a genuine uniquely restricted matching of `G`. -/
theorem realizes_root_isUniquelyRestricted {G : SimpleGraph V} {t : ℕ}
    {w : Sym2 V → ℕ} {td : NiceTD V} (hroot : NiceTD.RootValid G t td)
    {s : BagState td.bag} {k : ℕ} (hr : Realizes G w td s k) :
    ∃ M : Finset (Sym2 V), IsUniquelyRestricted G M ∧ matchWeight w M = k := by
  rcases hr.exists_witness with
    ⟨M, S, r, φ, hM, _, hMw, hSsub, hMsat, _, hforg, _, hpair, _, hbr⟩
  have hS_eq : S = satVerts M := by
    ext u
    constructor
    · intro huS
      have huA : u ∈ td.allVerts := hSsub huS
      have huB : u ∉ td.bag := by rw [hroot.2.1]; simp
      exact (hforg u (mem_sdiff.2 ⟨huA, huB⟩)).1 huS
    · exact fun hu => hMsat hu
  have hcert : IsRankCert G M r := by
    refine ⟨hM, hpair, fun u v huv hreach => ?_⟩
    apply hbr u v huv
    rw [hroot.2.2, hS_eq]
    have hstep : ∀ a b, ReachStep G (G.edgeSet \ {s(u, v)}) (satVerts M) r (r u) a b →
        VirtStep G (G.edgeSet \ {s(u, v)}) (satVerts M) td.bag r
          (fun x y => WithBot.map φ (s.outTab x y)) (r u) a b :=
      fun _ _ hs => Or.inl hs
    exact ReflTransGen.mono (fun a b hs => hstep a b hs) _ _ hreach
  exact ⟨M, isUniquelyRestricted_of_rankCert hcert, hMw⟩

end SubtreeRealization

section CanonicalProjection

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Active rational values of a bag `B` induced by a global matching `M`, rank assignment `r`,
and inside/outside edge sets `E_in`, `E_out`. -/
noncomputable def activeRats (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (B : Finset V) (E_in E_out : Set (Sym2 V)) : Finset ℚ := by
  classical
  let rVals : Finset ℚ := Finset.univ.biUnion fun u : B =>
    if u.1 ∈ satVerts M then {r u.1} else ∅
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let inVals := tableFinVals fun i j =>
    bottleneckVal G E_in (satVerts M) r (e.symm i).1 (e.symm j).1
  let outVals := tableFinVals fun i j =>
    bottleneckVal G E_out (satVerts M) r (e.symm i).1 (e.symm j).1
  exact rVals ∪ inVals ∪ outVals

theorem card_activeRats_le (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (B : Finset V) (E_in E_out : Set (Sym2 V)) :
    (activeRats G M r B E_in E_out).card ≤ 3 * B.card := by
  classical
  let rQ : B → WithBot ℚ := fun u => if u.1 ∈ satVerts M then ↑(r u.1) else ⊥
  let inQ : B → B → WithBot ℚ := fun u v => bottleneckVal G E_in (satVerts M) r u.1 v.1
  let outQ : B → B → WithBot ℚ := fun u v => bottleneckVal G E_out (satVerts M) r u.1 v.1
  have hin : IsBagMMTable B inQ :=
    ⟨fun u => bottleneckVal_diag _ _ _ _ u.1,
     fun u v => bottleneckVal_symm _ _ _ _ u.1 v.1,
     fun u v w huw => bottleneckVal_trans _ _ _ _ (fun eq => huw (Subtype.ext eq))⟩
  have hout : IsBagMMTable B outQ :=
    ⟨fun u => bottleneckVal_diag _ _ _ _ u.1,
     fun u v => bottleneckVal_symm _ _ _ _ u.1 v.1,
     fun u v w huw => bottleneckVal_trans _ _ _ _ (fun eq => huw (Subtype.ext eq))⟩
  have h := card_activeLevels_le B rQ inQ outQ hin hout
  unfold activeRats
  convert h using 4
  ext q
  simp only [rQ, mem_biUnion, mem_univ, true_and]
  constructor <;> rintro ⟨u, hu⟩ <;> refine ⟨u, ?_⟩
  · by_cases hsat : u.1 ∈ satVerts M
    · simpa [hsat] using hu
    · simp [hsat] at hu
  · by_cases hsat : u.1 ∈ satVerts M
    · simpa [hsat] using hu
    · simp [hsat] at hu

/-- Helper compressing a `WithBot ℚ` value whose finite case lies in `A : Finset ℚ` to
`WithBot (Fin A.card)` via `A.orderIsoOfFin rfl`. -/
noncomputable def compressWB (A : Finset ℚ) (x : WithBot ℚ) : WithBot (Fin A.card) := by
  classical
  exact match x with
  | ⊥ => ⊥
  | (q : ℚ) => if h : q ∈ A then ↑((A.orderIsoOfFin rfl).symm ⟨q, h⟩) else ⊥

theorem map_orderIso_compressWB {A : Finset ℚ} {x : WithBot ℚ}
    (hx : ∀ q : ℚ, x = ↑q → q ∈ A) :
    WithBot.map (fun i : Fin A.card => (A.orderIsoOfFin rfl i).1) (compressWB A x) = x := by
  classical
  cases x with
  | bot => rfl
  | coe q =>
    have hq : q ∈ A := hx q rfl
    simp only [compressWB, hq, ↓reduceDIte, WithBot.map_coe, OrderIso.apply_symm_apply]

/-- Canonical bag state induced at subtree `td` with outside edges `E_out` by a global
matching `M` and rank assignment `r`. -/
noncomputable def projState (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) : BagState td.bag := by
  classical
  let A := activeRats G M r td.bag (↑td.introEdges) E_out
  let hA : A.card < 3 * td.bag.card + 1 :=
    Nat.lt_succ_of_le (card_activeRats_le G M r td.bag (↑td.introEdges) E_out)
  let rQ : td.bag → WithBot ℚ := fun u => if u.1 ∈ satVerts M then ↑(r u.1) else ⊥
  let inQ : td.bag → td.bag → WithBot ℚ := fun u v =>
    bottleneckVal G (↑td.introEdges) (satVerts M) r u.1 v.1
  let outQ : td.bag → td.bag → WithBot ℚ := fun u v =>
    bottleneckVal G E_out (satVerts M) r u.1 v.1
  let ord := A.orderIsoOfFin rfl
  let φ : Fin A.card → ℚ := fun i => (ord i).1
  have hφ : StrictMono φ := fun _ _ h => ord.strictMono h
  have hr_mem : ∀ (u : td.bag) (q : ℚ), rQ u = ↑q → q ∈ A := by
    intro u q hq
    by_cases hu : u.1 ∈ satVerts M
    · simp only [rQ, hu, ↓reduceIte] at hq
      rw [← WithBot.coe_injective hq]
      exact mem_union_left _ (mem_union_left _
        (mem_biUnion.2 ⟨u, mem_univ u, by simp [hu]⟩))
    · simp only [rQ, hu, ↓reduceIte] at hq; cases hq
  have hin_mem : ∀ (u v : td.bag) (q : ℚ), inQ u v = ↑q → q ∈ A := by
    intro u v q hq
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe td.bag)
    exact mem_union_left _ (mem_union_right _
      (mem_tableFinVals.2 ⟨e u, e v, by simpa only [e, Equiv.symm_apply_apply] using hq⟩))
  have hout_mem : ∀ (u v : td.bag) (q : ℚ), outQ u v = ↑q → q ∈ A := by
    intro u v q hq
    let e := Fintype.equivFinOfCardEq (Fintype.card_coe td.bag)
    exact mem_union_right _
      (mem_tableFinVals.2 ⟨e u, e v, by simpa only [e, Equiv.symm_apply_apply] using hq⟩)
  let raw : RawBagState td.bag A.card :=
    { sat := fun u => decide (u.1 ∈ satVerts M)
      matchedIn := fun u => decide (u.1 ∈ satVerts (M ∩ td.introEdges))
      rank := fun u => compressWB A (rQ u)
      inTab := fun u v => compressWB A (inQ u v)
      outTab := fun u v => compressWB A (outQ u v) }
  have hmap_r : ∀ u, WithBot.map φ (raw.rank u) = rQ u :=
    fun u => map_orderIso_compressWB (hr_mem u)
  have hmap_in : ∀ u v, WithBot.map φ (raw.inTab u v) = inQ u v :=
    fun u v => map_orderIso_compressWB (hin_mem u v)
  have hmap_out : ∀ u v, WithBot.map φ (raw.outTab u v) = outQ u v :=
    fun u v => map_orderIso_compressWB (hout_mem u v)
  have hmap_le : ∀ {x y : WithBot (Fin A.card)},
      WithBot.map φ x ≤ WithBot.map φ y → x ≤ y := by
    intro x y hle
    cases x with
    | bot => exact bot_le
    | coe i =>
      cases y with
      | bot => exact False.elim (not_le_of_gt (WithBot.bot_lt_coe (φ i)) hle)
      | coe j => exact WithBot.coe_le_coe.2 (hφ.le_iff_le.1 (WithBot.coe_le_coe.1 hle))
  have hmap_inj : Function.Injective (WithBot.map φ) := fun _ _ hxy =>
    le_antisymm (hmap_le (le_of_eq hxy)) (hmap_le (le_of_eq hxy.symm))
  have hvalid : raw.Valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact decide_eq_true (satVerts_mono inter_subset_left (of_decide_eq_true hu))
    · intro u
      by_cases hu : u.1 ∈ satVerts M
      · simp only [raw, hu, decide_true, iff_true]
        intro hbot
        have h := hmap_r u
        dsimp only [raw] at h
        rw [hbot] at h
        simp only [WithBot.map_bot, rQ, hu, ↓reduceIte] at h
        cases h
      · simp only [raw, hu, decide_false, Bool.false_eq_true, iff_false, not_not,
          rQ, ↓reduceIte, compressWB]
    · refine ⟨fun u => hmap_inj (by rw [hmap_in]; exact bottleneckVal_diag _ _ _ _ u.1),
        fun u v => hmap_inj (by rw [hmap_in, hmap_in]; exact bottleneckVal_symm _ _ _ _ u.1 v.1),
        fun u v w huw => hmap_le ?_⟩
      rw [(withBot_map_mono hφ.monotone).map_min, hmap_in, hmap_in, hmap_in]
      exact bottleneckVal_trans _ _ _ _ (fun eq => huw (Subtype.ext eq))
    · intro u v
      apply hmap_le
      rw [(withBot_map_mono hφ.monotone).map_min, hmap_in, hmap_r, hmap_r]
      cases hq : inQ u v with
      | bot => exact bot_le
      | coe q =>
        have ⟨huS, hvS, hqu, hqv⟩ := bottleneckVal_le_endpoints hq
        simp only [rQ, huS, hvS, ↓reduceIte]
        exact le_min (WithBot.coe_le_coe.2 hqu) (WithBot.coe_le_coe.2 hqv)
    · refine ⟨fun u => hmap_inj (by rw [hmap_out]; exact bottleneckVal_diag _ _ _ _ u.1),
        fun u v => hmap_inj (by rw [hmap_out, hmap_out]; exact bottleneckVal_symm _ _ _ _ u.1 v.1),
        fun u v w huw => hmap_le ?_⟩
      rw [(withBot_map_mono hφ.monotone).map_min, hmap_out, hmap_out, hmap_out]
      exact bottleneckVal_trans _ _ _ _ (fun eq => huw (Subtype.ext eq))
    · intro u v
      apply hmap_le
      rw [(withBot_map_mono hφ.monotone).map_min, hmap_out, hmap_r, hmap_r]
      cases hq : outQ u v with
      | bot => exact bot_le
      | coe q =>
        have ⟨huS, hvS, hqu, hqv⟩ := bottleneckVal_le_endpoints hq
        simp only [rQ, huS, hvS, ↓reduceIte]
        exact le_min (WithBot.coe_le_coe.2 hqu) (WithBot.coe_le_coe.2 hqv)
    · intro ℓ
      have hmem : (ord ℓ).1 ∈ A := (ord ℓ).2
      rcases mem_union.1 hmem with h1 | hout_m
      · rcases mem_union.1 h1 with hr_m | hin_m
        · obtain ⟨u, _, hu⟩ := mem_biUnion.1 hr_m
          split_ifs at hu with hsat
          · have hru : r u.1 = (ord ℓ).1 := (mem_singleton.1 hu).symm
            refine Or.inl ⟨u, hmap_inj ?_⟩
            rw [hmap_r, WithBot.map_coe]
            simp only [rQ, hsat, ↓reduceIte, φ, hru]
          · simp at hu
        · obtain ⟨i, j, hij⟩ := mem_tableFinVals.1 hin_m
          let e := Fintype.equivFinOfCardEq (Fintype.card_coe td.bag)
          refine Or.inr (Or.inl ⟨e.symm i, e.symm j, hmap_inj ?_⟩)
          rw [hmap_in, WithBot.map_coe]
          exact hij
      · obtain ⟨i, j, hij⟩ := mem_tableFinVals.1 hout_m
        let e := Fintype.equivFinOfCardEq (Fintype.card_coe td.bag)
        refine Or.inr (Or.inr ⟨e.symm i, e.symm j, hmap_inj ?_⟩)
        rw [hmap_out, WithBot.map_coe]
        exact hij
  exact ⟨⟨⟨A.card, hA⟩, raw⟩, hvalid⟩

/-- Canonical strictly monotone rational embedding of `projState`'s levels back into `ℚ`. -/
noncomputable def projPhi (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) :
    Fin (projState G M r td E_out).numLevels → ℚ :=
  fun i => ((activeRats G M r td.bag (↑td.introEdges) E_out).orderIsoOfFin rfl i).1

theorem projPhi_strictMono (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) :
    StrictMono (projPhi G M r td E_out) :=
  fun _ _ h => (activeRats G M r td.bag (↑td.introEdges) E_out).orderIsoOfFin rfl |>.strictMono h

theorem projState_numLevels (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) :
    (projState G M r td E_out).numLevels =
      (activeRats G M r td.bag (↑td.introEdges) E_out).card := rfl

theorem projState_sat (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) (u : td.bag) :
    (projState G M r td E_out).sat u = decide (u.1 ∈ satVerts M) := rfl

theorem projState_matchedIn (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) (u : td.bag) :
    (projState G M r td E_out).matchedIn u = decide (u.1 ∈ satVerts (M ∩ td.introEdges)) := rfl

theorem projState_map_rank (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) (u : td.bag) :
    WithBot.map (projPhi G M r td E_out) ((projState G M r td E_out).rank u) =
      if u.1 ∈ satVerts M then ↑(r u.1) else ⊥ := by
  classical
  apply map_orderIso_compressWB
  intro q hq
  by_cases hu : u.1 ∈ satVerts M
  · simp only [hu, ↓reduceIte] at hq
    rw [← WithBot.coe_injective hq]
    exact mem_union_left _ (mem_union_left _
      (mem_biUnion.2 ⟨u, mem_univ u, by simp [hu]⟩))
  · simp only [hu, ↓reduceIte] at hq; cases hq

theorem projState_map_inTab (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) (u v : td.bag) :
    WithBot.map (projPhi G M r td E_out) ((projState G M r td E_out).inTab u v) =
      bottleneckVal G (↑td.introEdges) (satVerts M) r u.1 v.1 := by
  classical
  apply map_orderIso_compressWB
  intro q hq
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe td.bag)
  exact mem_union_left _ (mem_union_right _
    (mem_tableFinVals.2 ⟨e u, e v, by simpa only [e, Equiv.symm_apply_apply] using hq⟩))

theorem projState_map_outTab (G : SimpleGraph V) (M : Finset (Sym2 V)) (r : V → ℚ)
    (td : NiceTD V) (E_out : Set (Sym2 V)) (u v : td.bag) :
    WithBot.map (projPhi G M r td E_out) ((projState G M r td E_out).outTab u v) =
      bottleneckVal G E_out (satVerts M) r u.1 v.1 := by
  classical
  apply map_orderIso_compressWB
  intro q hq
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe td.bag)
  exact mem_union_right _
    (mem_tableFinVals.2 ⟨e u, e v, by simpa only [e, Equiv.symm_apply_apply] using hq⟩)

end CanonicalProjection

end URMTreewidth
