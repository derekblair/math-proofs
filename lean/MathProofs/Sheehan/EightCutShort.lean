import Mathlib.Algebra.BigOperators.Fin
import MathProofs.Sheehan.EightCutCert.ModelReduction
import Mathlib.Data.Fin.VecNotation

/-!
# Shores of order at most five in an eight-edge cut

Four red paths are paired so that each pair of paths can be joined by
a blue edge at either choice of ends. For a square, take opposite edges.
For a pentagon, pair the lone red chord with the singleton at the common
blue neighbor of its ends. This rules out four particular odd
completions of the other shore. The matching matrix forces at least one
of them to be odd if the all-eight Hamilton cycle is unique.

There is no matching-number assumption and no bound on the other shore.
-/

namespace Sheehan.EightCutShort

open Finset Multigraph EightCutParity EightCutCert FourCut
open scoped Classical

/-! ## A four-row certificate

The groups of ports are 01, 23, 45 and 67. The first index chooses
which of the last three red paths is paired with the first. The second
index independently chooses the bijection of ends in each pair of paths. -/

private def slot (j : Fin 3) (u : Fin 4) : Fin 4 → Fin 8 :=
  let b : Fin 8 := ![2,4,6] j
  let c : Fin 8 := ![4,2,2] j
  let d : Fin 8 := ![6,6,4] j
  ![0, b + if u.val % 2 = 0 then 0 else 1, c, d + if u.val < 2 then 0 else 1]

private def closureIdx (j : Fin 3) (u : Fin 4) : Fin 105 :=
  (![![16,31,17,32], ![52,67,53,68], ![88,103,89,104]] j) u

private theorem slot_distinct :
    ∀ (j : Fin 3) (u a b : Fin 4),
      (slot j u a = slot j u b ∨ slot j u a = P_canon8.mate (slot j u b)) → a = b := by
  decide

private def block (j : Fin 3) (u : Fin 4) : Fin 4 ↪ Fin 8 :=
  ⟨slot j u, fun {a b} h => slot_distinct j u a b (.inl h)⟩

private theorem same_vertex :
    ∀ (j : Fin 3) (u a : Fin 4), block j u a = block j 0 a ∨
      block j u a = P_canon8.mate (block j 0 a) := by decide

private theorem closure_on_block :
    ∀ (j : Fin 3) (u a : Fin 4),
      (match105 (closureIdx j u)).mate (block j u a) = block j u (matchI.mate a) := by
  decide

set_option maxRecDepth 4096 in
/-- All 256 profiles are tested in the very same coordinates as the graph reduction. -/
private theorem row_check :
    ∀ (j : Fin 3) (r : Fin 256), rowBit r.val 0 = true →
      ∃ u : Fin 4, rowBit r.val (closureIdx j u).val = true := by
  decide

private lemma odd_closure (m : EightCutParityData) (j : Fin 3) :
    ∃ u : Fin 4, rowBit (packCoords m.xY) (closureIdx j u).val = true := by
  have hP : match105 0 = P_canon8 := by decide
  have href : rowBit (packCoords m.xY) 0 = true := by
    have h := profile_eq_rowBit m.xY 0
    rw [hP] at h
    have hs : (univ.filter fun μ : PerfMatch 8 =>
        PerfMatch.MatchConnected μ P_canon8 ∧ m.xY μ = true) = {Q_canon8} := by
      ext μ
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hc, hy⟩
        by_contra hn
        exact Bool.noConfusion (hy.symm.trans (m.hxY_filt μ hn hc))
      · rintro rfl
        exact ⟨PerfMatch.matchConnected_symm matchConnected_canon8, m.hxY_ref⟩
    rw [hs, card_singleton] at h
    exact h.symm.trans (decide_eq_true odd_one)
  exact row_check j ⟨_, packCoords_lt m.xY⟩ href

/-- A supported pair on the left cannot contribute an odd singleton on the right.
If two such pairs also occur together as a two-cover, the split equation
rules out every odd completion containing those two pairs. -/
theorem supported_split_forbidden (m : EightCutParityData) (M : PerfMatch 8)
    (ι : Fin 4 ↪ Fin 8) (hM : ∀ a, M.mate (ι a) = ι (matchI.mate a))
    (h01 : s(ι 0, ι 1) ∈ m.supX) (h23 : s(ι 2, ι 3) ∈ m.supX)
    (hboth : m.twoCovX ι matchI = true) :
    ¬ Odd (univ.filter fun μ : PerfMatch 8 =>
      PerfMatch.MatchConnected μ M ∧ m.xY μ = true).card := by
  intro hodd
  let e := s(ι 0, ι 1)
  let f := s(ι 2, ι 3)
  have he : e ∈ M.pairs := (M.mem_pairs_iff _ _).mpr (hM 0)
  have hf : f ∈ M.pairs := (M.mem_pairs_iff _ _).mpr (hM 2)
  have hne : e ≠ f := by
    intro h
    rcases Sym2.eq_iff.mp h with h' | h'
    · exact (by decide : (0 : Fin 4) ≠ 2) (ι.injective h'.1)
    · exact (by decide : (0 : Fin 4) ≠ 3) (ι.injective h'.1)
  have hs (g : Sym2 (Fin 8)) (hg : g ∈ m.supX) : m.sY M g = false := by
    cases h : m.sY M g
    · rfl
    · exact False.elim (disjoint_left.mp m.hsup_disj hg (m.hsY_imp M g h))
  have hy : m.yY M e f = true := by
    have hp := m.hsplitY_pair M he hf hne
    rw [decide_eq_true hodd, hs e h01, hs f h23] at hp
    cases h : m.yY M e f <;> simp [h] at hp ⊢
  have hpairs : matchI.pairs.image (Sym2.map ι) = {e,f} := by
    rw [show matchI.pairs = {s(0,1),s(2,3)} by decide, image_insert, image_singleton]
    rfl
  obtain ⟨μ, hμ, hcov⟩ := m.hyY_imp M e f ι matchI hy hM hpairs
  exact Bool.noConfusion (hcov.symm.trans (m.htwoCov_excl ι matchI μ hμ.symm hboth))

/-! ## The four labelled vertices and their two opposite edges -/

section LocalCovers

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Multigraph V E} {p : Fin 8 → V} {S : Finset E}

omit [Fintype E] [DecidableEq E] in
lemma cover_order (hp : G.IsPathCover (m := 4) p P_canon8 S) :
    S.card + 4 = Fintype.card V := by
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hp.1 v)
  rw [sum_add_distrib, G.sum_deg_eq_two_mul_card, sum_portMult, sum_const, card_univ,
    smul_eq_mul] at h
  have hu : (univ.filter fun i : Fin 8 => p i ∈ univ) = univ := by simp
  rw [hu, card_univ, Fintype.card_fin] at h
  omega

omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma twin (hp : G.IsPathCover (m := 4) p P_canon8 ∅) (i : Fin 8) :
    p (P_canon8.mate i) = p i := by
  have hbot : G.toSimpleGraph ∅ = ⊥ := by
    ext x y
    simp [adj_toSimpleGraph_iff]
  have hr := hp.2.1 i
  rw [hbot, SimpleGraph.reachable_bot] at hr
  exact hr.symm

omit [Fintype E] in
private lemma vertices (hp : G.IsPathCover (m := 4) p P_canon8 ∅)
    (j : Fin 3) (u : Fin 4) : Function.Injective (p ∘ block j u) := by
  intro a b h
  rcases (hp.reachable_ports_iff (block j u b) (block j u a)).mp
      (by change p (block j u a) = p (block j u b) at h; rw [h]) with h' | h'
  · exact (block j u).injective h'
  · exact slot_distinct j u a b (.inr h')

private lemma opposite (hn : Fintype.card V = 4) (hG : G.IsHamiltonCycle univ)
    {v : Fin 4 → V} (hv : Function.Injective v) (e : E) (he : G.ends e = s(v 0, v 1)) :
    ∃ f : E, G.ends f = s(v 2, v 3) := by
  have hsurj : Function.Surjective v :=
    (Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, by simp [hn]⟩ |>.2
  let A := G.incEdges univ (v 0)
  let B := G.incEdges univ (v 1)
  have hlt : (A ∪ B).card < (univ : Finset E).card := by
    have hmem : e ∈ A ∩ B := by simp [A, B, he]
    have ha : A.card = 2 := hG.2 _
    have hb : B.card = 2 := hG.2 _
    have hpos := card_pos.mpr ⟨_, hmem⟩
    have h := card_union_add_card_inter A B
    rw [hG.card_eq, hn]
    omega
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨a, b, hab, hend⟩ := G.exists_ends_pair f
  obtain ⟨i, rfl⟩ := hsurj a
  obtain ⟨l, rfl⟩ := hsurj b
  have hi : i ≠ 0 ∧ i ≠ 1 := by
    constructor <;> intro h <;> subst i <;> apply hf <;> simp [A, B, hend]
  have hl : l ≠ 0 ∧ l ≠ 1 := by
    constructor <;> intro h <;> subst l <;> apply hf <;> simp [A, B, hend]
  have hil : i ≠ l := fun h => hab (congrArg v h)
  refine ⟨f, hend.trans ?_⟩
  rcases (show i = 2 ∧ l = 3 ∨ i = 3 ∧ l = 2 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact Sym2.eq_swap

private lemma square_edges (hn : Fintype.card V = 4) (hG : G.IsHamiltonCycle univ)
    (hp : G.IsPathCover (m := 4) p P_canon8 ∅) :
    ∃ (j : Fin 3) (e f : E), ∀ u : Fin 4,
      G.ends e = s(p (block j u 0), p (block j u 1)) ∧
      G.ends f = s(p (block j u 2), p (block j u 3)) := by
  obtain ⟨e, _, he⟩ := G.deg_pos_iff.mp (show 0 < G.deg univ (p 0) by rw [hG.2]; decide)
  let y := G.other e (p 0) he
  have hy : y ≠ p 0 := G.other_ne e _ he
  have hsurj : Function.Surjective (p ∘ block 0 0) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨vertices hp 0 0, by simp [hn]⟩ |>.2
  obtain ⟨i, hi⟩ := hsurj y
  have hsel : ∃ j : Fin 3, p (block j 0 1) = y := by
    fin_cases i
    · exact (hy hi.symm).elim
    · exact ⟨0, hi⟩
    · exact ⟨1, hi⟩
    · exact ⟨2, hi⟩
  obtain ⟨j, hj⟩ := hsel
  have h0 : block j 0 0 = 0 := by fin_cases j <;> rfl
  have hab : G.ends e = s(p (block j 0 0), p (block j 0 1)) := by
    rw [h0, hj]
    exact G.ends_eq_mk_other e _ he
  obtain ⟨f, hf⟩ := opposite hn hG (vertices hp j 0) e hab
  refine ⟨j, e, f, fun u => ?_⟩
  have hs (a : Fin 4) : p (block j u a) = p (block j 0 a) := by
    rcases same_vertex j u a with h | h
    · rw [h]
    · rw [h, twin hp]
  simp only [hs]
  exact ⟨hab, hf⟩

/-! ## Literal supports obtained by joining red paths -/

private def pairSlots (j : Fin 3) (u : Fin 4) (rev : Bool) : Fin 4 → Fin 8 :=
  let ι := block j u
  if rev then ![ι 2, ι 3, ι 0, ι 1] else ι

private def firstTwo (q : Fin 4 → Fin 8) : Fin 2 → Fin 8 := ![q 0, q 1]
private def lastSix (q : Fin 4 → Fin 8) : Fin 6 → Fin 8 :=
  let t := P_canon8.mate
  ![t (q 0), t (q 1), q 2, t (q 2), q 3, t (q 3)]

private theorem slots_check : ∀ (j : Fin 3) (u : Fin 4) (rev : Bool),
    let q := pairSlots j u rev
    (∀ a b, q a = q b ∨ q a = P_canon8.mate (q b) → a = b) ∧
    (∀ a b, firstTwo q a = firstTwo q b → a = b) ∧
    (∀ a b, lastSix q a = lastSix q b → a = b) ∧
    (∀ a b, firstTwo q a ≠ lastSix q b) := by decide

private def threePairs : PerfMatch 6 := ⟨PerfMatch.canFin6A, by decide, by decide⟩

private abbrev mate := P_canon8.mate

private def roster (q : Fin 4 → Fin 8) : Fin 8 → Fin 8 :=
  ![q 0, q 1, q 2, q 3, mate (q 0), mate (q 1), mate (q 2), mate (q 3)]

private theorem roster_check : ∀ (j : Fin 3) (u : Fin 4) (rev : Bool) (i : Fin 8),
    ∃ k, roster (pairSlots j u rev) k = i := by decide

private def hit (x y : V) : ℕ := if y = x then 1 else 0

omit [Fintype V] in
private lemma edge_hits (x a b : V) (hne : a ≠ b) :
    (if x ∈ s(a,b) then 1 else 0 : ℕ) = hit x a + hit x b := by
  by_cases h : x = a
  · subst x; simp [hit, Ne.symm hne]
  by_cases h' : x = b
  · subst x; simp [hit, hne]
  simp [hit, Sym2.mem_iff, h, h', Ne.symm h, Ne.symm h']

omit [Fintype V] in
private lemma portSum {n : ℕ} (p : Fin n → V) (x : V) :
    portMult p x = ∑ i, hit x (p i) := by
  rw [portMult, card_filter]
  rfl

omit [Fintype V] in
private lemma counts (p : Fin 8 → V) (j : Fin 3) (u : Fin 4) (rev : Bool) (x : V) :
    let q := pairSlots j u rev
    portMult p x = hit x (p (q 0)) + hit x (p (q 1)) + portMult (p ∘ lastSix q) x ∧
    portMult p x = hit x (p (mate (q 0))) + hit x (p (mate (q 1))) +
      hit x (p (mate (q 2))) + hit x (p (mate (q 3))) + portMult (p ∘ q) x := by
  let q := pairSlots j u rev
  have hb : Function.Bijective (roster q) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨roster_check j u rev, rfl⟩
  have he : portMult p x = ∑ k, hit x (p (roster q k)) := by
    rw [portMult, card_filter]
    exact (Equiv.sum_comp (Equiv.ofBijective (roster q) hb) (fun i => hit x (p i))).symm
  change portMult p x = hit x (p (q 0)) + hit x (p (q 1)) + portMult (p ∘ lastSix q) x ∧
    portMult p x = hit x (p (mate (q 0))) + hit x (p (mate (q 1))) +
      hit x (p (mate (q 2))) + hit x (p (mate (q 3))) + portMult (p ∘ q) x
  rw [he]
  simp only [portSum, Fin.sum_univ_succ, Fin.sum_univ_zero, Function.comp_apply,
    roster, lastSix, mate, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero,
    show (0 : Fin 3).succ = (1 : Fin 4) by rfl,
    show (0 : Fin 2).succ.succ = (2 : Fin 4) by rfl,
    show (0 : Fin 1).succ.succ.succ = (3 : Fin 4) by rfl]
  constructor
  · ac_rfl
  · rw [add_comm (_ + _ + _ + _) (hit x (p (q 0)) + _)]
    simp only [add_assoc]

omit [Fintype E] [DecidableEq E] [Fintype V] in
private lemma reaches_roster (hp : G.IsPathCover (m := 4) p P_canon8 S)
    (j : Fin 3) (u : Fin 4) (rev : Bool) (x : V) :
    ∃ i, (G.toSimpleGraph S).Reachable x (p (pairSlots j u rev i)) := by
  obtain ⟨k, hk⟩ := hp.2.2 x
  obtain ⟨l, hl⟩ := roster_check j u rev k
  subst k
  fin_cases l
  · exact ⟨0, hk⟩
  · exact ⟨1, hk⟩
  · exact ⟨2, hk⟩
  · exact ⟨3, hk⟩
  · exact ⟨0, hk.trans (hp.2.1 _).symm⟩
  · exact ⟨1, hk.trans (hp.2.1 _).symm⟩
  · exact ⟨2, hk.trans (hp.2.1 _).symm⟩
  · exact ⟨3, hk.trans (hp.2.1 _).symm⟩

private lemma singleton (hG : G.IsHamiltonCycle Sᶜ)
    (hp : G.IsPathCover (m := 4) p P_canon8 S) (j : Fin 3) (u : Fin 4) (rev : Bool)
    (e : E) (heS : e ∈ Sᶜ)
    (he : G.ends e = s(p (pairSlots j u rev 0), p (pairSlots j u rev 1))) :
    HasSingletonSupport G p (pairSlots j u rev 0) (pairSlots j u rev 1) := by
  let q := pairSlots j u rev
  obtain ⟨h4, h2, h6, h26⟩ := slots_check j u rev
  let α : Fin 2 ↪ Fin 8 := ⟨firstTwo q, fun {a b} => h2 a b⟩
  let β : Fin 6 ↪ Fin 8 := ⟨lastSix q, fun {a b} => h6 a b⟩
  have hab : q 0 ≠ q 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (h4 _ _ (.inl h))
  change G.ends e = s(p (q 0), p (q 1)) at he
  have hn : p (q 0) ≠ p (q 1) := fun h => G.loopless e (he ▸ Sym2.mk_isDiag_iff.mpr h)
  have hc := (hG.erase_isSpanningTree heS).1
  refine ⟨hab, Sᶜ.erase e, α, β, threePairs, rfl, rfl, h26, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    have hd := G.deg_erase_of_mem heS x
    rw [hG.2, he, edge_hits _ _ _ hn] at hd
    change G.deg (Sᶜ.erase e) x + portMult (p ∘ firstTwo q) x = 2
    rw [portSum]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    exact hd
  · exact fun _ => hc.preconnected _ _
  · exact fun _ => ⟨0, hc.preconnected _ _⟩
  · rw [show (Sᶜ.erase e : Finset E)ᶜ = insert e S by ext; simp]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hd := hp.1 x
      rw [(counts p j u rev x).1] at hd
      rw [G.deg_insert_of_notMem (mem_compl.mp heS), he, edge_hits _ _ _ hn, add_assoc]
      exact hd
    · have path (i : Fin 4) := G.reachable_mono (subset_insert e S) (hp.2.1 (q i))
      have adj : (G.toSimpleGraph (insert e S)).Adj (p (q 0)) (p (q 1)) :=
        ⟨e, mem_insert_self _ _, he⟩
      have hp01 := ((path 0).symm.trans adj.reachable).trans (path 1)
      intro l
      fin_cases l
      · exact hp01
      · exact hp01.symm
      · exact path 2
      · exact (path 2).symm
      · exact path 3
      · exact (path 3).symm
    · intro x
      obtain ⟨i, hi⟩ := reaches_roster hp j u rev x
      have ht := G.reachable_mono (subset_insert e S) (hi.trans (hp.2.1 _))
      fin_cases i
      · exact ⟨0, ht⟩
      · exact ⟨1, ht⟩
      · exact ⟨3, ht⟩
      · exact ⟨5, ht⟩

omit [Fintype E] in
private lemma two_cover (hp : G.IsPathCover (m := 4) p P_canon8 S) (j : Fin 3) (u : Fin 4)
    (e f : E) (heS : e ∉ S) (hfS : f ∉ S)
    (he : G.ends e = s(p (mate (block j u 0)), p (mate (block j u 1))))
    (hf : G.ends f = s(p (mate (block j u 2)), p (mate (block j u 3)))) :
    HasTwoCoverSupport G p (block j u) matchI := by
  let q := block j u
  let v := p ∘ mate ∘ q
  change G.ends e = s(v 0, v 1) at he
  change G.ends f = s(v 2, v 3) at hf
  have hv : Function.Injective v := by
    intro a b h
    apply slot_distinct j u a b
    have hr := (hp.2.1 (q a)).trans (show (G.toSimpleGraph S).Reachable (v a) (v b) by rw [h])
    exact (hp.reachable_ports_iff (q b) (q a)).mp ((hr.trans (hp.2.1 _).symm).symm)
  have hef : e ≠ f := by
    intro h
    have heq : s(v 0, v 1) = s(v 2, v 3) := he.symm.trans (h ▸ hf)
    simp [hv.eq_iff] at heq
  let T := insert e (insert f S)
  have hsub : S ⊆ T := (subset_insert f S).trans (subset_insert e _)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro x
    have hd := hp.1 x
    rw [(counts p j u false x).2] at hd
    have h01 : v 0 ≠ v 1 := hv.ne (by decide)
    have h23 : v 2 ≠ v 3 := hv.ne (by decide)
    rw [show T = insert e (insert f S) by rfl,
      G.deg_insert_of_notMem (show e ∉ insert f S by simp [hef, heS]),
      G.deg_insert_of_notMem hfS, he, hf, edge_hits _ _ _ h01, edge_hits _ _ _ h23]
    change G.deg S x + (hit x (v 0) + hit x (v 1) + hit x (v 2) + hit x (v 3) +
      portMult (p ∘ q) x) = 2 at hd
    change _ + portMult (p ∘ q) x = 2
    omega
  · have path (i : Fin 4) := G.reachable_mono hsub (hp.2.1 (q i))
    have h1 : (G.toSimpleGraph T).Adj (v 0) (v 1) := ⟨e, mem_insert_self _ _, he⟩
    have h2 : (G.toSimpleGraph T).Adj (v 2) (v 3) := ⟨f, by simp [T], hf⟩
    have p1 := ((path 0).trans h1.reachable).trans (path 1).symm
    have p2 := ((path 2).trans h2.reachable).trans (path 3).symm
    intro i
    fin_cases i
    · exact p1
    · exact p1.symm
    · exact p2
    · exact p2.symm
  · intro x
    obtain ⟨i, hi⟩ := reaches_roster hp j u false x
    exact ⟨i, G.reachable_mono hsub hi⟩

/-! ## The pentagon with its single red chord -/

omit [Fintype E] [Fintype V] [DecidableEq V] in
private lemma red_reach {r : E} {a b : V} (hr : G.ends r = s(a,b)) (x y : V) :
    (G.toSimpleGraph {r}).Reachable x y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hbot : G.toSimpleGraph ∅ = ⊥ := by ext; simp [adj_toSimpleGraph_iff]
  rw [show ({r} : Finset E) = insert r ∅ by rfl, G.reachable_insert_iff hr, hbot]
  simp only [SimpleGraph.reachable_bot, eq_comm (a := b) (b := y), eq_comm (a := a) (b := y)]

private lemma pentagon {r : E} {a b : V} (hr : G.ends r = s(a,b)) (hab : a ≠ b)
    (hn : Fintype.card V = 5) (hinj : Function.Injective G.ends)
    (hG : G.IsHamiltonCycle {r}ᶜ) :
    ∃ c d : V, c ≠ d ∧ c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
      ∀ x y, ¬ (G.toSimpleGraph {r}).Reachable x y →
        (x ∈ s(c,d) ↔ y ∈ s(c,d)) → (G.toSimpleGraph {r}ᶜ).Adj x y := by
  let T := ({r}ᶜ : Finset E)
  let A := G.incEdges T a
  let B := G.incEdges T b
  have ha : A.card = 2 := hG.2 _
  have hb : B.card = 2 := hG.2 _
  have disj : Disjoint A B := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨heT, hea⟩ := mem_incEdges.mp he
    have heb := (mem_incEdges.mp he').2
    have heq := G.ends_eq_mk_other e a hea
    rw [heq, Sym2.mem_iff] at heb
    rw [← heb.resolve_left (Ne.symm hab)] at heq
    exact (mem_compl.mp heT) (mem_singleton.mpr (hinj (heq.trans hr.symm)))
  have sub : A ∪ B ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcard : (T \ (A ∪ B)).card = 1 := by
    rw [card_sdiff_of_subset sub, card_union_of_disjoint disj, ha, hb, hG.card_eq, hn]
  obtain ⟨f, hf⟩ := card_eq_one.mp hcard
  obtain ⟨hfT, hfAB⟩ := mem_sdiff.mp (show f ∈ T \ (A ∪ B) by rw [hf]; exact mem_singleton_self _)
  obtain ⟨c, d, hcd, hend⟩ := G.exists_ends_pair f
  have hca : c ≠ a := by rintro rfl; exact hfAB (mem_union_left _ (mem_incEdges.mpr ⟨hfT, by simp [hend]⟩))
  have hcb : c ≠ b := by rintro rfl; exact hfAB (mem_union_right _ (mem_incEdges.mpr ⟨hfT, by simp [hend]⟩))
  have hda : d ≠ a := by rintro rfl; exact hfAB (mem_union_left _ (mem_incEdges.mpr ⟨hfT, by simp [hend]⟩))
  have hdb : d ≠ b := by rintro rfl; exact hfAB (mem_union_right _ (mem_incEdges.mpr ⟨hfT, by simp [hend]⟩))
  have middle (z : V) (hza : z ≠ a) (hzb : z ≠ b) (hz : z ∉ s(c,d)) :
      (G.toSimpleGraph T).Adj z a ∧ (G.toSimpleGraph T).Adj z b := by
    have options (e : E) (he : e ∈ G.incEdges T z) :
        G.ends e = s(z,a) ∨ G.ends e = s(z,b) := by
      obtain ⟨heT, hez⟩ := mem_incEdges.mp he
      have hem : e ∈ A ∪ B := by
        by_contra hn'
        have hef : e ∈ T \ (A ∪ B) := mem_sdiff.mpr ⟨heT, hn'⟩
        rw [hf, mem_singleton] at hef
        exact hz (by rwa [hef, hend] at hez)
      have heq := G.ends_eq_mk_other e z hez
      rcases mem_union.mp hem with ha' | hb'
      · have he' := (mem_incEdges.mp ha').2
        rw [heq, Sym2.mem_iff] at he'
        exact .inl (by rwa [← he'.resolve_left (Ne.symm hza)] at heq)
      · have he' := (mem_incEdges.mp hb').2
        rw [heq, Sym2.mem_iff] at he'
        exact .inr (by rwa [← he'.resolve_left (Ne.symm hzb)] at heq)
    have htwo : (G.incEdges T z).card = 2 := hG.2 _
    obtain ⟨e, he, g, hg, hne⟩ := one_lt_card.mp (show 1 < (G.incEdges T z).card by omega)
    have ht := (mem_incEdges.mp he).1
    have hu := (mem_incEdges.mp hg).1
    rcases options e he with he' | he' <;> rcases options g hg with hg' | hg'
    · exact (hne (hinj (he'.trans hg'.symm))).elim
    · exact ⟨⟨e, ht, he'⟩, ⟨g, hu, hg'⟩⟩
    · exact ⟨⟨g, hu, hg'⟩, ⟨e, ht, he'⟩⟩
    · exact (hne (hinj (he'.trans hg'.symm))).elim
  refine ⟨c, d, hcd, hca, hcb, hda, hdb, ?_⟩
  intro x y hxy hside
  rw [red_reach hr] at hxy
  push Not at hxy
  by_cases hx : x ∈ s(c,d)
  · have hy := hside.mp hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact (hxy.1 rfl).elim
    · exact ⟨f, hfT, hend⟩
    · exact ⟨f, hfT, hend.trans Sym2.eq_swap⟩
    · exact (hxy.1 rfl).elim
  have hy : y ∉ s(c,d) := mt hside.mpr hx
  by_cases hxa : x = a
  · subst x; exact (middle y (Ne.symm hxy.1) (hxy.2.1 rfl) hy).1.symm
  by_cases hxb : x = b
  · subst x; exact (middle y (hxy.2.2 rfl) (Ne.symm hxy.1) hy).2.symm
  obtain ⟨h1,h2⟩ := middle x hxa hxb hx
  by_cases hya : y = a
  · rwa [hya]
  by_cases hyb : y = b
  · rwa [hyb]
  have hu : ({x,y,c,d,a,b} : Finset V).card = 6 := by
    simp only [Sym2.mem_iff, not_or] at hx hy
    simp [hxy.1, hxa, hxb, hya, hyb, hx.1, hx.2, hy.1, hy.2, hcd, hca, hcb, hda, hdb, hab]
  have hbnd := card_le_univ ({x,y,c,d,a,b} : Finset V)
  omega

private def group (i l x : Fin 8) := decide (x = i ∨ x = mate i ∨ x = l ∨ x = mate l)

private theorem groups :
    ∀ i l : Fin 8, i ≠ l → i ≠ mate l → ∃ j : Fin 3, ∀ u : Fin 4,
      group i l (block j u 0) = group i l (block j u 1) ∧
      group i l (block j u 2) = group i l (block j u 3) := by decide

private def BothEnds (G : Multigraph V E) (S : Finset E) (p : Fin 8 → V) (i l : Fin 8) : Prop :=
  (G.toSimpleGraph Sᶜ).Adj (p i) (p l) ∧
  (G.toSimpleGraph Sᶜ).Adj (p (mate i)) (p (mate l))

private def Joins (G : Multigraph V E) (S : Finset E) (p : Fin 8 → V) : Prop :=
  ∃ j : Fin 3, ∀ u : Fin 4,
    BothEnds G S p (block j u 0) (block j u 1) ∧
    BothEnds G S p (block j u 2) (block j u 3)

private lemma five_joins (hn : Fintype.card V = 5) (hinj : Function.Injective G.ends)
    (hp : G.IsPathCover (m := 4) p P_canon8 S) (hG : G.IsHamiltonCycle Sᶜ) :
    Joins G S p := by
  obtain ⟨r, rfl⟩ := card_eq_one.mp (show S.card = 1 by have := cover_order hp; omega)
  obtain ⟨a, b, hab, hr⟩ := G.exists_ends_pair r
  obtain ⟨c, d, hcd, hca, hcb, hda, hdb, blue⟩ := pentagon hr hab hn hinj hG
  have single (z : V) (ha : z ≠ a) (hb : z ≠ b) :
      ∃ i, p i = z ∧ p (mate i) = z := by
    obtain ⟨i, hi⟩ := hp.2.2 z
    have hi' := hi.trans (hp.2.1 i)
    rw [red_reach hr] at hi hi'
    exact ⟨i, ((hi.resolve_right (by simp [ha, hb]))).symm, (hi'.resolve_right (by simp [ha, hb])).symm⟩
  obtain ⟨i, hi, hi'⟩ := single c hca hcb
  obtain ⟨l, hl, hl'⟩ := single d hda hdb
  have hil : i ≠ l := fun h => hcd (hi.symm.trans (h ▸ hl))
  have hil' : i ≠ mate l := fun h => hcd (hi.symm.trans (h ▸ hl'))
  have side (k : Fin 8) : p k ∈ s(c,d) ↔ group i l k = true := by
    simp only [group, decide_eq_true_eq, Sym2.mem_iff]
    constructor
    · rintro (h | h)
      · by_cases hk : k = i
        · exact .inl hk
        · exact .inr (.inl (hp.pair_of_coincident (Ne.symm hk) (hi.trans h.symm)).symm)
      · by_cases hk : k = l
        · exact .inr (.inr (.inl hk))
        · exact .inr (.inr (.inr (hp.pair_of_coincident (Ne.symm hk) (hl.trans h.symm)).symm))
    · rintro (rfl | rfl | rfl | rfl)
      · exact .inl hi
      · exact .inl hi'
      · exact .inr hl
      · exact .inr hl'
  have twin_side (k : Fin 8) : p (mate k) ∈ s(c,d) ↔ p k ∈ s(c,d) := by
    rw [side, side, show group i l (mate k) = group i l k from
      (by decide : ∀ i l k : Fin 8, group i l (mate k) = group i l k) i l k]
  obtain ⟨j, hj⟩ := groups i l hil hil'
  refine ⟨j, fun u => ?_⟩
  have connect (x y : Fin 4) (hne : x ≠ y)
      (he : group i l (block j u x) = group i l (block j u y)) :
      BothEnds G {r} p (block j u x) (block j u y) := by
    have hn' : ¬ (G.toSimpleGraph {r}).Reachable (p (block j u x)) (p (block j u y)) :=
      fun h => hne (slot_distinct j u x y ((hp.reachable_ports_iff _ _).mp h.symm))
    refine ⟨blue _ _ hn' (by rw [side, side, he]), blue _ _ ?_ ?_⟩
    · intro h
      exact hn' (((hp.2.1 _).trans h).trans (hp.2.1 _).symm)
    · rw [twin_side, twin_side, side, side, he]
  exact ⟨connect 0 1 (by decide) (hj u).1, connect 2 3 (by decide) (hj u).2⟩

private lemma four_joins (hn : Fintype.card V = 4)
    (hp : G.IsPathCover (m := 4) p P_canon8 S) (hG : G.IsHamiltonCycle Sᶜ) :
    Joins G S p := by
  have hS : S = ∅ := card_eq_zero.mp (by have := cover_order hp; omega)
  subst S
  rw [compl_empty] at hG
  obtain ⟨j, e, f, hedge⟩ := square_edges hn hG hp
  refine ⟨j, fun u => ?_⟩
  obtain ⟨he, hf⟩ := hedge u
  simp only [BothEnds, compl_empty, mate, twin hp]
  exact ⟨⟨⟨e, mem_univ _, he⟩, ⟨e, mem_univ _, he⟩⟩,
    ⟨⟨f, mem_univ _, hf⟩, ⟨f, mem_univ _, hf⟩⟩⟩

/-- Joining opposite ends of both pairs of paths realizes the two-cover.
Deleting a single joining edge from the blue cycle realizes either singleton. -/
private theorem joins_impossible (hj : Joins G S p)
    (m : EightCutParityData) (hp : G.IsPathCover (m := 4) p P_canon8 S)
    (hG : G.IsHamiltonCycle Sᶜ)
    (hs : ∀ a b, HasSingletonSupport G p a b → s(a,b) ∈ m.supX)
    (ht : ∀ ι μ, HasTwoCoverSupport G p ι μ → m.twoCovX ι μ = true) : False := by
  obtain ⟨j, hedge⟩ := hj
  obtain ⟨u, hu⟩ := odd_closure m j
  obtain ⟨⟨⟨e, heS, he⟩, ⟨e', heS', he'⟩⟩, ⟨⟨f, hfS, hf⟩, ⟨f', hfS', hf'⟩⟩⟩ := hedge u
  apply supported_split_forbidden m (match105 (closureIdx j u)) (block j u) (closure_on_block j u)
    (hs _ _ (singleton hG hp j u false e heS he))
    (hs _ _ (singleton hG hp j u true f hfS hf))
    (ht _ _ (two_cover hp j u e' f' (mem_compl.mp heS') (mem_compl.mp hfS') he' hf'))
  exact of_decide_eq_true ((profile_eq_rowBit m.xY (closureIdx j u)).trans hu)


private def movePair (a b : Fin 8) : Equiv.Perm (Fin 8) :=
  if b = mate a then Equiv.swap a b
  else (Equiv.swap a b).trans (Equiv.swap (mate a) (mate b))

private def sendPair (a b : Fin 8) : Equiv.Perm (Fin 8) :=
  let τ := movePair 0 a
  τ.trans (movePair (τ 2) b)

set_option maxRecDepth 4096 in
private theorem sendPair_spec : ∀ a b : Fin 8, a ≠ b → mate a ≠ b →
    sendPair a b 0 = a ∧ sendPair a b 2 = b ∧
      ∀ i, sendPair a b (mate i) = mate (sendPair a b i) := by
  decide

/-- Any blue edge joining ends of distinct red paths supplies a singleton
support, with the complementary three paths on the unused labels. -/
theorem singleton_of_blue (hG : G.IsHamiltonCycle Sᶜ)
    (hp : G.IsPathCover (m := 4) p P_canon8 S) {a b : Fin 8}
    (hne : a ≠ b) (hd : P_canon8.mate a ≠ b)
    (hadj : (G.toSimpleGraph Sᶜ).Adj (p a) (p b)) : HasSingletonSupport G p a b := by
  let σ := sendPair a b
  have h := sendPair_spec a b hne hd
  have ha : σ 0 = a := h.1
  have hb : σ 2 = b := h.2.1
  have he : P_canon8.permute σ.symm = P_canon8 := by
    apply PerfMatch.ext
    funext i
    exact σ.symm_apply_eq.mpr (h.2.2 i).symm
  have hq := transport_isPathCover_fin8 σ.symm G p P_canon8 S hp
  rw [he] at hq
  obtain ⟨e, heS, hend⟩ := hadj
  have hh : HasSingletonSupport G (p ∘ σ) 0 2 :=
    singleton hG hq 0 0 false e heS (by
      change G.ends e = s(p (σ 0),p (σ 2))
      rwa [ha,hb])
  obtain ⟨_, A, ι, κ, μ, h0, h1, hs, hP, hQ⟩ := hh
  refine ⟨hne, A, ι.trans σ.toEmbedding, κ.trans σ.toEmbedding, μ,
    (congrArg σ h0).trans ha, (congrArg σ h1).trans hb, ?_, hP, hQ⟩
  exact fun i j => σ.injective.ne (hs i j)

end LocalCovers

lemma shore_simple {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (X : Finset V) (v₀ : {v // v ∈ X}) :
    Function.Injective (sideMultigraph G X (internalEdges G X) (Subset.refl _) v₀).ends := by
  let GX := sideMultigraph G X (internalEdges G X) (Subset.refl _) v₀
  have back (e : {e : Sym2 V // e ∈ internalEdges G X}) :
      (GX.ends e).map Subtype.val = e.val := by
    have hall : ∀ y ∈ e.1, y ∈ X := (mem_filter.mp e.2).2
    have heG := SimpleGraph.mem_edgeFinset.mp (mem_filter.mp e.2).1
    obtain ⟨a, b, _, hend⟩ := (Multigraph.ofSimpleGraph G).exists_ends_pair ⟨e.1, heG⟩
    change e.1 = s(a,b) at hend
    have ha : a ∈ X := hall a (by simp [hend])
    have hb : b ∈ X := hall b (by simp [hend])
    simp [GX, sideMultigraph, hend, ha, hb]
  intro e f h
  exact Subtype.ext ((back e).symm.trans ((congrArg (Sym2.map Subtype.val) h).trans (back f)))

/-- Data supplied by a putative counterexample, before choosing a frame. -/
structure Shore (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  G : Multigraph V E
  S : Finset E
  p : Fin 8 → V
  m : EightCutParityData
  inj : Function.Injective G.ends
  red : G.IsPathCover (m := 4) p P_canon8 S
  blue : G.IsHamiltonCycle Sᶜ
  singles : ∀ a b, HasSingletonSupport G p a b → s(a,b) ∈ m.supX
  doubles : ∀ ι μ, HasTwoCoverSupport G p ι μ → m.twoCovX ι μ = true

/-- The graph-to-shore reduction shared by the direct and enumerated cases. -/
theorem second_of_no_shore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (hcut : (cutEdges G X).card = 8)
    (exclude : ∀ _ : Shore {v // v ∈ X} {e // e ∈ internalEdges G X}, False) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      ((H ∩ cutEdges G X).card = 2 ∨ (H ∩ cutEdges G X).card = 4 ∨
        H ∩ cutEdges G X = cutEdges G X) := by
  let eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcut])
  obtain ⟨_, hsub, _, _, _, _⟩ := twoCycle_decomp_edges G hreg hR hBX hBY hdisjX hdisjY
  have h8 : (R ∩ cutEdges G X).card = 8 := by rwa [inter_eq_right.mpr hsub]
  by_contra hnone
  push Not at hnone
  obtain ⟨m, p, S, hp, hG, hs, ht, _⟩ := eightCut_to_parity_data G hreg R B_X B_Y X
    hR hBX hBY hdisjX hdisjY eCut
    (fun H hH he => by by_contra hne; exact (hnone H hH hne).2.2 he)
    (fun H hH h2 => (hnone H hH (by rintro rfl; omega)).1 h2)
    (fun H hH h4 => (hnone H hH (by rintro rfl; omega)).2.1 h4)
  exact exclude ⟨_,S,p,m,shore_simple G X _,hp,hG,hs,ht⟩

/-- The square and pentagon are eliminated directly. -/
theorem small {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s : Shore V E) (hn : Fintype.card V ≤ 5) : False := by
  apply joins_impossible _ s.m s.red s.blue s.singles s.doubles
  have hlow := cover_order s.red
  rcases (show Fintype.card V = 4 ∨ Fintype.card V = 5 by omega) with h | h
  · exact four_joins h s.red s.blue
  · exact five_joins h s.inj s.red s.blue

/-- An eight-cut with a shore of order at most five has a second Hamilton cycle using
two, four or eight cut edges. The labels are arbitrary and may coincide at
either end. The other shore is unrestricted. -/
theorem short_shore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (hcut : (cutEdges G X).card = 8) (hn : X.card ≤ 5) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      ((H ∩ cutEdges G X).card = 2 ∨ (H ∩ cutEdges G X).card = 4 ∨
        H ∩ cutEdges G X = cutEdges G X) := by
  apply second_of_no_shore G hreg R B_X B_Y X hR hBX hBY hdisjX hdisjY hcut
  exact fun s => small s (by rwa [Fintype.card_coe])

/-- An eight-cut with a four-vertex shore has a second Hamilton cycle using
two, four or eight cut edges. The labels are arbitrary and may coincide at
either end. The other shore is unrestricted. -/
theorem four_vertex_shore {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hreg : IsFourRegularSimple G)
    (R B_X B_Y : Finset (Sym2 V)) (X : Finset V)
    (hR : IsHamiltonCycleEdges G R)
    (hBX : IsCycleOn G X B_X) (hBY : IsCycleOn G Xᶜ B_Y)
    (hdisjX : Disjoint R B_X) (hdisjY : Disjoint R B_Y)
    (hcut : (cutEdges G X).card = 8) (hn : X.card = 4) :
    ∃ H : Finset (Sym2 V), IsHamiltonCycleEdges G H ∧ H ≠ R ∧
      ((H ∩ cutEdges G X).card = 2 ∨ (H ∩ cutEdges G X).card = 4 ∨
        H ∩ cutEdges G X = cutEdges G X) := by
  exact short_shore G hreg R B_X B_Y X hR hBX hBY hdisjX hdisjY hcut (by omega)

end Sheehan.EightCutShort
