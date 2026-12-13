import MathProofs.Sheehan.EightCutCert.ModelReduction
import Mathlib.Data.Fin.VecNotation

/-!
# The four-vertex shore of an eight-edge cut

The short shore consists of a blue square and four red singletons. Choose
two opposite blue edges. Each has a complementary three-path cover, and
together they form a two-path cover. This rules out four particular odd
completions of the other shore. The matching matrix forces at least one
of them to be odd if the all-eight Hamilton cycle is unique.

There is no matching-number assumption and no bound on the other shore.
-/

namespace Sheehan.EightCutShort

open Finset Multigraph EightCutParity EightCutCert FourCut
open scoped Classical

/-! ## A four-row certificate

The groups of ports are 01, 23, 45 and 67. The first index chooses
which of the last three vertices is paired with the first. The second
index independently flips one endpoint in each physical edge. -/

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

section Square

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Multigraph V E} {p : Fin 8 → V} {S : Finset E}

omit [Fintype E] [DecidableEq E] in
private lemma empty_red (hn : Fintype.card V = 4) (hp : G.IsPathCover (m := 4) p P_canon8 S) :
    S = ∅ := by
  have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hp.1 v)
  rw [sum_add_distrib, G.sum_deg_eq_two_mul_card, sum_portMult, sum_const, card_univ,
    hn, smul_eq_mul] at h
  have hu : (univ.filter fun i : Fin 8 => p i ∈ univ) = univ := by simp
  rw [hu, card_univ, Fintype.card_fin] at h
  exact card_eq_zero.mp (by omega)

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

/-! ## Literal supports on the square -/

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

omit [Fintype V] in
private lemma port_lift {n : ℕ} {v : Fin 4 → V} (hv : Function.Injective v)
    {q : Fin n → V} (w : Fin n → Fin 4) (hw : ∀ l, q l = v (w l)) (i : Fin 4) :
    portMult q (v i) = portMult w i := by
  unfold portMult
  congr 1
  ext l
  simp only [mem_filter, hw, hv.eq_iff]

private lemma singleton (hn : Fintype.card V = 4) (hG : G.IsHamiltonCycle univ)
    (hp : G.IsPathCover (m := 4) p P_canon8 ∅) (j : Fin 3) (u : Fin 4) (rev : Bool)
    (e : E) (he : G.ends e = s(p (pairSlots j u rev 0), p (pairSlots j u rev 1))) :
    HasSingletonSupport G p (pairSlots j u rev 0) (pairSlots j u rev 1) := by
  let q := pairSlots j u rev
  let v := p ∘ q
  obtain ⟨h4, h2, h6, h26⟩ := slots_check j u rev
  have hv : Function.Injective v := by
    intro a b h
    apply h4 a b
    by_cases hq : q a = q b
    · exact .inl hq
    · exact .inr (hp.pair_of_coincident (Ne.symm hq) h.symm).symm
  have hsurj : Function.Surjective v :=
    ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, by simp [hn]⟩).2
  let α : Fin 2 ↪ Fin 8 := ⟨firstTwo q, fun {a b} => h2 a b⟩
  let β : Fin 6 ↪ Fin 8 := ⟨lastSix q, fun {a b} => h6 a b⟩
  have hab : q 0 ≠ q 1 := fun h => (by decide : (0 : Fin 4) ≠ 1) (h4 _ _ (.inl h))
  change G.ends e = s(v 0, v 1) at he
  have hw (l : Fin 6) : (p ∘ β) l = v (![0,1,2,2,3,3] l) := by
    fin_cases l <;> first | rfl | exact twin hp _
  have hc := (hG.erase_isSpanningTree (mem_univ e)).1
  refine ⟨hab, univ.erase e, α, β, threePairs, rfl, rfl, h26, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := hsurj x
    have hd := G.deg_erase_of_mem (mem_univ e) (v i)
    simp only [hG.2, he, Sym2.mem_iff, hv.eq_iff] at hd
    rw [port_lift (q := p ∘ α) hv (![0,1] : Fin 2 → Fin 4) (by intro l; fin_cases l <;> rfl)]
    have ht : ∀ a : Fin 4, portMult (![0,1] : Fin 2 → Fin 4) a =
        if a = 0 ∨ a = 1 then 1 else 0 := by decide
    rw [ht]
    exact hd
  · intro i
    exact hc.preconnected _ _
  · intro x
    exact ⟨0, hc.preconnected _ _⟩
  · rw [show (univ.erase e : Finset E)ᶜ = {e} by ext; simp]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      obtain ⟨i, rfl⟩ := hsurj x
      rw [port_lift hv (![0,1,2,2,3,3] : Fin 6 → Fin 4) hw]
      rw [show ({e} : Finset E) = insert e ∅ by rfl, G.deg_insert_of_notMem (notMem_empty _),
        deg_empty, zero_add, he]
      simp only [Sym2.mem_iff, hv.eq_iff]
      exact (by decide : ∀ a : Fin 4, (if a = 0 ∨ a = 1 then 1 else 0) +
        portMult (![0,1,2,2,3,3] : Fin 6 → Fin 4) a = 2) i
    · have hadj : (G.toSimpleGraph {e}).Adj (v 0) (v 1) := ⟨e, mem_singleton_self _, he⟩
      intro l
      rw [hw, hw]
      fin_cases l
      · exact hadj.reachable
      · exact hadj.symm.reachable
      all_goals exact .refl _
    · intro x
      obtain ⟨i, rfl⟩ := hsurj x
      have hs : ∀ a : Fin 4, ∃ l : Fin 6, (![0,1,2,2,3,3] : Fin 6 → Fin 4) l = a := by decide
      obtain ⟨l, hl⟩ := hs i
      refine ⟨l, ?_⟩
      rw [hw, hl]

omit [Fintype E] in
private lemma two_cover (hn : Fintype.card V = 4)
    (ι : Fin 4 ↪ Fin 8) (hv : Function.Injective (p ∘ ι)) (e f : E)
    (he : G.ends e = s(p (ι 0), p (ι 1))) (hf : G.ends f = s(p (ι 2), p (ι 3))) :
    HasTwoCoverSupport G p ι matchI := by
  let v := p ∘ ι
  change G.ends e = s(v 0, v 1) at he
  change G.ends f = s(v 2, v 3) at hf
  change Function.Injective v at hv
  have hsurj := ((Fintype.bijective_iff_injective_and_card v).mpr ⟨hv, by simp [hn]⟩).2
  have hef : e ≠ f := by
    intro h
    have heq : s(v 0, v 1) = s(v 2, v 3) := he.symm.trans (h ▸ hf)
    simp [hv.eq_iff] at heq
  refine ⟨{e, f}, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := hsurj x
    rw [port_lift (q := p ∘ ι) hv id (fun _ => rfl)]
    rw [G.deg_insert_of_notMem (show e ∉ ({f} : Finset E) by simpa using hef),
      show ({f} : Finset E) = insert f ∅ by rfl, G.deg_insert_of_notMem (notMem_empty _),
      deg_empty, zero_add, he, hf]
    simp only [Sym2.mem_iff, hv.eq_iff]
    fin_cases i <;> decide
  · have h1 : (G.toSimpleGraph {e,f}).Adj (v 0) (v 1) := ⟨e, by simp, he⟩
    have h2 : (G.toSimpleGraph {e,f}).Adj (v 2) (v 3) := ⟨f, by simp, hf⟩
    intro i
    fin_cases i
    · exact h1.reachable
    · exact h1.symm.reachable
    · exact h2.reachable
    · exact h2.symm.reachable
  · intro x
    obtain ⟨i, rfl⟩ := hsurj x
    exact ⟨i, .refl _⟩

private theorem square_impossible (hn : Fintype.card V = 4)
    (m : EightCutParityData) (hp : G.IsPathCover (m := 4) p P_canon8 S)
    (hG : G.IsHamiltonCycle Sᶜ)
    (hs : ∀ a b, HasSingletonSupport G p a b → s(a,b) ∈ m.supX)
    (ht : ∀ ι μ, HasTwoCoverSupport G p ι μ → m.twoCovX ι μ = true) : False := by
  have hS := empty_red hn hp
  subst S
  rw [compl_empty] at hG
  obtain ⟨j, e, f, hedge⟩ := square_edges hn hG hp
  obtain ⟨u, hu⟩ := odd_closure m j
  obtain ⟨he, hf⟩ := hedge u
  apply supported_split_forbidden m (match105 (closureIdx j u)) (block j u) (closure_on_block j u)
    (hs _ _ (singleton hn hG hp j u false e he))
    (hs _ _ (singleton hn hG hp j u true f hf))
    (ht _ _ (two_cover hn _ (vertices hp j u) e f he hf))
  exact of_decide_eq_true ((profile_eq_rowBit m.xY (closureIdx j u)).trans hu)

end Square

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
  let eCut : Fin 8 ≃ {e : Sym2 V // e ∈ cutEdges G X} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hcut])
  obtain ⟨_, hsub, _, _, _, _⟩ := twoCycle_decomp_edges G hreg hR hBX hBY hdisjX hdisjY
  have h8 : (R ∩ cutEdges G X).card = 8 := by rwa [inter_eq_right.mpr hsub]
  by_contra hnone
  push Not at hnone
  obtain ⟨m, _, _, hp, hG, hs, ht, _⟩ := eightCut_to_parity_data G hreg R B_X B_Y X
    hR hBX hBY hdisjX hdisjY eCut
    (fun H hH he => by by_contra hne; exact (hnone H hH hne).2.2 he)
    (fun H hH h2 => (hnone H hH (by rintro rfl; omega)).1 h2)
    (fun H hH h4 => (hnone H hH (by rintro rfl; omega)).2.1 h4)
  exact square_impossible (by rw [Fintype.card_coe, hn]) m hp hG hs ht

end Sheehan.EightCutShort
