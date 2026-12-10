import Mathlib

/-!
# A finite connected regular graph with a medico vertex is a hypercube

Answers Problem 5.1 posed by M. Yan, Y.-T. Xie, Z. Huang, S.-J. Xu (4 Dec 2026),
"Modularity and hypercube characterizations for k-median graphs", arXiv:2612.06800,
affirmatively (in fact for any graph with at least one medico vertex).
-/

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace KMed

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The interval `I(a,b)`. -/
noncomputable def I (G : SimpleGraph V) (a b : V) : Finset V :=
  univ.filter (fun w => G.dist a w + G.dist w b = G.dist a b)

/-- Medico vertex (definition of Hellmuth–Thekkumpadan Puthiyaveedu, arXiv:2304.06453). -/
def Medico (G : SimpleGraph V) (μ : V) : Prop :=
  ∀ u v, u ≠ μ → v ≠ μ → u ≠ v → (I G μ u ∩ I G μ v ∩ I G u v).card = 1

/-- The hypercube graph on subsets of `α`. -/
def cube (α : Type*) [DecidableEq α] : SimpleGraph (Finset α) where
  Adj s t := (symmDiff s t).card = 1
  symm := ⟨fun s t h => by simpa [symmDiff_comm] using h⟩
  loopless := ⟨fun s h => by simp at h⟩

structure Hyp (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V) (r : ℕ) : Prop where
  conn : G.Connected
  med : Medico G μ
  reg : G.IsRegularOfDegree r

variable {G : SimpleGraph V} [DecidableRel G.Adj] {μ : V} {r : ℕ}

noncomputable def D (G : SimpleGraph V) [DecidableRel G.Adj] (μ v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => G.dist μ w + 1 = G.dist μ v)

noncomputable def U (G : SimpleGraph V) [DecidableRel G.Adj] (μ v : V) : Finset V :=
  (G.neighborFinset v).filter (fun w => G.dist μ v + 1 = G.dist μ w)

lemma mem_I {a b w : V} : w ∈ I G a b ↔ G.dist a w + G.dist w b = G.dist a b := by
  simp [I]

lemma mem_D {v w : V} : w ∈ D G μ v ↔ G.Adj v w ∧ G.dist μ w + 1 = G.dist μ v := by
  simp [D]

lemma mem_U {v w : V} : w ∈ U G μ v ↔ G.Adj v w ∧ G.dist μ v + 1 = G.dist μ w := by
  simp [U]

lemma mem_D_iff_mem_U {v w : V} : w ∈ D G μ v ↔ v ∈ U G μ w := by
  rw [mem_D, mem_U, adj_comm]

lemma d1 {u v : V} (h : G.Adj u v) : G.dist u v = 1 := dist_eq_one_iff_adj.mpr h

namespace Hyp
variable (H : Hyp G μ r)
include H

lemma dz {u v : V} : G.dist u v = 0 ↔ u = v := H.conn.dist_eq_zero_iff

lemma tri (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := H.conn.dist_triangle

lemma lower (u v : V) : G.dist μ v ≤ G.dist μ u + G.dist u v := H.tri μ u v

lemma ne_of_pos {v : V} (h : 0 < G.dist μ v) : v ≠ μ := by
  rintro rfl; simp at h

lemma pos_of_ne {v : V} (h : v ≠ μ) : 0 < G.dist μ v := by
  rcases Nat.eq_zero_or_pos (G.dist μ v) with e | e
  · exact absurd ((H.dz).mp e).symm h
  · exact e

/-- No edge inside a distance layer. -/
lemma layer_adj {u v : V} (h : G.Adj u v) :
    G.dist μ u + 1 = G.dist μ v ∨ G.dist μ v + 1 = G.dist μ u := by
  have h1 := h.diff_dist_adj (u := μ)
  have huv : u ≠ v := h.ne
  rcases h1 with h1 | h1 | h1
  · exfalso
    have hu : u ≠ μ := by
      intro e; subst e
      have : G.dist u v = 0 := by rw [h1]; simp
      exact huv ((H.dz).mp this)
    have hv : v ≠ μ := by
      intro e; subst e
      have : G.dist v u = 0 := by rw [← h1]; simp
      exact huv ((H.dz).mp this).symm
    have hcard := H.med u v hu hv huv
    obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (I G μ u ∩ I G μ v ∩ I G u v).card)
    simp only [mem_inter, mem_I] at hw
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
    rw [d1 h] at hw3
    have : G.dist u w = 0 ∨ G.dist w v = 0 := by omega
    rcases this with e | e
    · have := (H.dz).mp e; subst this
      rw [d1 h] at hw2; omega
    · have := (H.dz).mp e; subst this
      rw [d1 h.symm] at hw1; omega
  · left; omega
  · right
    have hpos : 0 < G.dist μ u := by
      rcases Nat.eq_zero_or_pos (G.dist μ u) with e | e
      · exfalso
        have := (H.dz).mp e; subst this
        rw [e] at h1
        have : G.dist μ v = 0 := by simpa using h1
        exact huv ((H.dz).mp this)
      · exact e
    omega

lemma walk_parity {u v : V} (p : G.Walk u v) :
    (p.length + G.dist μ u + G.dist μ v) % 2 = 0 := by
  induction p with
  | nil => rw [Walk.length_nil]; omega
  | cons h q ih =>
    rw [Walk.length_cons]
    rcases H.layer_adj h with e | e <;> omega

lemma dist_parity (u v : V) : (G.dist u v + G.dist μ u + G.dist μ v) % 2 = 0 := by
  obtain ⟨p, hp⟩ := H.conn.exists_walk_length_eq_dist u v
  have := H.walk_parity p
  rw [hp] at this; exact this

/-- A geodesic step towards `u`. -/
lemma step {u v : V} (h : u ≠ v) : ∃ w, G.Adj v w ∧ G.dist u w + 1 = G.dist u v := by
  obtain ⟨p, hp⟩ := H.conn.exists_walk_length_eq_dist v u
  rcases p with _ | ⟨hadj, q⟩
  · exact (h rfl).elim
  · rename_i w
    refine ⟨w, hadj, ?_⟩
    rw [Walk.length_cons] at hp
    have h1 := dist_le q
    have h2 := H.tri v w u
    rw [d1 hadj] at h2
    rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := u)]
    omega

lemma exists_D {v : V} (hv : v ≠ μ) : ∃ w, w ∈ D G μ v := by
  obtain ⟨w, hw, hd⟩ := H.step (Ne.symm hv)
  exact ⟨w, mem_D.mpr ⟨hw, hd⟩⟩

lemma card_D_pos {v : V} (hv : v ≠ μ) : 0 < (D G μ v).card := by
  obtain ⟨w, hw⟩ := H.exists_D hv
  exact card_pos.mpr ⟨w, hw⟩

lemma card_D_add_U (v : V) : (D G μ v).card + (U G μ v).card = r := by
  have hU : U G μ v = (G.neighborFinset v).filter (fun w => ¬ (G.dist μ w + 1 = G.dist μ v)) := by
    ext w
    simp only [U, mem_filter, mem_neighborFinset]
    constructor
    · rintro ⟨ha, he⟩; exact ⟨ha, by omega⟩
    · rintro ⟨ha, he⟩
      refine ⟨ha, ?_⟩
      rcases H.layer_adj ha with e | e
      · exact e
      · exact absurd e he
  rw [hU, D, card_filter_add_card_filter_not, card_neighborFinset_eq_degree]
  exact H.reg v

lemma eq_mu_of_dist {v : V} (h : G.dist μ v = 0) : v = μ := ((H.dz).mp h).symm

/-- (P): same-layer vertices with a common neighbour have exactly one common down-neighbour. -/
lemma P {u v w : V} (huv : u ≠ v) (hl : G.dist μ u = G.dist μ v)
    (hu : G.Adj u w) (hv : G.Adj v w) : (D G μ u ∩ D G μ v).card = 1 := by
  have hu0 : u ≠ μ := by
    intro e; rw [e, SimpleGraph.dist_self] at hl; exact huv (e.trans (H.eq_mu_of_dist hl.symm).symm)
  have hv0 : v ≠ μ := by
    intro e; rw [e, SimpleGraph.dist_self] at hl; exact huv ((H.eq_mu_of_dist hl).trans e.symm)
  have hnadj : ¬ G.Adj u v := by
    intro h; rcases H.layer_adj h with e | e <;> omega
  have h2 : G.dist u v = 2 := by
    have a := H.conn.one_lt_dist_of_ne_of_not_adj huv hnadj
    have b := H.tri u w v
    rw [d1 hu, d1 hv.symm] at b
    omega
  have key : I G μ u ∩ I G μ v ∩ I G u v = D G μ u ∩ D G μ v := by
    ext x
    simp only [mem_inter, mem_I, mem_D]
    constructor
    · rintro ⟨⟨h1, h2'⟩, h3⟩
      rw [h2] at h3
      have hx1 : G.dist u x ≠ 0 := by
        intro e; have := (H.dz).mp e; subst this
        rw [h2] at h2'; omega
      have hx2 : G.dist x v ≠ 0 := by
        intro e; have := (H.dz).mp e; subst this
        rw [SimpleGraph.dist_comm (u := x) (v := u), h2] at h1; omega
      have e1 : G.dist u x = 1 := by omega
      have e2 : G.dist x v = 1 := by omega
      have a1 : G.Adj u x := dist_eq_one_iff_adj.mp e1
      have a2 : G.Adj v x := dist_eq_one_iff_adj.mp (by rw [SimpleGraph.dist_comm (u := v)]; exact e2)
      rw [SimpleGraph.dist_comm (u := u)] at e1
      exact ⟨⟨a1, by omega⟩, ⟨a2, by omega⟩⟩
    · rintro ⟨⟨a1, e1⟩, ⟨a2, e2⟩⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [d1 a1.symm]; omega
      · rw [d1 a2.symm]; omega
      · rw [d1 a1, d1 a2.symm, h2]
  rw [← key]; exact H.med u v hu0 hv0 huv

lemma P_nonempty {u v w : V} (huv : u ≠ v) (hl : G.dist μ u = G.dist μ v)
    (hu : G.Adj u w) (hv : G.Adj v w) : (D G μ u ∩ D G μ v).Nonempty := by
  have := H.P huv hl hu hv
  exact card_pos.mp (by omega)

lemma D_inter_unique {u v x y : V} (huv : u ≠ v) (hl : G.dist μ u = G.dist μ v)
    (hx : x ∈ D G μ u ∩ D G μ v) (hy : y ∈ D G μ u ∩ D G μ v) : x = y := by
  have hxu := (mem_D.mp (mem_inter.mp hx).1).1
  have hxv := (mem_D.mp (mem_inter.mp hx).2).1
  have := H.P huv hl hxu hxv
  exact card_le_one.mp (by omega) x hx y hy

/-- (P'): same-layer vertices have at most one common up-neighbour. -/
lemma U_inter_unique {a b z z' : V} (hab : a ≠ b) (hl : G.dist μ a = G.dist μ b)
    (hz : z ∈ U G μ a ∩ U G μ b) (hz' : z' ∈ U G μ a ∩ U G μ b) : z = z' := by
  by_contra hne
  rw [mem_inter, mem_U, mem_U] at hz hz'
  have hl' : G.dist μ z = G.dist μ z' := by omega
  have ha : a ∈ D G μ z ∩ D G μ z' :=
    mem_inter.mpr ⟨mem_D.mpr ⟨hz.1.1.symm, hz.1.2⟩, mem_D.mpr ⟨hz'.1.1.symm, hz'.1.2⟩⟩
  have hb : b ∈ D G μ z ∩ D G μ z' :=
    mem_inter.mpr ⟨mem_D.mpr ⟨hz.2.1.symm, by omega⟩, mem_D.mpr ⟨hz'.2.1.symm, by omega⟩⟩
  exact hab (H.D_inter_unique hne hl' ha hb)

lemma same_layer_of_D {z a b : V} (ha : a ∈ D G μ z) (hb : b ∈ D G μ z) :
    G.dist μ a = G.dist μ b := by
  rw [mem_D] at ha hb; omega

lemma same_layer_of_U {y a b : V} (ha : a ∈ U G μ y) (hb : b ∈ U G μ y) :
    G.dist μ a = G.dist μ b := by
  rw [mem_U] at ha hb; omega

lemma sum_D_eq_sum_U : ∑ v, (D G μ v).card = ∑ v, (U G μ v).card := by
  have h1 : ∀ v, (D G μ v).card = ∑ w, if w ∈ D G μ v then 1 else 0 := by
    intro v; rw [← card_filter]; congr 1; ext w; simp
  have h2 : ∀ w, (U G μ w).card = ∑ v, if w ∈ D G μ v then 1 else 0 := by
    intro w; rw [← card_filter]; congr 1; ext v; simp [mem_D_iff_mem_U]
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm,
    Finset.sum_congr rfl (fun w _ => h2 w)]

lemma sum_sq_eq : ∑ v, ((D G μ v).card * (D G μ v).card - (D G μ v).card)
    = ∑ v, ((U G μ v).card * (U G μ v).card - (U G μ v).card) := by
  have hdu : ∀ v, ((D G μ v).card : ℤ) + (U G μ v).card = r := by
    intro v; exact_mod_cast H.card_D_add_U v
  have hs : (∑ v, ((D G μ v).card : ℤ)) = ∑ v, ((U G μ v).card : ℤ) := by
    exact_mod_cast H.sum_D_eq_sum_U
  have key : (∑ v, (((D G μ v).card : ℤ) * (D G μ v).card - (D G μ v).card))
      = ∑ v, (((U G μ v).card : ℤ) * (U G μ v).card - (U G μ v).card) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have : ∀ v, (((D G μ v).card : ℤ) * (D G μ v).card - (D G μ v).card)
        - (((U G μ v).card : ℤ) * (U G μ v).card - (U G μ v).card)
        = (((D G μ v).card : ℤ) - (U G μ v).card) * ((r : ℤ) - 1) := by
      intro v; linear_combination (((D G μ v).card : ℤ) - (U G μ v).card) * hdu v
    rw [Finset.sum_congr rfl (fun v _ => this v), ← Finset.sum_mul,
      Finset.sum_sub_distrib, hs, sub_self, zero_mul]
  have c1 : ∀ n : ℕ, ((n * n - n : ℕ) : ℤ) = (n : ℤ) * n - n := by
    intro n; rw [Nat.cast_sub (Nat.le_mul_self n)]; push_cast; ring
  have : ((∑ v, ((D G μ v).card * (D G μ v).card - (D G μ v).card) : ℕ) : ℤ)
      = ((∑ v, ((U G μ v).card * (U G μ v).card - (U G μ v).card) : ℕ) : ℤ) := by
    push_cast [c1]; exact key
  exact_mod_cast this

/-- Pairs with a common up-neighbour. -/
noncomputable def pairsUp (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V) : Finset (V × V) :=
  univ.biUnion (fun z => (D G μ z).offDiag)

/-- Pairs with a common down-neighbour. -/
noncomputable def pairsDn (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V) : Finset (V × V) :=
  univ.biUnion (fun y => (U G μ y).offDiag)

lemma card_pairsUp : (pairsUp G μ).card
    = ∑ v, ((D G μ v).card * (D G μ v).card - (D G μ v).card) := by
  rw [pairsUp, card_biUnion]
  · simp only [offDiag_card]
  · intro z _ z' _ hzz'
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    rw [mem_offDiag] at h h'
    have hl := H.same_layer_of_D h.1 h.2.1
    apply hzz'
    apply H.U_inter_unique h.2.2 hl
    · exact mem_inter.mpr ⟨mem_D_iff_mem_U.mp h.1, mem_D_iff_mem_U.mp h.2.1⟩
    · exact mem_inter.mpr ⟨mem_D_iff_mem_U.mp h'.1, mem_D_iff_mem_U.mp h'.2.1⟩

lemma card_pairsDn : (pairsDn G μ).card
    = ∑ v, ((U G μ v).card * (U G μ v).card - (U G μ v).card) := by
  rw [pairsDn, card_biUnion]
  · simp only [offDiag_card]
  · intro y _ y' _ hyy'
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h h'
    rw [mem_offDiag] at h h'
    have hl := H.same_layer_of_U h.1 h.2.1
    apply hyy'
    apply H.D_inter_unique h.2.2 hl
    · exact mem_inter.mpr ⟨mem_D_iff_mem_U.mpr h.1, mem_D_iff_mem_U.mpr h.2.1⟩
    · exact mem_inter.mpr ⟨mem_D_iff_mem_U.mpr h'.1, mem_D_iff_mem_U.mpr h'.2.1⟩

lemma pairsUp_sub : pairsUp G μ ⊆ pairsDn G μ := by
  intro p hp
  rw [pairsUp, mem_biUnion] at hp
  obtain ⟨z, -, hz⟩ := hp
  rw [mem_offDiag] at hz
  obtain ⟨ha, hb, hab⟩ := hz
  have hl := H.same_layer_of_D ha hb
  obtain ⟨y, hy⟩ := H.P_nonempty hab hl (mem_D.mp ha).1.symm (mem_D.mp hb).1.symm
  rw [mem_inter] at hy
  rw [pairsDn, mem_biUnion]
  exact ⟨y, mem_univ _, mem_offDiag.mpr
    ⟨mem_D_iff_mem_U.mp hy.1, mem_D_iff_mem_U.mp hy.2, hab⟩⟩

lemma pairsUp_eq : pairsUp G μ = pairsDn G μ :=
  eq_of_subset_of_card_le H.pairsUp_sub
    (by rw [H.card_pairsUp, H.card_pairsDn, H.sum_sq_eq])

/-- (E): a common down-neighbour forces a common up-neighbour. -/
lemma E {a b y : V} (hab : a ≠ b) (ha : a ∈ U G μ y) (hb : b ∈ U G μ y) :
    ∃ z, a ∈ D G μ z ∧ b ∈ D G μ z := by
  have : (a, b) ∈ pairsDn G μ := by
    rw [pairsDn, mem_biUnion]; exact ⟨y, mem_univ _, mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  rw [← H.pairsUp_eq, pairsUp, mem_biUnion] at this
  obtain ⟨z, -, hz⟩ := this
  rw [mem_offDiag] at hz
  exact ⟨z, hz.1, hz.2.1⟩

/-- (**) -/
lemma star (y : V) : ∑ z ∈ U G μ y, ((D G μ z).card - 1)
    = ∑ x ∈ D G μ y, ((U G μ x).card - 1) := by
  have eqX : (U G μ y).biUnion (fun z => (D G μ z).erase y)
      = (D G μ y).biUnion (fun x => (U G μ x).erase y) := by
    ext a
    simp only [mem_biUnion, mem_erase]
    constructor
    · rintro ⟨z, hz, hay, haz⟩
      have hyz := mem_D_iff_mem_U.mpr hz
      have hl := H.same_layer_of_D haz hyz
      obtain ⟨x, hx⟩ := H.P_nonempty hay hl (mem_D.mp haz).1.symm (mem_D.mp hyz).1.symm
      rw [mem_inter] at hx
      exact ⟨x, hx.2, hay, mem_D_iff_mem_U.mp hx.1⟩
    · rintro ⟨x, hx, hay, hax⟩
      obtain ⟨z, hz1, hz2⟩ := H.E hay hax (mem_D_iff_mem_U.mp hx)
      exact ⟨z, mem_D_iff_mem_U.mp hz2, hay, hz1⟩
  have c1 := card_biUnion (s := U G μ y) (t := fun z => (D G μ z).erase y) (by
    intro z hz z' hz' hzz'
    rw [Function.onFun, Finset.disjoint_left]
    intro a h h'
    rw [mem_erase] at h h'
    have hyz := mem_D_iff_mem_U.mpr (mem_coe.mp hz)
    have hyz' := mem_D_iff_mem_U.mpr (mem_coe.mp hz')
    have hl := H.same_layer_of_D h.2 hyz
    exact hzz' (H.U_inter_unique h.1 hl
      (mem_inter.mpr ⟨mem_D_iff_mem_U.mp h.2, mem_coe.mp hz⟩)
      (mem_inter.mpr ⟨mem_D_iff_mem_U.mp h'.2, mem_coe.mp hz'⟩)))
  have c2 := card_biUnion (s := D G μ y) (t := fun x => (U G μ x).erase y) (by
    intro x hx x' hx' hxx'
    rw [Function.onFun, Finset.disjoint_left]
    intro a h h'
    rw [mem_erase] at h h'
    have hyx := mem_D_iff_mem_U.mp (mem_coe.mp hx)
    have hl := H.same_layer_of_U h.2 hyx
    exact hxx' (H.D_inter_unique h.1 hl
      (mem_inter.mpr ⟨mem_D_iff_mem_U.mpr h.2, mem_coe.mp hx⟩)
      (mem_inter.mpr ⟨mem_D_iff_mem_U.mpr h'.2, mem_coe.mp hx'⟩)))
  rw [eqX] at c1
  rw [c1] at c2
  have e1 : ∀ z ∈ U G μ y, ((D G μ z).erase y).card = (D G μ z).card - 1 := fun z hz =>
    card_erase_of_mem (mem_D_iff_mem_U.mpr hz)
  have e2 : ∀ x ∈ D G μ y, ((U G μ x).erase y).card = (U G μ x).card - 1 := fun x hx =>
    card_erase_of_mem (mem_D_iff_mem_U.mp hx)
  rw [Finset.sum_congr rfl e1] at c2
  rw [Finset.sum_congr rfl e2] at c2
  exact c2

/-- Lemma Z: every vertex at distance `≥ 2` has at least two down-neighbours. -/
lemma lemmaZ {v : V} (hv : 2 ≤ G.dist μ v) : 2 ≤ (D G μ v).card := by
  by_contra hcon
  set S := univ.filter (fun w => 2 ≤ G.dist μ w ∧ (D G μ w).card ≤ 1) with hS
  have hvS : v ∈ S := by rw [hS, mem_filter]; exact ⟨mem_univ _, hv, by omega⟩
  obtain ⟨w, hwS, hmax⟩ := S.exists_max_image (fun w => G.dist μ w) ⟨v, hvS⟩
  rw [hS, mem_filter] at hwS
  obtain ⟨-, hw2, hw1⟩ := hwS
  have hw0 : w ≠ μ := H.ne_of_pos (by omega)
  have hdw : (D G μ w).card = 1 := by have := H.card_D_pos hw0; omega
  obtain ⟨y, hy⟩ := card_eq_one.mp hdw
  have hyD : y ∈ D G μ w := by rw [hy]; exact mem_singleton_self y
  have hy0 : y ≠ μ := H.ne_of_pos (by rw [mem_D] at hyD; omega)
  have hdy := H.card_D_pos hy0
  have huy1 : 0 < (U G μ y).card := card_pos.mpr ⟨w, mem_D_iff_mem_U.mp hyD⟩
  have huy := H.card_D_add_U y
  have huw := H.card_D_add_U w
  have hst := H.star w
  rw [hy, sum_singleton] at hst
  -- every z ∈ U w has d(z) ≥ 2 by maximality
  have hz2 : ∀ z ∈ U G μ w, 2 ≤ (D G μ z).card := by
    intro z hz
    by_contra hz'
    have hzS : z ∈ S := by
      rw [hS, mem_filter]; rw [mem_U] at hz; exact ⟨mem_univ _, by omega, by omega⟩
    have := hmax z hzS
    rw [mem_U] at hz; omega
  have hlow : ∑ z ∈ U G μ w, 1 ≤ ∑ z ∈ U G μ w, ((D G μ z).card - 1) :=
    Finset.sum_le_sum (fun z hz => by have := hz2 z hz; omega)
  rw [sum_const, smul_eq_mul, mul_one] at hlow
  omega

/-! ## Labels -/

end Hyp

/-- Atoms: the neighbours of `μ`. -/
noncomputable def A (G : SimpleGraph V) (μ : V) : Finset V := univ.filter (fun a => G.dist μ a = 1)

/-- The label of `v`: atoms on a geodesic from `μ` to `v`. -/
noncomputable def lab (G : SimpleGraph V) (μ v : V) : Finset V :=
  (A G μ).filter (fun a => 1 + G.dist a v = G.dist μ v)

lemma mem_A {a : V} : a ∈ A G μ ↔ G.dist μ a = 1 := by simp [A]

lemma mem_lab {a v : V} : a ∈ lab G μ v ↔ G.dist μ a = 1 ∧ 1 + G.dist a v = G.dist μ v := by
  simp [lab, A]

lemma lab_sub_A (v : V) : lab G μ v ⊆ A G μ := filter_subset _ _

/-- Induction hypothesis: levels `≤ i` look like the bottom of a hypercube. -/
structure Good (G : SimpleGraph V) [DecidableRel G.Adj] (μ : V) (i : ℕ) : Prop where
  card : ∀ v, G.dist μ v ≤ i → (lab G μ v).card = G.dist μ v
  deg : ∀ v, G.dist μ v ≤ i → (D G μ v).card = G.dist μ v
  inj : ∀ v w, G.dist μ v ≤ i → G.dist μ v = G.dist μ w → lab G μ v = lab G μ w → v = w
  real : ∀ S ⊆ A G μ, S.card ≤ i → ∃ v, lab G μ v = S ∧ G.dist μ v = S.card
  adj : ∀ x y, G.dist μ y ≤ i → G.dist μ x + 1 = G.dist μ y →
    lab G μ x ⊆ lab G μ y → G.Adj x y

namespace Hyp
variable (H : Hyp G μ r)
include H

lemma card_A : (A G μ).card = r := by
  have : A G μ = G.neighborFinset μ := by
    ext a; rw [mem_A, mem_neighborFinset, dist_eq_one_iff_adj]
  rw [this, card_neighborFinset_eq_degree]; exact H.reg μ

lemma lab_mu : lab G μ μ = ∅ := by
  ext a; simp [mem_lab]

lemma lab_atom {a : V} (ha : G.dist μ a = 1) : lab G μ a = {a} := by
  ext b
  rw [mem_lab, mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact (H.dz).mp (by omega)
  · rintro rfl; simp [ha]

lemma lab_D {x v : V} (hx : x ∈ D G μ v) : lab G μ x ⊆ lab G μ v := by
  intro a ha
  rw [mem_lab] at ha ⊢
  rw [mem_D] at hx
  refine ⟨ha.1, ?_⟩
  have h1 := H.tri a x v
  rw [SimpleGraph.dist_comm (u := x), d1 hx.1] at h1
  have h2 := H.lower a v
  omega

lemma lab_sub_union {v : V} (hv : 2 ≤ G.dist μ v) :
    lab G μ v ⊆ (D G μ v).biUnion (lab G μ) := by
  intro a ha
  rw [mem_lab] at ha
  have hav : a ≠ v := by
    rintro rfl; simp at ha; omega
  obtain ⟨w, hw, hd⟩ := H.step hav
  have h1 := H.lower a w
  have hwD : w ∈ D G μ v := by
    rw [mem_D]; refine ⟨hw, ?_⟩
    rcases H.layer_adj hw with e | e <;> omega
  rw [mem_biUnion]
  refine ⟨w, hwD, ?_⟩
  rw [mem_lab]; rw [mem_D] at hwD
  exact ⟨ha.1, by omega⟩

lemma good_one : Good G μ 1 := by
  have hD1 : ∀ v, G.dist μ v = 1 → D G μ v = {μ} := by
    intro v hv
    ext w; rw [mem_D, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact H.eq_mu_of_dist (by omega)
    · rintro rfl
      exact ⟨(dist_eq_one_iff_adj.mp hv).symm, by simp [hv]⟩
  have hD0 : D G μ μ = ∅ := by
    ext w; simp [mem_D]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Nat.lt_or_ge (G.dist μ v) 1 with h | h
    · have : v = μ := H.eq_mu_of_dist (by omega)
      subst this; simp [H.lab_mu]
    · rw [H.lab_atom (by omega)]; simp; omega
  · intro v hv
    rcases Nat.lt_or_ge (G.dist μ v) 1 with h | h
    · have : v = μ := H.eq_mu_of_dist (by omega)
      subst this; simp [hD0]
    · rw [hD1 v (by omega)]; simp; omega
  · intro v w hv hvw hl
    rcases Nat.lt_or_ge (G.dist μ v) 1 with h | h
    · rw [H.eq_mu_of_dist (by omega : G.dist μ v = 0),
        H.eq_mu_of_dist (by omega : G.dist μ w = 0)]
    · rw [H.lab_atom (by omega), H.lab_atom (by omega)] at hl
      exact singleton_injective hl
  · intro S hS hc
    rcases Nat.lt_or_ge S.card 1 with h | h
    · have : S = ∅ := card_eq_zero.mp (by omega)
      subst this; exact ⟨μ, H.lab_mu, by simp⟩
    · obtain ⟨a, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
      have ha := mem_A.mp (hS (mem_singleton_self a))
      exact ⟨a, H.lab_atom ha, by simp [ha]⟩
  · intro x y hy hxy _
    have : x = μ := H.eq_mu_of_dist (by omega)
    subst this
    exact dist_eq_one_iff_adj.mp (by omega)

/-- The key medico step. -/
lemma key {z q x1 x2 : V} (hq : G.dist μ q + 1 = G.dist μ z)
    (h1 : G.dist μ x1 + 2 = G.dist μ z) (h2 : G.dist μ x2 + 2 = G.dist μ z)
    (hne : x1 ≠ x2) (a1 : G.Adj x1 q) (a2 : G.Adj x2 q)
    (e1 : G.dist z x1 = 2) (e2 : G.dist z x2 = 2) : G.Adj z q := by
  have hle := H.tri z x1 q
  rw [e1, d1 a1] at hle
  have hpar := H.dist_parity z q
  have hz0 : z ≠ μ := H.ne_of_pos (by omega)
  have hq0 : q ≠ μ := H.ne_of_pos (by have := (d1 a1); have := H.layer_adj a1; omega)
  have hzq : z ≠ q := by rintro rfl; omega
  rcases (by omega : G.dist z q = 1 ∨ G.dist z q = 3) with e | e
  · exact dist_eq_one_iff_adj.mp e
  · exfalso
    have hc := H.med z q hz0 hq0 hzq
    have m : ∀ x, G.dist μ x + 2 = G.dist μ z → G.Adj x q → G.dist z x = 2 →
        x ∈ I G μ z ∩ I G μ q ∩ I G z q := by
      intro x hx ax ex
      simp only [mem_inter, mem_I]
      rw [SimpleGraph.dist_comm (u := x) (v := z), ex, d1 ax, e]
      have := H.layer_adj ax
      omega
    have := card_le_one.mp (by omega) x1 (m x1 h1 a1 e1) x2 (m x2 h2 a2 e2)
    exact hne this

section step
variable {i : ℕ} (hG : Good G μ i) (hi : 1 ≤ i)
include hG hi

lemma pairlab {z y y' : V} (hz : G.dist μ z = i + 1) (hy : y ∈ D G μ z)
    (hy' : y' ∈ D G μ z) (hne : y ≠ y') :
    ∃ x, x ∈ D G μ y ∧ x ∈ D G μ y' ∧ (lab G μ y ∪ lab G μ y').card = i + 1 := by
  have ry : G.dist μ y = i := by rw [mem_D] at hy; omega
  have ry' : G.dist μ y' = i := by rw [mem_D] at hy'; omega
  obtain ⟨x, hx⟩ := H.P_nonempty hne (by omega) (mem_D.mp hy).1.symm (mem_D.mp hy').1.symm
  rw [mem_inter] at hx
  refine ⟨x, hx.1, hx.2, ?_⟩
  have rx : G.dist μ x + 1 = i := by rw [mem_D] at hx; omega
  have cx := hG.card x (by omega)
  have cy := hG.card y (by omega)
  have cy' := hG.card y' (by omega)
  have sub : lab G μ x ⊆ lab G μ y ∩ lab G μ y' :=
    subset_inter (H.lab_D hx.1) (H.lab_D hx.2)
  have lo := card_le_card sub
  have hi' : (lab G μ y ∩ lab G μ y').card < i := by
    by_contra hc
    have e1 : lab G μ y ∩ lab G μ y' = lab G μ y :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : lab G μ y ∩ lab G μ y' = lab G μ y' :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (hG.inj y y' (by omega) (by omega) (e1.symm.trans e2))
  have := card_union_add_card_inter (lab G μ y) (lab G μ y')
  omega

lemma Qlemma {z y y' : V} (hz : G.dist μ z = i + 1) (hy : y ∈ D G μ z)
    (hy' : y' ∈ D G μ z) (hne : y ≠ y') :
    ∃ Q ⊆ D G μ z, i + 1 ≤ Q.card ∧ ∀ q ∈ Q, lab G μ q ⊆ lab G μ y ∪ lab G μ y' := by
  obtain ⟨x, hx, hx', hW⟩ := H.pairlab hG hi hz hy hy' hne
  have ry : G.dist μ y = i := by rw [mem_D] at hy; omega
  have ry' : G.dist μ y' = i := by rw [mem_D] at hy'; omega
  have rx : G.dist μ x + 1 = i := by rw [mem_D] at hx; omega
  set W := lab G μ y ∪ lab G μ y' with hWdef
  set C := lab G μ x with hC
  have cC : C.card = i - 1 := by rw [hC, hG.card x (by omega)]; omega
  have cy := hG.card y (by omega)
  have cy' := hG.card y' (by omega)
  have Cy : C ⊆ lab G μ y := H.lab_D hx
  have Cy' : C ⊆ lab G μ y' := H.lab_D hx'
  have WA : W ⊆ A G μ := union_subset (lab_sub_A y) (lab_sub_A y')
  have hq : ∀ a ∈ C, ∃ q, q ∈ D G μ z ∧ lab G μ q = W.erase a := by
    intro a ha
    have haW : a ∈ W := mem_union_left _ (Cy ha)
    obtain ⟨q, hq1, hq2⟩ := hG.real (W.erase a) ((erase_subset _ _).trans WA)
      (by rw [card_erase_of_mem haW]; omega)
    rw [card_erase_of_mem haW] at hq2
    obtain ⟨x1, hx1, rx1⟩ := hG.real ((lab G μ y).erase a)
      ((erase_subset _ _).trans (lab_sub_A y))
      (by rw [card_erase_of_mem (Cy ha)]; omega)
    obtain ⟨x2, hx2, rx2⟩ := hG.real ((lab G μ y').erase a)
      ((erase_subset _ _).trans (lab_sub_A y'))
      (by rw [card_erase_of_mem (Cy' ha)]; omega)
    rw [card_erase_of_mem (Cy ha)] at rx1
    rw [card_erase_of_mem (Cy' ha)] at rx2
    have a1 : G.Adj x1 q := hG.adj x1 q (by omega) (by omega)
      (by rw [hx1, hq1]; exact erase_subset_erase a subset_union_left)
    have a2 : G.Adj x2 q := hG.adj x2 q (by omega) (by omega)
      (by rw [hx2, hq1]; exact erase_subset_erase a subset_union_right)
    have b1 : G.Adj x1 y := hG.adj x1 y (by omega) (by omega)
      (by rw [hx1]; exact erase_subset _ _)
    have b2 : G.Adj x2 y' := hG.adj x2 y' (by omega) (by omega)
      (by rw [hx2]; exact erase_subset _ _)
    have dz1 : G.dist z x1 = 2 := by
      have t := H.tri z y x1
      rw [d1 (mem_D.mp hy).1, d1 b1.symm] at t
      have l := H.lower x1 z
      rw [SimpleGraph.dist_comm (u := x1)] at l
      omega
    have dz2 : G.dist z x2 = 2 := by
      have t := H.tri z y' x2
      rw [d1 (mem_D.mp hy').1, d1 b2.symm] at t
      have l := H.lower x2 z
      rw [SimpleGraph.dist_comm (u := x2)] at l
      omega
    have hne12 : x1 ≠ x2 := by
      rintro rfl
      apply hne
      apply hG.inj y y' (by omega) (by omega)
      rw [← insert_erase (Cy ha), ← insert_erase (Cy' ha), ← hx1, ← hx2]
    have := H.key (by omega) (by omega) (by omega) hne12 a1 a2 dz1 dz2
    exact ⟨q, mem_D.mpr ⟨this, by omega⟩, hq1⟩
  choose! qf hqf using hq
  refine ⟨insert y (insert y' (C.image qf)), ?_, ?_, ?_⟩
  · intro q hq
    rw [mem_insert, mem_insert, mem_image] at hq
    rcases hq with rfl | rfl | ⟨a, ha, rfl⟩
    · exact hy
    · exact hy'
    · exact (hqf a ha).1
  · have inj : Set.InjOn qf C := by
      intro a ha a' ha' h
      have e := (hqf a ha).2.symm.trans (h ▸ (hqf a' ha').2)
      by_contra hne'
      have : a' ∈ W.erase a := mem_erase.mpr ⟨Ne.symm hne', mem_union_left _ (Cy ha')⟩
      rw [e] at this
      simp at this
    have ny : y ∉ C.image qf := by
      rw [mem_image]; rintro ⟨a, ha, he⟩
      have := (hqf a ha).2; rw [he] at this
      have h2 : a ∈ lab G μ y := Cy ha
      rw [this] at h2; simp at h2
    have ny' : y' ∉ insert y (C.image qf) := by
      rw [mem_insert, mem_image]; rintro (h | ⟨a, ha, he⟩)
      · exact hne h.symm
      · have := (hqf a ha).2; rw [he] at this
        have h2 : a ∈ lab G μ y' := Cy' ha
        rw [this] at h2; simp at h2
    rw [insert_comm, card_insert_of_notMem ny', card_insert_of_notMem ny,
      card_image_of_injOn inj]
    omega
  · intro q hq
    rw [mem_insert, mem_insert, mem_image] at hq
    rcases hq with rfl | rfl | ⟨a, ha, rfl⟩
    · exact subset_union_left
    · exact subset_union_right
    · rw [(hqf a ha).2]; exact erase_subset _ _

lemma two_down {z : V} (hz : G.dist μ z = i + 1) :
    ∃ y y', y ∈ D G μ z ∧ y' ∈ D G μ z ∧ y ≠ y' := by
  have := H.lemmaZ (v := z) (by omega)
  obtain ⟨y, hy, y', hy', hne⟩ := one_lt_card.mp (by omega : 1 < (D G μ z).card)
  exact ⟨y, y', hy, hy', hne⟩

lemma dlow {z : V} (hz : G.dist μ z = i + 1) : i + 1 ≤ (D G μ z).card := by
  obtain ⟨y, y', hy, hy', hne⟩ := H.two_down hG hi hz
  obtain ⟨Q, hQ, hc, -⟩ := H.Qlemma hG hi hz hy hy' hne
  exact hc.trans (card_le_card hQ)

lemma dexact {z : V} (hz : G.dist μ z = i + 1) : (D G μ z).card = i + 1 := by
  obtain ⟨y, hy⟩ := H.exists_D (v := z) (H.ne_of_pos (by omega))
  have ry : G.dist μ y = i := by rw [mem_D] at hy; omega
  have dy := hG.deg y (by omega)
  have duy := H.card_D_add_U y
  have hst := H.star y
  have rhs : ∑ x ∈ D G μ y, ((U G μ x).card - 1) = ∑ x ∈ D G μ y, (r - i) := by
    apply Finset.sum_congr rfl
    intro x hx
    have rx : G.dist μ x + 1 = i := by rw [mem_D] at hx; omega
    have := hG.deg x (by omega)
    have := H.card_D_add_U x
    omega
  rw [rhs, sum_const, smul_eq_mul] at hst
  have lb : ∀ z' ∈ U G μ y, i ≤ (D G μ z').card - 1 := by
    intro z' hz'
    have : G.dist μ z' = i + 1 := by rw [mem_U] at hz'; omega
    have := H.dlow hG hi this
    omega
  have hsum : ∑ z' ∈ U G μ y, i = ∑ z' ∈ U G μ y, ((D G μ z').card - 1) := by
    rw [hst, sum_const, smul_eq_mul]
    have : (U G μ y).card = r - i := by omega
    rw [this, dy, ry, mul_comm]
  have := (Finset.sum_eq_sum_iff_of_le lb).mp hsum z (mem_D_iff_mem_U.mp hy)
  have := H.dlow hG hi hz
  omega

lemma labz {z : V} (hz : G.dist μ z = i + 1) : (lab G μ z).card = i + 1 := by
  obtain ⟨y, y', hy, hy', hne⟩ := H.two_down hG hi hz
  obtain ⟨Q, hQ, hc, hl⟩ := H.Qlemma hG hi hz hy hy' hne
  obtain ⟨-, -, -, hW⟩ := H.pairlab hG hi hz hy hy' hne
  have hQe : Q = D G μ z := eq_of_subset_of_card_le hQ (by rw [H.dexact hG hi hz]; exact hc)
  have : lab G μ z = lab G μ y ∪ lab G μ y' := by
    apply Subset.antisymm
    · intro a ha
      have := H.lab_sub_union (v := z) (by omega) ha
      rw [mem_biUnion] at this
      obtain ⟨q, hq, haq⟩ := this
      rw [← hQe] at hq
      exact hl q hq haq
    · exact union_subset (H.lab_D hy) (H.lab_D hy')
  rw [this, hW]

lemma adjup {z y0 : V} (hz : G.dist μ z = i + 1) (hy0 : G.dist μ y0 = i)
    (hs : lab G μ y0 ⊆ lab G μ z) : y0 ∈ D G μ z := by
  have sub : (D G μ z).image (lab G μ) ⊆ (lab G μ z).powersetCard i := by
    intro s hs'
    rw [mem_image] at hs'
    obtain ⟨y, hy, rfl⟩ := hs'
    rw [mem_powersetCard]
    have ry : G.dist μ y = i := by rw [mem_D] at hy; omega
    exact ⟨H.lab_D hy, by rw [hG.card y (by omega), ry]⟩
  have injo : Set.InjOn (lab G μ) (D G μ z) := by
    intro y hy y' hy' h
    rw [mem_coe] at hy hy'
    have ry : G.dist μ y = i := by rw [mem_D] at hy; omega
    have ry' : G.dist μ y' = i := by rw [mem_D] at hy'; omega
    exact hG.inj y y' (by omega) (by omega) h
  have ceq : (D G μ z).image (lab G μ) = (lab G μ z).powersetCard i := by
    apply eq_of_subset_of_card_le sub
    rw [card_powersetCard, H.labz hG hi hz, Nat.choose_succ_self_right,
      card_image_of_injOn injo, H.dexact hG hi hz]
  have : lab G μ y0 ∈ (lab G μ z).powersetCard i := by
    rw [mem_powersetCard]; exact ⟨hs, by rw [hG.card y0 (by omega), hy0]⟩
  rw [← ceq, mem_image] at this
  obtain ⟨y, hy, he⟩ := this
  have ry : G.dist μ y = i := by rw [mem_D] at hy; omega
  rw [← hG.inj y y0 (by omega) (by omega) he]; exact hy

lemma injup {z z' : V} (hz : G.dist μ z = i + 1) (hz' : G.dist μ z' = i + 1)
    (h : lab G μ z = lab G μ z') : z = z' := by
  obtain ⟨y1, y2, h1, h2, hne⟩ := H.two_down hG hi hz
  have r1 : G.dist μ y1 = i := by rw [mem_D] at h1; omega
  have r2 : G.dist μ y2 = i := by rw [mem_D] at h2; omega
  have h1' := H.adjup hG hi hz' r1 (h ▸ H.lab_D h1)
  have h2' := H.adjup hG hi hz' r2 (h ▸ H.lab_D h2)
  exact H.U_inter_unique hne (by omega)
    (mem_inter.mpr ⟨mem_D_iff_mem_U.mp h1, mem_D_iff_mem_U.mp h2⟩)
    (mem_inter.mpr ⟨mem_D_iff_mem_U.mp h1', mem_D_iff_mem_U.mp h2'⟩)

lemma realup {S : Finset V} (hS : S ⊆ A G μ) (hc : S.card = i + 1) :
    ∃ z, lab G μ z = S ∧ G.dist μ z = i + 1 := by
  obtain ⟨c, hcS⟩ := card_pos.mp (by omega : 0 < S.card)
  set T := S.erase c with hT
  have cT : T.card = i := by rw [hT, card_erase_of_mem hcS]; omega
  have TA : T ⊆ A G μ := (erase_subset _ _).trans hS
  obtain ⟨y, hy, ry⟩ := hG.real T TA (by omega)
  rw [cT] at ry
  have dy := hG.deg y (by omega)
  have duy := H.card_D_add_U y
  set Fam := (A G μ \ T).image (fun e => insert e T) with hFam
  have cA := H.card_A
  have cFam : Fam.card = r - i := by
    rw [hFam, card_image_of_injOn]
    · have := card_sdiff_add_card_eq_card TA; omega
    · intro e he e' he' h
      simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at he he'
      have h0 : insert e T = insert e' T := h
      have : e ∈ insert e' T := by rw [← h0]; exact mem_insert_self e T
      rw [mem_insert] at this
      rcases this with h' | h'
      · exact h'
      · exact absurd h' he.2
  have sub : (U G μ y).image (lab G μ) ⊆ Fam := by
    intro s hs'
    rw [mem_image] at hs'
    obtain ⟨z, hz, rfl⟩ := hs'
    have rz : G.dist μ z = i + 1 := by rw [mem_U] at hz; omega
    have Tz : T ⊆ lab G μ z := hy ▸ H.lab_D (mem_D_iff_mem_U.mpr hz)
    have cz := H.labz hG hi rz
    obtain ⟨e, he, heT⟩ := exists_of_ssubset (ssubset_of_subset_of_ne Tz
      (by intro h; rw [← h] at cz; omega))
    rw [hFam, mem_image]
    refine ⟨e, mem_sdiff.mpr ⟨lab_sub_A z he, heT⟩, ?_⟩
    apply eq_of_subset_of_card_le (insert_subset he Tz)
    rw [card_insert_of_notMem heT]; omega
  have injo : Set.InjOn (lab G μ) (U G μ y) := by
    intro z hz z' hz' h
    rw [mem_coe] at hz hz'
    have rz : G.dist μ z = i + 1 := by rw [mem_U] at hz; omega
    have rz' : G.dist μ z' = i + 1 := by rw [mem_U] at hz'; omega
    exact H.injup hG hi rz rz' h
  have ceq : (U G μ y).image (lab G μ) = Fam := by
    apply eq_of_subset_of_card_le sub
    rw [cFam, card_image_of_injOn injo]; omega
  have : S ∈ Fam := by
    rw [hFam, mem_image]
    refine ⟨c, mem_sdiff.mpr ⟨hS hcS, by simp [hT]⟩, ?_⟩
    rw [hT, insert_erase hcS]
  rw [← ceq, mem_image] at this
  obtain ⟨z, hz, hzS⟩ := this
  exact ⟨z, hzS, by rw [mem_U] at hz; omega⟩

lemma good_succ : Good G μ (i + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases Nat.lt_or_ge i (G.dist μ v) with h | h
    · rw [H.labz hG hi (by omega : G.dist μ v = i + 1)]; omega
    · exact hG.card v h
  · intro v hv
    rcases Nat.lt_or_ge i (G.dist μ v) with h | h
    · rw [H.dexact hG hi (by omega : G.dist μ v = i + 1)]; omega
    · exact hG.deg v h
  · intro v w hv hvw hl
    rcases Nat.lt_or_ge i (G.dist μ v) with h | h
    · exact H.injup hG hi (by omega) (by omega) hl
    · exact hG.inj v w h hvw hl
  · intro S hS hc
    rcases Nat.lt_or_ge i S.card with h | h
    · obtain ⟨z, hz, rz⟩ := H.realup hG hi hS (by omega)
      exact ⟨z, hz, by omega⟩
    · exact hG.real S hS h
  · intro x y hy hxy hs
    rcases Nat.lt_or_ge i (G.dist μ y) with h | h
    · exact (mem_D.mp (H.adjup hG hi (by omega) (by omega) hs)).1.symm
    · exact hG.adj x y h hxy hs

end step

lemma good_all (n : ℕ) : Good G μ (n + 1) := by
  induction n with
  | zero => exact H.good_one
  | succ n ih => exact H.good_succ ih (by omega)

lemma good_of (v : V) : Good G μ (G.dist μ v + 1) := H.good_all _

lemma card_lab (v : V) : (lab G μ v).card = G.dist μ v :=
  (H.good_of v).card v (by omega)

lemma lab_inj {v w : V} (h : lab G μ v = lab G μ w) : v = w := by
  have : G.dist μ v = G.dist μ w := by rw [← H.card_lab v, ← H.card_lab w, h]
  exact (H.good_of v).inj v w (by omega) this h

lemma lab_surj {S : Finset V} (hS : S ⊆ A G μ) : ∃ v, lab G μ v = S := by
  obtain ⟨v, hv, -⟩ := (H.good_all S.card).real S hS (by omega)
  exact ⟨v, hv⟩

lemma adj_iff {u v : V} : G.Adj u v ↔ (symmDiff (lab G μ u) (lab G μ v)).card = 1 := by
  constructor
  · intro h
    rcases H.layer_adj h with e | e
    · have hs := H.lab_D (mem_D.mpr ⟨h.symm, e⟩)
      rw [symmDiff_of_le hs]
      have := card_sdiff_add_card_eq_card hs
      rw [H.card_lab, H.card_lab] at this; omega
    · have hs := H.lab_D (mem_D.mpr ⟨h, e⟩)
      rw [symmDiff_of_ge hs]
      have := card_sdiff_add_card_eq_card hs
      rw [H.card_lab, H.card_lab] at this; omega
  · intro h
    obtain ⟨a, ha⟩ := card_eq_one.mp h
    have ha' : a ∈ symmDiff (lab G μ u) (lab G μ v) := by rw [ha]; exact mem_singleton_self a
    rw [mem_symmDiff] at ha'
    rcases ha' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- lab v ⊆ lab u
      have hs : lab G μ v ⊆ lab G μ u := by
        intro x hx
        by_contra hxu
        have : x ∈ symmDiff (lab G μ u) (lab G μ v) := mem_symmDiff.mpr (Or.inr ⟨hx, hxu⟩)
        rw [ha, mem_singleton] at this
        exact h2 (this ▸ hx)
      rw [symmDiff_of_ge hs] at h
      have := card_sdiff_add_card_eq_card hs
      rw [H.card_lab, H.card_lab] at this
      exact ((H.good_of u).adj v u (by omega) (by omega) hs).symm
    · have hs : lab G μ u ⊆ lab G μ v := by
        intro x hx
        by_contra hxv
        have : x ∈ symmDiff (lab G μ u) (lab G μ v) := mem_symmDiff.mpr (Or.inl ⟨hx, hxv⟩)
        rw [ha, mem_singleton] at this
        exact h2 (this ▸ hx)
      rw [symmDiff_of_le hs] at h
      have := card_sdiff_add_card_eq_card hs
      rw [H.card_lab, H.card_lab] at this
      exact (H.good_of v).adj u v (by omega) (by omega) hs

end Hyp

/-- Relabel a hypercube along an equivalence. -/
def cubeCongr {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    cube α ≃g cube β where
  toEquiv := e.finsetCongr
  map_rel_iff' {s t} := by
    show (symmDiff (s.map e.toEmbedding) (t.map e.toEmbedding)).card = 1 ↔
      (symmDiff s t).card = 1
    rw [map_eq_image, map_eq_image, ← image_symmDiff (f := ⇑e.toEmbedding) s t e.toEmbedding.injective,
      card_image_of_injective _ e.toEmbedding.injective]

/-- **Main theorem.** A finite connected `r`-regular graph with a medico vertex is
isomorphic to the hypercube `Q_r`. -/
theorem main (H : Hyp G μ r) : Nonempty (G ≃g cube (Fin r)) := by
  let A' := {a : V // a ∈ A G μ}
  let F : V → Finset A' := fun v => univ.filter (fun a : A' => (a : V) ∈ lab G μ v)
  have lift : ∀ s : Finset V, s ⊆ A G μ →
      (univ.filter (fun a : A' => (a : V) ∈ s)).card = s.card := by
    intro s hs
    rw [← card_map (Function.Embedding.subtype _)]
    congr 1
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, hs hx⟩, hx, rfl⟩
  have Fbij : Function.Bijective F := by
    constructor
    · intro u v h
      apply H.lab_inj
      ext x
      constructor
      · intro hx
        have : (⟨x, lab_sub_A u hx⟩ : A') ∈ F v := h ▸ (by simp [F, hx])
        simpa [F] using this
      · intro hx
        have : (⟨x, lab_sub_A v hx⟩ : A') ∈ F u := h.symm ▸ (by simp [F, hx])
        simpa [F] using this
    · intro S
      obtain ⟨v, hv⟩ := H.lab_surj (S := S.map (Function.Embedding.subtype _)) (by
        intro x hx; simp only [mem_map, Function.Embedding.coe_subtype] at hx
        obtain ⟨a, -, rfl⟩ := hx; exact a.2)
      refine ⟨v, ?_⟩
      ext a
      simp [F, hv]
  let e : V ≃ Finset A' := Equiv.ofBijective F Fbij
  have iso : G ≃g cube A' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        show (symmDiff (F u) (F v)).card = 1 ↔ G.Adj u v
        have : symmDiff (F u) (F v) =
            univ.filter (fun a : A' => (a : V) ∈ symmDiff (lab G μ u) (lab G μ v)) := by
          ext a; simp [F, mem_symmDiff]
        rw [this, lift _ ((symmDiff_le_sup).trans (union_subset (lab_sub_A u) (lab_sub_A v))),
          H.adj_iff] }
  have hcard : Fintype.card A' = r := by
    rw [Fintype.card_coe]; exact H.card_A
  exact ⟨iso.trans (cubeCongr (Fintype.equivFinOfCardEq hcard))⟩

end KMed

#print axioms KMed.main
