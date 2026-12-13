import MathProofs.Sheehan.EightCutRectangles
import MathProofs.Sheehan.EightCutShort

/-!
# A cyclic frame for the short shore of an eight-cut

Number the vertices in blue cyclic order. The red edges now form a subset
of the diagonals of the polygon. The frame keeps the original labelled
edges, including the distinguished four-path cover.
-/

namespace Sheehan.EightCutCensus

open Finset Multigraph EightCutRectangles EightCutParity
open scoped Classical

abbrev Edge := Nat × Nat

def chord (n : Nat) (e : Edge) : Bool :=
  decide (e.1 + 1 < e.2 ∧ e.2 < n ∧ (e.1 ≠ 0 ∨ e.2 + 1 < n))

def chords (n : Nat) : List Edge :=
  ((List.range n).flatMap fun a => (List.range n).map fun b => (a,b)).filter (chord n)

def rim (n a b : Nat) : Bool := (a+1)%n == b || (b+1)%n == a

def ordered (n : Nat) (e : Edge) : Bool := decide (e.1 < e.2 ∧ e.2 < n)

def simple (n : Nat) (F : List Edge) : Bool := F.all (ordered n) && decide F.Nodup

def degree (F : List Edge) (x : Nat) : Nat :=
  F.countP fun e => x == e.1 || x == e.2

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Multigraph V E} {S : Finset E} {n : Nat} {F : List Edge} {v : Nat → V}

def edgeAt (v : Nat → V) (e : Edge) : Sym2 V := s(v e.1, v e.2)

structure Frame (G : Multigraph V E) (S : Finset E) (n : Nat) (v : Nat → V) : Prop where
  inj : ∀ {i j}, i < n → j < n → v i = v j → i = j
  onto : ∀ x, ∃ i < n, v i = x
  blue : ∀ {i j}, i < n → j < n → rim n i j = true → (G.toSimpleGraph Sᶜ).Adj (v i) (v j)

def Represents (G : Multigraph V E) (S : Finset E) (v : Nat → V) (F : List Edge) : Prop :=
  (F.map (edgeAt v)).toFinset = S.image G.ends

omit [Fintype V] [DecidableEq V] in
lemma Frame.nodup (h : Frame G S n v) (hf : simple n F = true) :
    (F.map (edgeAt v)).Nodup := by
  simp only [simple, Bool.and_eq_true, List.all_eq_true, ordered, decide_eq_true_eq] at hf
  apply hf.2.map_on
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨h1,h2⟩ := hf.1 _ hab
  obtain ⟨h3,h4⟩ := hf.1 _ hcd
  change a < b at h1
  change b < n at h2
  change c < d at h3
  change d < n at h4
  rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact Prod.ext (h.inj (h1.trans h2) (h3.trans h4) ha) (h.inj h2 h4 hb)
  · have := h.inj (h1.trans h2) h4 ha
    have := h.inj h2 (h3.trans h4) hb
    omega

omit [Fintype V] in
lemma Frame.degree_eq (h : Frame G S n v) (hi : Function.Injective G.ends)
    {T : Finset E} (ht : Represents G T v F) (hf : simple n F = true) {x : Nat} (hx : x < n) :
    G.deg T (v x) = degree F x := by
  let p : Sym2 V → Bool := fun e => decide (v x ∈ e)
  have ha := List.toFinset_card_of_nodup ((h.nodup hf).filter p)
  rw [List.toFinset_filter, show (F.map (edgeAt v)).toFinset = _ from ht,
    filter_image, card_image_of_injective _ hi, ← List.countP_eq_length_filter,
    List.countP_map] at ha
  simp only [p, decide_eq_true_eq] at ha
  refine ha.trans (List.countP_congr ?_)
  intro e he
  obtain ⟨hab,hb⟩ := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).1 e he)
  have eq (y : Nat) (hy : y < n) : v x = v y ↔ x = y :=
    ⟨h.inj hx hy, fun h' => congrArg v h'⟩
  simp only [Function.comp_apply, decide_eq_true_eq, edgeAt, Sym2.mem_iff, Bool.or_eq_true, beq_iff_eq]
  rw [eq _ (hab.trans hb), eq _ hb]

omit [Fintype V] [DecidableEq E] [Fintype E] in
lemma Represents.adj (ht : Represents G S v F) {a b : Nat}
    (he : (a,b) ∈ F ∨ (b,a) ∈ F) : (G.toSimpleGraph S).Adj (v a) (v b) := by
  have hm : s(v a, v b) ∈ (F.map (edgeAt v)).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    rcases he with he | he
    · exact ⟨_, he, rfl⟩
    · exact ⟨_, he, Sym2.eq_swap⟩
  rw [show (F.map (edgeAt v)).toFinset = _ from ht] at hm
  exact mem_image.mp hm

omit [Fintype V] [DecidableEq E] [Fintype E] in
lemma Represents.exists_edge (ht : Represents G S v F) {e : E} (he : e ∈ S) :
    ∃ t ∈ F, edgeAt v t = G.ends e := by
  have hm := mem_image_of_mem G.ends he
  rw [← show (F.map (edgeAt v)).toFinset = _ from ht, List.mem_toFinset, List.mem_map] at hm
  exact hm

omit [Fintype V] [Fintype E] [DecidableEq E] in
lemma represents_of_edges (hi : Function.Injective G.ends)
    (ha : ∀ t ∈ F, ∃ e, G.ends e = edgeAt v t) :
    ∃ T, Represents G T v F := by
  let A := (F.map (edgeAt v)).toFinset
  refine ⟨A.preimage G.ends hi.injOn, ?_⟩
  unfold Represents
  ext z
  rw [mem_image]
  constructor
  · intro hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨e, he⟩ := ha t ht
    exact ⟨e, mem_preimage.mpr (by rwa [he]), he⟩
  · rintro ⟨e, he, rfl⟩
    exact mem_preimage.mp he

private lemma blue_order (hi : Function.Injective G.ends) (hG : G.IsHamiltonCycle Sᶜ) :
    ∃ _ : NeZero (Fintype.card V), ∃ c : Fin (Fintype.card V) ≃ V,
      Sᶜ.image G.ends = cycleEdges c := by
  let H := G.toSimpleGraph Sᶜ
  have hR : IsHamiltonCycleEdges H (Sᶜ.image G.ends) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ a b => exact mem_image.mp he
    · have hgraph : SimpleGraph.fromEdgeSet (↑(Sᶜ.image G.ends) : Set (Sym2 V)) = H := by
        ext x y
        rw [SimpleGraph.fromEdgeSet_adj]
        exact ⟨fun h => mem_image.mp h.1, fun h => ⟨mem_image.mpr h, h.ne⟩⟩
      rw [hgraph]
      exact hG.1
    · intro x
      rw [filter_image, card_image_of_injective _ hi]
      exact hG.2 x
  obtain ⟨_, h, c, hc⟩ := exists_cycleOrder_of_isHamiltonCycleEdges H hR
  exact ⟨h,c,hc⟩

private lemma make_frame (hi : Function.Injective G.ends) (hG : G.IsHamiltonCycle Sᶜ)
    (hn : Fintype.card V = n) : ∃ v : Nat → V, Frame G S n v := by
  subst n
  obtain ⟨hz,c,hc⟩ := blue_order hi hG
  let n := Fintype.card V
  let v (i : Nat) := c (Fin.ofNat n i)
  have val {i : Nat} (h : i < n) : (Fin.ofNat n i).val = i := Nat.mod_eq_of_lt h
  have edge {i j : Nat} (h : (i+1)%n = j) : (G.toSimpleGraph Sᶜ).Adj (v i) (v j) := by
    have eq : Fin.ofNat n i + 1 = Fin.ofNat n j := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, Fin.val_one']
      rw [← Nat.add_mod, h, Nat.mod_eq_of_lt (h ▸ Nat.mod_lt _ (NeZero.pos n))]
    apply mem_image.mp
    rw [hc]
    exact mem_image.mpr ⟨Fin.ofNat n i, mem_univ _, by simp only [redEdge, eq]; rfl⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j hi' hj he
    exact (val hi').symm.trans ((congrArg Fin.val (c.injective he)).trans (val hj))
  · intro x
    exact ⟨(c.symm x).val, (c.symm x).isLt,
      (congrArg c (Fin.ext (val (c.symm x).isLt))).trans (c.apply_symm_apply x)⟩
  · intro i j _ _ h
    simp only [rim, Bool.or_eq_true, beq_iff_eq] at h
    exact h.elim (fun he => edge he) (fun he => (edge he).symm)

omit [Fintype V] [DecidableEq V] in
private lemma edge_chord (h : Frame G S n v) (hi : Function.Injective G.ends)
    {e : E} (he : e ∈ S) : ∃ t ∈ chords n, edgeAt v t = G.ends e := by
  obtain ⟨x,y,hxy,heq⟩ := G.exists_ends_pair e
  obtain ⟨a,ha,rfl⟩ := h.onto x
  obtain ⟨b,hb,rfl⟩ := h.onto y
  have aux (i j : Nat) (hi' : i < n) (hj : j < n) (hij : i < j)
      (hed : G.ends e = s(v i,v j)) : ∃ t ∈ chords n, edgeAt v t = G.ends e := by
    have hno (hr : rim n i j = true) : False := by
      obtain ⟨f, hf, hfe⟩ := h.blue hi' hj hr
      exact mem_compl.mp hf (hi (hfe.trans hed.symm) ▸ he)
    have gap : i+1 < j := by
      by_contra! hgap
      exact hno (by simp [rim,Nat.mod_eq_of_lt hj,show i+1=j by omega])
    have endgap : i ≠ 0 ∨ j+1 < n := by
      by_contra! hx
      exact hno (by simp [rim,show j+1=n by omega,hx.1])
    refine ⟨(i,j), List.mem_filter.mpr ⟨?_, decide_eq_true ⟨gap,hj,endgap⟩⟩, hed.symm⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi',List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  rcases lt_trichotomy a b with hlt | heq' | hlt
  · exact aux a b ha hb hlt heq
  · exact (hxy (congrArg v heq')).elim
  · exact aux b a hb ha hlt (heq.trans Sym2.eq_swap)

/-- All short shores occur in the finite sublist search. -/
theorem enumerate_frame (hi : Function.Injective G.ends) (hG : G.IsHamiltonCycle Sᶜ)
    (hn : Fintype.card V = n) (hs : S.card + 4 = n) :
    ∃ v F, Frame G S n v ∧ Represents G S v F ∧ F.Sublist (chords n) ∧ F.length = n-4 := by
  obtain ⟨v, h⟩ := make_frame hi hG hn
  let F := ((chords n).filter fun t => decide (edgeAt v t ∈ S.image G.ends)).dedup
  have hsub : F.Sublist (chords n) := (List.dedup_sublist _).trans List.filter_sublist
  have ht : Represents G S v F := by
    ext z
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp he)).2
    · intro hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      obtain ⟨t, ht, heq⟩ := edge_chord h hi he
      exact ⟨t, List.mem_dedup.mpr (List.mem_filter.mpr ⟨ht,decide_eq_true (heq.symm ▸ hz : edgeAt v t ∈ S.image G.ends)⟩), heq⟩
  have hf : simple n F = true := by
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, decide_eq_true (List.nodup_dedup _)⟩
    intro e he
    have hc := of_decide_eq_true (List.mem_filter.mp (hsub.subset he)).2
    exact decide_eq_true ⟨Nat.lt_of_succ_lt hc.1,hc.2.1⟩
  have hlen := List.toFinset_card_of_nodup (h.nodup hf)
  rw [show (F.map (edgeAt v)).toFinset = _ from ht, card_image_of_injective _ hi, List.length_map] at hlen
  exact ⟨v,F,h,ht,hsub,by omega⟩

end Sheehan.EightCutCensus
