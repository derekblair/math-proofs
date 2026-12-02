import Mathproofs.Combinatorics.TournamentSignedWingAssembly
import Mathproofs.Combinatorics.TournamentDiameterFourMidpoint
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-! Label-preserving radius-two tree decomposition and wing encoding. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.SignedWing (WingVertex WingArc)
open SimpleGraph

variable {V : Type*} [DecidableEq V]

private theorem no_path_shortcut {G : SimpleGraph V} (T : G.IsTree) {u v : V}
    (p : G.Walk u v) (path : p.IsPath) (len : 2 ≤ p.length) : ¬G.Adj u v := by
  intro he
  let q : G.Walk u v := .cons he .nil
  have qp : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    change [u,v].Nodup
    have hn : u ≠ v := he.ne
    simp [hn]
  obtain ⟨w,_,uniq⟩ := T.existsUnique_path u v
  have eq : p = q := (uniq p path).trans (uniq q qp).symm
  rw [eq] at len
  change 2 ≤ 1 at len
  omega

private theorem radius_cover {G : SimpleGraph V} (T : G.IsTree) (c : V)
    (h : ∀ v, G.dist c v ≤ 2) (v : V) :
    v = c ∨ G.Adj c v ∨ ∃ p, G.Adj c p ∧ G.Adj p v := by
  obtain ⟨p,hp⟩ := ((SimpleGraph.isTree_iff G).mp T).1.exists_walk_length_eq_dist c v
  have hl : p.length ≤ 2 := hp.trans_le (h v)
  cases p with
  | nil => exact Or.inl rfl
  | cons e p =>
    cases p with
    | nil => exact Or.inr (Or.inl e)
    | cons f p =>
      cases p with
      | nil => exact Or.inr (Or.inr ⟨_,e,f⟩)
      | cons g p => simp at hl <;> omega

private def IsRootCore (G : SimpleGraph V) (c v : V) : Prop :=
  v = c ∨ (G.Adj c v ∧ ∃ w, w ≠ c ∧ ¬G.Adj c w ∧ G.Adj v w)

private theorem root_core_neighbors {G : SimpleGraph V} {c v : V}
    (h : IsRootCore G c v) (hvc : v ≠ c) : G.Adj c v := by
  change v = c ∨ (G.Adj c v ∧ ∃ w, w ≠ c ∧ ¬G.Adj c w ∧ G.Adj v w) at h
  exact (h.resolve_left hvc).1

private theorem not_core_neighbor_unique {G : SimpleGraph V} (T : G.IsTree) (c u : V)
    (radius : ∀ v, G.dist c v ≤ 2) (notCore : ¬IsRootCore G c u) :
    ∃ p, IsRootCore G c p ∧ G.Adj u p ∧ (∀ w, G.Adj u w → w = p) := by
  have huc : u ≠ c := fun h => notCore (Or.inl h)
  by_cases hu : G.Adj c u
  · refine ⟨c,Or.inl rfl,hu.symm,?_⟩
    intro w how
    by_contra hwc
    by_cases hw : G.Adj c w
    · let p : G.Walk u w := .cons hu.symm (.cons hw .nil)
      have hn : p.IsPath := by
        apply SimpleGraph.Walk.IsPath.mk'
        change [u,c,w].Nodup
        have huw : u ≠ w := how.ne
        simp [huc,huw,Ne.symm hwc]
      exact no_path_shortcut T p hn (by change 2 ≤ 2; decide) how
    · exact notCore (Or.inr ⟨hu,w,hwc,hw,how⟩)
  · obtain ⟨p,hcp,hpu⟩ := ((radius_cover T c radius u).resolve_left huc).resolve_left hu
    have hpC : IsRootCore G c p := Or.inr ⟨hcp,u,huc,hu,hpu⟩
    refine ⟨p,hpC,hpu.symm,?_⟩
    intro w huw
    have hwc : w ≠ c := fun e => hu (e ▸ huw.symm)
    by_cases hw : G.Adj c w
    · let X : G.Walk c u := .cons hcp (.cons hpu .nil)
      let Y : G.Walk c u := .cons hw (.cons huw.symm .nil)
      have hx : X.IsPath := by
        apply SimpleGraph.Walk.IsPath.mk'
        change [c,p,u].Nodup
        have hp : c ≠ p := hcp.ne
        have hpu' : p ≠ u := hpu.ne
        simp [hp,Ne.symm huc,hpu']
      have hy : Y.IsPath := by
        apply SimpleGraph.Walk.IsPath.mk'
        change [c,w,u].Nodup
        have hwu : w ≠ u := huw.ne.symm
        simp [Ne.symm hwc,Ne.symm huc,hwu]
      obtain ⟨q,_,uniq⟩ := T.existsUnique_path c u
      have eq : X = Y := (uniq X hx).trans (uniq Y hy).symm
      have he := congrArg (fun q : G.Walk c u => q.support[1]?) eq
      change some p = some w at he
      exact (Option.some.inj he).symm
    · obtain ⟨q,hcq,hqw⟩ := ((radius_cover T c radius w).resolve_left hwc).resolve_left hw
      have huw' : u ≠ w := huw.ne
      have hpu' : p ≠ u := hpu.ne
      have hpc : p ≠ c := hcp.ne.symm
      have hqc : q ≠ c := hcq.ne.symm
      have hup : u ≠ p := hpu'.symm
      have huq : u ≠ q := fun e => hu (e.symm ▸ hcq)
      have hpw : p ≠ w := fun e => hw (e ▸ hcp)
      have hqw' : q ≠ w := hqw.ne
      by_cases eq : p = q
      · subst q
        let P : G.Walk u w := .cons hpu.symm (.cons hqw .nil)
        have path : P.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          change [u,p,w].Nodup
          simp [hup,huw',hpw]
        exact (no_path_shortcut T P path (by change 2 ≤ 2; decide) huw).elim
      · let P : G.Walk u w := .cons hpu.symm (.cons hcp.symm (.cons hcq (.cons hqw .nil)))
        have path : P.IsPath := by
          apply SimpleGraph.Walk.IsPath.mk'
          change [u,p,c,q,w].Nodup
          simp [hup,huc,huq,huw',hpc,eq,hpw,Ne.symm hqc,Ne.symm hwc,hqw']
        exact (no_path_shortcut T P path (by change 2 ≤ 4; decide) huw).elim

/-- The real rooted star of arms and its genuine degree-one original
    leaves. The only metric input is the explicit radius-two bound. -/
structure RootedLeafCore (G : SimpleGraph V) (c : V) where
  core : Finset V
  center : c ∈ core
  coreEdge : ∀ u ∈ core, ∀ v ∈ core,
    G.Adj u v ↔ (u = c ∨ v = c) ∧ u ≠ v
  parent : V → V
  parentIn : ∀ u ∉ core, parent u ∈ core
  leafEdge : ∀ u ∉ core, ∀ v, G.Adj u v ↔ v = parent u
  armLeaf : ∀ u ∈ core, u ≠ c → ∃ z ∉ core, G.Adj u z

theorem radius_two_leaf_core [Fintype V] {G : SimpleGraph V} (T : G.IsTree) (c : V)
    (radius : ∀ v, G.dist c v ≤ 2) :
    Nonempty (RootedLeafCore G c) := by
  classical
  let C := Finset.univ.filter (IsRootCore G c)
  have cC : c ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
  have parents (u : V) (hu : u ∉ C) :
      ∃ p, p ∈ C ∧ G.Adj u p ∧ ∀ w, G.Adj u w → w = p := by
    have hn : ¬IsRootCore G c u :=
      fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    obtain ⟨p,hp,hup,one⟩ := not_core_neighbor_unique T c u radius hn
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hup,one⟩
  let P (u : V) : V := if h : u ∉ C then Classical.choose (parents u h) else c
  have place (u : V) (h : u ∉ C) :
      P u ∈ C ∧ G.Adj u (P u) ∧ (∀ w, G.Adj u w → w = P u) := by
    simpa [P,h] using Classical.choose_spec (parents u h)
  refine ⟨⟨C,cC,?_,P,fun u hu => (place u hu).1,?_,?_⟩⟩
  · intro u hu v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    constructor
    · intro he
      have hn : u ≠ v := he.ne
      refine ⟨?_,hn⟩
      by_contra h
      have nuc : u ≠ c := fun e => h (Or.inl e)
      have nvc : v ≠ c := fun e => h (Or.inr e)
      have ecu := root_core_neighbors hu' nuc
      have ecv := root_core_neighbors hv' nvc
      let p : G.Walk u v := .cons ecu.symm (.cons ecv .nil)
      have path : p.IsPath := by
        apply SimpleGraph.Walk.IsPath.mk'
        change [u,c,v].Nodup
        simp [nuc,hn,Ne.symm nvc]
      exact no_path_shortcut T p path (by change 2 ≤ 2; decide) he
    · rintro ⟨hc,hn⟩
      rcases hc with rfl | rfl
      · exact root_core_neighbors hv' hn.symm
      · exact (root_core_neighbors hu' hn).symm
  · intro u hu v
    exact ⟨(place u hu).2.2 v, fun e => e.symm ▸ (place u hu).2.1⟩
  · intro u hu huc
    have hh := (Finset.mem_filter.mp hu).2
    change u = c ∨ (G.Adj c u ∧ ∃ w, w ≠ c ∧ ¬G.Adj c w ∧ G.Adj u w) at hh
    obtain ⟨z,hzc,hzan,he⟩ := (hh.resolve_left huc).2
    refine ⟨z,?_,he⟩
    intro hz
    have hz' := (Finset.mem_filter.mp hz).2
    change z = c ∨ (G.Adj c z ∧ ∃ w, w ≠ c ∧ ¬G.Adj c w ∧ G.Adj z w) at hz'
    rcases hz' with h | h
    · exact hzc h
    · exact hzan h.1

/-- Exact finite oriented encoding, preserving and reflecting arcs. -/
structure EncodedRootedWings (A : V → V → Prop) (C : Finset V) where
  inCount : (↥C) → ℕ
  outCount : (↥C) → ℕ
  labels : WingVertex inCount outCount ≃ V
  heart_eq : ∀ k : ↥C, labels (.heart k) = k.val
  exactArcs : ∀ p q,
    WingArc (fun i j : ↥C => A i.val j.val) inCount outCount p q ↔
      A (labels p) (labels q)
  incoming_has_seat : ∀ k : ↥C, ∀ z ∉ C, A z k.val → 0 < inCount k
  outgoing_has_seat : ∀ k : ↥C, ∀ z ∉ C, A k.val z → 0 < outCount k

/-- The actual vertices and edges of any finite oriented rooted layout
    are isomorphic to the indexed WingVertex representation. -/
theorem encode_rooted_leaf_core [Fintype V] {G : SimpleGraph V} {c : V}
    (R : RootedLeafCore G c) (A : V → V → Prop)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u) :
    Nonempty (EncodedRootedWings A R.core) := by
  classical
  let I (k : ↥R.core) := Finset.univ.filter
    (fun z => z ∉ R.core ∧ R.parent z = k.val ∧ A z k.val)
  let O (k : ↥R.core) := Finset.univ.filter
    (fun z => z ∉ R.core ∧ R.parent z = k.val ∧ A k.val z)
  let di (k : ↥R.core) := (I k).card
  let do' (k : ↥R.core) := (O k).card
  let ie (k : ↥R.core) : Fin (di k) ≃ ↥(I k) :=
    (Finset.equivFinOfCardEq (rfl : (I k).card = di k)).symm
  let oe (k : ↥R.core) : Fin (do' k) ≃ ↥(O k) :=
    (Finset.equivFinOfCardEq (rfl : (O k).card = do' k)).symm
  have ii (k : ↥R.core) (z : V) (h : z ∈ I k) :
      z ∉ R.core ∧ R.parent z = k.val ∧ A z k.val := (Finset.mem_filter.mp h).2
  have oi (k : ↥R.core) (z : V) (h : z ∈ O k) :
      z ∉ R.core ∧ R.parent z = k.val ∧ A k.val z := (Finset.mem_filter.mp h).2
  let f : WingVertex di do' → V
    | .heart k => k.val
    | .incoming k j => (ie k j).val
    | .outgoing k j => (oe k j).val
  have inj : Function.Injective f := by
    intro u v he
    cases u with
    | heart j =>
      cases v with
      | heart k =>
        have h : j = k := Subtype.ext he
        subst k
        rfl
      | incoming k i =>
        change j.val = (ie k i).val at he
        exact ((ii k _ (ie k i).property).1 (he ▸ j.property)).elim
      | outgoing k i =>
        change j.val = (oe k i).val at he
        exact ((oi k _ (oe k i).property).1 (he ▸ j.property)).elim
    | incoming j i =>
      cases v with
      | heart k =>
        change (ie j i).val = k.val at he
        exact ((ii j _ (ie j i).property).1 (he.symm ▸ k.property)).elim
      | incoming k l =>
        change (ie j i).val = (ie k l).val at he
        have hi := (ii j _ (ie j i).property).2.1
        have hl := (ii k _ (ie k l).property).2.1
        rw [he] at hi
        have hk : j = k := Subtype.ext (hi.symm.trans hl)
        subst k
        exact congrArg (WingVertex.incoming j) ((ie j).injective (Subtype.ext he))
      | outgoing k l =>
        change (ie j i).val = (oe k l).val at he
        have hi := (ii j _ (ie j i).property).2
        have hl := (oi k _ (oe k l).property).2
        rw [he] at hi
        have hLabel : j.val = k.val := hi.1.symm.trans hl.1
        have hh := hi.2
        rw [hLabel] at hh
        exact (asymm hh hl.2).elim
    | outgoing j i =>
      cases v with
      | heart k =>
        change (oe j i).val = k.val at he
        exact ((oi j _ (oe j i).property).1 (he.symm ▸ k.property)).elim
      | incoming k l =>
        change (oe j i).val = (ie k l).val at he
        have hi := (oi j _ (oe j i).property).2
        have hl := (ii k _ (ie k l).property).2
        rw [he] at hi
        have hLabel : j.val = k.val := hi.1.symm.trans hl.1
        have hh := hi.2
        rw [hLabel] at hh
        exact (asymm hh hl.2).elim
      | outgoing k l =>
        change (oe j i).val = (oe k l).val at he
        have hi := (oi j _ (oe j i).property).2.1
        have hl := (oi k _ (oe k l).property).2.1
        rw [he] at hi
        have hk : j = k := Subtype.ext (hi.symm.trans hl)
        subst k
        exact congrArg (WingVertex.outgoing j) ((oe j).injective (Subtype.ext he))
  have inPre (z : V) (hz : z ∉ R.core) (k : ↥R.core)
      (hk : R.parent z = k.val) (he : A z k.val) :
      ∃ i, f (.incoming k i) = z := by
    let w : ↥(I k) := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hk,he⟩⟩
    obtain ⟨i,hi⟩ := (ie k).surjective w
    exact ⟨i,congrArg Subtype.val hi⟩
  have outPre (z : V) (hz : z ∉ R.core) (k : ↥R.core)
      (hk : R.parent z = k.val) (he : A k.val z) :
      ∃ i, f (.outgoing k i) = z := by
    let w : ↥(O k) := ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,hk,he⟩⟩
    obtain ⟨i,hi⟩ := (oe k).surjective w
    exact ⟨i,congrArg Subtype.val hi⟩
  have surj : Function.Surjective f := by
    intro z
    by_cases h : z ∈ R.core
    · exact ⟨.heart ⟨z,h⟩,rfl⟩
    · let k : ↥R.core := ⟨R.parent z,R.parentIn z h⟩
      have edge : G.Adj z k.val := (R.leafEdge z h _).mpr rfl
      rcases (orient z k.val).mp edge with hi | ho
      · obtain ⟨i,hi⟩ := inPre z h k rfl hi
        exact ⟨.incoming k i,hi⟩
      · obtain ⟨i,hi⟩ := outPre z h k rfl ho
        exact ⟨.outgoing k i,hi⟩
  let F := Equiv.ofBijective f ⟨inj,surj⟩
  have lift (x y : V) (h : A x y) :
      ∃ p q, f p = x ∧ f q = y ∧
        WingArc (fun i j : ↥R.core => A i.val j.val) di do' p q := by
    have adj : G.Adj x y := (orient x y).mpr (Or.inl h)
    by_cases hx : x ∈ R.core
    · by_cases hy : y ∈ R.core
      · exact ⟨.heart ⟨x,hx⟩,.heart ⟨y,hy⟩,rfl,rfl,.heart h⟩
      · have hp := (R.leafEdge y hy x).mp adj.symm
        obtain ⟨i,hi⟩ := outPre y hy ⟨x,hx⟩ hp.symm h
        exact ⟨.heart ⟨x,hx⟩,.outgoing ⟨x,hx⟩ i,rfl,hi,.outgoing _ i⟩
    · have hp := (R.leafEdge x hx y).mp adj
      have hy : y ∈ R.core := hp.symm ▸ R.parentIn x hx
      obtain ⟨i,hi⟩ := inPre x hx ⟨y,hy⟩ hp.symm h
      exact ⟨.incoming ⟨y,hy⟩ i,.heart ⟨y,hy⟩,hi,rfl,.incoming _ i⟩
  refine ⟨⟨di,do',F,(fun _ => rfl),?_,?_,?_⟩⟩
  · intro p q
    constructor
    · intro h
      change A (f p) (f q)
      cases h with
      | heart h => exact h
      | incoming k j => exact (ii k _ (ie k j).property).2.2
      | outgoing k j => exact (oi k _ (oe k j).property).2.2
    · intro h
      change A (f p) (f q) at h
      obtain ⟨u,v,hu,hv,ha⟩ := lift _ _ h
      have ep := inj hu
      have eq := inj hv
      rw [ep,eq] at ha
      exact ha

  · intro k z hz he
    have adj := (orient z k.val).mpr (Or.inl he)
    have ep := ((R.leafEdge z hz k.val).mp adj).symm
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,ep,he⟩⟩
  · intro k z hz he
    have adj := (orient z k.val).mpr (Or.inr he)
    have ep := ((R.leafEdge z hz k.val).mp adj).symm
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,ep,he⟩⟩

/-- Direct transport of a generated wing embedding to the original tree,
    with no assumptions on how its original labels were enumerated. -/
theorem transport_encoded_copy {U : Type*} (A : V → V → Prop) (T : U → U → Prop)
    {C : Finset V} (S : EncodedRootedWings A C)
    (f : WingVertex S.inCount S.outCount ↪ U)
    (mapArc : ∀ p q, WingArc (fun i j : ↥C => A i.val j.val) S.inCount S.outCount p q →
      T (f p) (f q)) :
    ∃ g : V ↪ U, ∀ p q, A p q → T (g p) (g q) := by
  let g : V ↪ U := ⟨fun p => f (S.labels.symm p),
    by
      intro p q hpq
      exact S.labels.symm.injective (f.injective hpq)⟩
  refine ⟨g,?_⟩
  intro p q h
  apply mapArc
  apply (S.exactArcs _ _).mpr
  simpa only [Equiv.apply_symm_apply] using h

private def wingSigma {K : Type*} (din dout : K → ℕ) :
    WingVertex din dout ≃ K ⊕ ((Σ k : K, Fin (din k)) ⊕ (Σ k : K, Fin (dout k))) where
  toFun
    | .heart k => .inl k
    | .incoming k i => .inr (.inl ⟨k,i⟩)
    | .outgoing k i => .inr (.inr ⟨k,i⟩)
  invFun
    | .inl k => .heart k
    | .inr (.inl ⟨k,i⟩) => .incoming k i
    | .inr (.inr ⟨k,i⟩) => .outgoing k i
  left_inv w := by cases w <;> rfl
  right_inv w := by
    cases w with
    | inl _ => rfl
    | inr s => cases s with
      | inl s => cases s; rfl
      | inr s => cases s; rfl

/-- The encoded core order and all signed bundle cardinalities add to
    exactly the order of the original vertex type. -/
theorem encoded_rooted_order [Fintype V] (A : V → V → Prop)
    {C : Finset V} (E : EncodedRootedWings A C) :
    Fintype.card V = C.card + (∑ k : ↥C, E.inCount k) + (∑ k : ↥C, E.outCount k) := by
  classical
  let e := E.labels.symm.trans (wingSigma E.inCount E.outCount)
  rw [Fintype.card_congr e]
  simp [Fintype.card_sum,Fintype.card_sigma,Nat.add_assoc]

/-- Exact signed classification data from the ordinary graph diameter.
    The representation covers every original vertex and arc. If the
    core is not monochromatic and no aligned original leaf exists, all
    source/sink bundles have precisely the fully-crossed orientation. -/
theorem encode_oriented_diameter_four [Fintype V] {G : SimpleGraph V}
    (T : G.IsTree) (diameter : G.diam ≤ 4) (A : V → V → Prop)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u) :
    ∃ c : V, ∃ R : RootedLeafCore G c, ∃ E : EncodedRootedWings A R.core,
      (∀ k : ↥R.core, k.val ≠ c → 0 < E.inCount k + E.outCount k) ∧
      ((∀ k : ↥R.core, k.val = c ∨ A c k.val) ∨
       (∀ k : ↥R.core, k.val = c ∨ A k.val c) ∨
       (∃ k : ↥R.core,
          (k.val = c ∧ 0 < E.inCount k + E.outCount k) ∨
          (A k.val c ∧ 0 < E.inCount k) ∨ (A c k.val ∧ 0 < E.outCount k)) ∨
       ((E.inCount ⟨c,R.center⟩ = 0 ∧ E.outCount ⟨c,R.center⟩ = 0) ∧
        (∀ k : ↥R.core, A k.val c → E.inCount k = 0 ∧ 0 < E.outCount k) ∧
        (∀ k : ↥R.core, A c k.val → 0 < E.inCount k ∧ E.outCount k = 0))) := by
  classical
  obtain ⟨c,hc⟩ := exists_radius_two_center_of_diam_le_four T diameter
  obtain ⟨R⟩ := radius_two_leaf_core T c hc
  obtain ⟨E⟩ := encode_rooted_leaf_core R A orient asymm
  have pos (k : ↥R.core) (hne : k.val ≠ c) :
      0 < E.inCount k + E.outCount k := by
    obtain ⟨z,hz,h⟩ := R.armLeaf k.val k.property hne
    rcases (orient k.val z).mp h with he | he
    · have h := E.outgoing_has_seat k z hz he
      omega
    · have h := E.incoming_has_seat k z hz he
      omega
  have loopless (v : V) : ¬ A v v := fun he => asymm he he
  refine ⟨c,R,E,pos,?_⟩
  by_cases first : ∀ k : ↥R.core, k.val = c ∨ A c k.val
  · exact Or.inl first
  by_cases second : ∀ k : ↥R.core, k.val = c ∨ A k.val c
  · exact Or.inr (Or.inl second)
  by_cases aligned : ∃ k : ↥R.core,
      (k.val = c ∧ 0 < E.inCount k + E.outCount k) ∨
      (A k.val c ∧ 0 < E.inCount k) ∨ (A c k.val ∧ 0 < E.outCount k)
  · exact Or.inr (Or.inr (Or.inl aligned))
  apply Or.inr
  apply Or.inr
  apply Or.inr
  refine ⟨?_,?_,?_⟩
  · have h : ¬ 0 < E.inCount ⟨c,R.center⟩ + E.outCount ⟨c,R.center⟩ :=
      fun h => aligned ⟨⟨c,R.center⟩,Or.inl ⟨rfl,h⟩⟩
    omega
  · intro k he
    have hne : k.val ≠ c := fun e => loopless c (by simpa only [e] using he)
    have h := pos k hne
    have hi : ¬ 0 < E.inCount k := fun hi => aligned ⟨k,Or.inr (Or.inl ⟨he,hi⟩)⟩
    omega
  · intro k he
    have hne : k.val ≠ c := fun e => loopless c (by simpa only [e] using he)
    have h := pos k hne
    have ho : ¬ 0 < E.outCount k := fun ho => aligned ⟨k,Or.inr (Or.inr ⟨he,ho⟩)⟩
    omega

#print axioms Sumner.DiameterFour.radius_two_leaf_core
#print axioms Sumner.DiameterFour.encode_rooted_leaf_core
#print axioms Sumner.DiameterFour.transport_encoded_copy
#print axioms Sumner.DiameterFour.encoded_rooted_order
#print axioms Sumner.DiameterFour.encode_oriented_diameter_four

end Sumner.DiameterFour
