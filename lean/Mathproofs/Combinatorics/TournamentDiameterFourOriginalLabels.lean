import Mathproofs.Combinatorics.TournamentDiameterFourEncoding
import Mathproofs.Combinatorics.TournamentDiameterFourCrossedUnsorted
import Mathproofs.Combinatorics.TournamentSignedStar

/-! Actual sharp host embeddings of covered radius-two cases, on the original labels. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders (Tournament)
open Sumner.SignedWing (WingVertex WingArc)

private def sigmaLayout {K : Type*} (d e : K → ℕ) :
    WingVertex d e ≃ K ⊕ ((Σ k : K, Fin (d k)) ⊕ (Σ k : K, Fin (e k))) where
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

def layoutMap {K L : Type*} {d e : K → ℕ} {d' e' : L → ℕ}
    (h : K ≃ L) (hi : ∀ k, d k = d' (h k)) (ho : ∀ k, e k = e' (h k)) :
    WingVertex d e ≃ WingVertex d' e' :=
  (sigmaLayout d e).trans
    ((Equiv.sumCongr h (Equiv.sumCongr
      (h.sigmaCongr (fun k => Equiv.cast (congrArg Fin (hi k))))
      (h.sigmaCongr (fun k => Equiv.cast (congrArg Fin (ho k)))))).trans
      (sigmaLayout d' e').symm)

theorem layoutMap_exact {K L : Type*} {B : K → K → Prop} {B' : L → L → Prop}
    {d e : K → ℕ} {d' e' : L → ℕ}
    (h : K ≃ L) (hi : ∀ k, d k = d' (h k)) (ho : ∀ k, e k = e' (h k))
    (arcs : ∀ j k, B j k ↔ B' (h j) (h k)) (p q : WingVertex d e) :
    WingArc B d e p q ↔ WingArc B' d' e' (layoutMap h hi ho p) (layoutMap h hi ho q) := by
  constructor
  · intro hp
    cases hp with
    | heart hp => exact .heart ((arcs _ _).mp hp)
    | incoming k i =>
      exact @WingArc.incoming L B' d' e' (h k) (Equiv.cast (congrArg Fin (hi k)) i)
    | outgoing k i =>
      exact @WingArc.outgoing L B' d' e' (h k) (Equiv.cast (congrArg Fin (ho k)) i)
  · intro hp
    let F := layoutMap h hi ho
    have pre {u v : WingVertex d' e'} (hw : WingArc B' d' e' u v) :
        ∃ p q, F p = u ∧ F q = v ∧ WingArc B d e p q := by
      cases hw with
      | @heart j k hw =>
        obtain ⟨j,rfl⟩ := h.surjective j
        obtain ⟨k,rfl⟩ := h.surjective k
        exact ⟨.heart j,.heart k,rfl,rfl,.heart ((arcs _ _).mpr hw)⟩
      | incoming k i =>
        obtain ⟨k,rfl⟩ := h.surjective k
        obtain ⟨i,rfl⟩ := (Equiv.cast (congrArg Fin (hi k))).surjective i
        exact ⟨.incoming k i,.heart k,rfl,rfl,@WingArc.incoming K B d e k i⟩
      | outgoing k i =>
        obtain ⟨k,rfl⟩ := h.surjective k
        obtain ⟨i,rfl⟩ := (Equiv.cast (congrArg Fin (ho k))).surjective i
        exact ⟨.heart k,.outgoing k i,rfl,rfl,@WingArc.outgoing K B d e k i⟩
    obtain ⟨p',q',hp',hq',hw⟩ := pre hp
    rw [F.injective hp',F.injective hq'] at hw
    exact hw

theorem layout_order {K Z : Type*} [Fintype K] [Fintype Z] {d e : K → ℕ}
    (equiv : WingVertex d e ≃ Z) :
    Fintype.card Z = Fintype.card K + (∑ k, d k) + (∑ k, e k) := by
  rw [Fintype.card_congr (equiv.symm.trans (sigmaLayout d e))]
  simp [Fintype.card_sum,Fintype.card_sigma,Nat.add_assoc]

variable {D V : Type*} [DecidableEq D] [Fintype D] [DecidableEq V]

/-- Exact original-label signed-star equivalence, with exact vertex budget. -/
theorem original_signed_star_layout {G : SimpleGraph D} {c : D}
    (R : RootedLeafCore G c) (A : D → D → Prop) (E : EncodedRootedWings A R.core)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (zeroArms : ∀ k : ↥R.core, k.val = c) :
    ∃ I O : ℕ, ∃ F : WingVertex (starDemand I) (starDemand O) ≃ D,
      Fintype.card D = 1+I+O ∧
      ∀ p q, WingArc StarHeartArc (starDemand I) (starDemand O) p q ↔ A (F p) (F q) := by
  let k₀ : ↥R.core := ⟨c,R.center⟩
  let h : Unit ≃ ↥R.core := Equiv.ofBijective (fun _ : Unit => k₀)
    ⟨by
      intro u v _
      exact Subsingleton.elim u v,
      fun k => ⟨(),Subtype.ext (zeroArms k).symm⟩⟩
  let I := E.inCount k₀
  let O := E.outCount k₀
  have heart : ∀ j k : Unit, StarHeartArc j k ↔ A (h j).val (h k).val := by
    intro j k
    change False ↔ A c c
    constructor
    · exact False.elim
    · intro hh
      exact ((orient c c).mpr (Or.inl hh)).ne rfl
  let f : WingVertex (starDemand I) (starDemand O) ≃
    WingVertex E.inCount E.outCount :=
    layoutMap h (fun _ => rfl) (fun _ => rfl)
  let F := f.trans E.labels
  refine ⟨I,O,F,?_,?_⟩
  · simpa using layout_order F
  · intro p q
    exact (layoutMap_exact h (fun _ => rfl) (fun _ => rfl) heart p q).trans (E.exactArcs _ _)

/-- Every genuine finite oriented star on original labels embeds at the sharp budget. -/
theorem original_signed_star_into_tournament {G : SimpleGraph D}
    (tree : G.IsTree) (A : D → D → Prop)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (c : D) (star : ∀ u, u = c ∨ G.Adj c u) (order : 2 ≤ Fintype.card D)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  classical
  have radius : ∀ u, G.dist c u ≤ 2 := by
    intro u
    rcases star u with rfl | hu
    · simp
    · have z : G.dist c c = 0 := by simp
      rcases tree.dist_eq_dist_add_one_of_adj c hu with h | h <;> omega
  obtain ⟨R⟩ := radius_two_leaf_core tree c radius
  obtain ⟨E⟩ := encode_rooted_leaf_core R A orient asymm
  have zeroArms (k : ↥R.core) : k.val = c := by
    by_contra h
    obtain ⟨z,hz,hk⟩ := R.armLeaf k.val k.property h
    rcases star z with rfl | he
    · exact hz R.center
    · have hc := (R.leafEdge z hz c).mp he.symm
      have hk' := (R.leafEdge z hz k.val).mp hk.symm
      exact h (hk'.trans hc.symm)
  obtain ⟨I,O,F,count,arcs⟩ := original_signed_star_layout R A E orient zeroArms
  obtain ⟨f,hf⟩ := signed_star_host_embedding B T host I O (by omega) (by omega)
  let g : D ↪ ↥host := F.symm.toEmbedding.trans f
  refine ⟨g,?_⟩
  intro u v huv
  change B (f (F.symm u)).val (f (F.symm v)).val
  apply hf
  exact (arcs _ _).mpr (by simpa using huv)

private theorem crossed_layout_order {a b : ℕ} (x : Fin b → ℕ) (y : Fin a → ℕ)
    (F : WingVertex (crossIn x) (crossOut y) ≃ D) :
    Fintype.card D = 1+(a+b)+(∑ i, x i)+(∑ i, y i) := by
  have hin : (∑ k : CrossCore a b, crossIn x k) = ∑ i, x i := by
    simp [Fintype.sum_option,Fintype.sum_sum_type,crossIn]
  have hout : (∑ k : CrossCore a b, crossOut y k) = ∑ i, y i := by
    simp [Fintype.sum_option,Fintype.sum_sum_type,crossOut]
  have hc : Fintype.card (CrossCore a b) = a+b+1 := by
    simp [CrossCore,Fintype.card_sum]
  rw [layout_order F,hin,hout,hc]
  omega

set_option maxHeartbeats 1000000 in
/-- Enumerate the two genuine arm sets, retain the exact signed leaf ordinals,
    and preserve and reflect all original directed edges. -/
theorem original_fully_crossed_layout {G : SimpleGraph D} {c : D}
    (R : RootedLeafCore G c) (A : D → D → Prop) (E : EncodedRootedWings A R.core)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (hasArm : ∃ k : ↥R.core, k.val ≠ c)
    (center : E.inCount ⟨c,R.center⟩ = 0 ∧ E.outCount ⟨c,R.center⟩ = 0)
    (src : ∀ k : ↥R.core, A k.val c → E.inCount k = 0 ∧ 0 < E.outCount k)
    (snk : ∀ k : ↥R.core, A c k.val → 0 < E.inCount k ∧ E.outCount k = 0) :
    ∃ a b : ℕ, ∃ x : Fin b → ℕ, ∃ y : Fin a → ℕ,
      ∃ F : WingVertex (crossIn x) (crossOut y) ≃ D,
      0 < a+b ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      Fintype.card D = 1+(a+b)+(∑ i, x i)+(∑ i, y i) ∧
      ∀ p q, WingArc (CrossArc a b) (crossIn x) (crossOut y) p q ↔ A (F p) (F q) := by
  classical
  let C := ↥R.core
  let k₀ : C := ⟨c,R.center⟩
  let Src := {k : C // A k.val c}
  let Snk := {k : C // A c k.val}
  let a := Fintype.card Src
  let b := Fintype.card Snk
  let s : Fin a ≃ Src := (Fintype.equivFin Src).symm
  let t : Fin b ≃ Snk := (Fintype.equivFin Snk).symm
  have source (i : Fin a) : A (s i).val.val c := (s i).property
  have sink (i : Fin b) : A c (t i).val.val := (t i).property
  have loop : ¬ A c c := fun h => asymm h h
  have sn (i : Fin a) : (s i).val.val ≠ c := fun h => loop (by simpa only [h] using source i)
  have tn (i : Fin b) : (t i).val.val ≠ c := fun h => loop (by simpa only [h] using sink i)
  let f : CrossCore a b → C
    | none => k₀
    | some (.inl i) => (s i).val
    | some (.inr i) => (t i).val
  have inj : Function.Injective f := by
    intro p q h
    cases p with
    | none =>
      cases q with
      | none => rfl
      | some q =>
        cases q with
        | inl j => exact (sn j (congrArg Subtype.val h).symm).elim
        | inr j => exact (tn j (congrArg Subtype.val h).symm).elim
    | some p =>
      cases q with
      | none =>
        cases p with
        | inl i => exact (sn i (congrArg Subtype.val h)).elim
        | inr i => exact (tn i (congrArg Subtype.val h)).elim
      | some q =>
        cases p with
        | inl i =>
          cases q with
          | inl j =>
            have e := s.injective (Subtype.ext h : s i = s j)
            subst j
            rfl
          | inr j =>
            have e : (s i).val.val = (t j).val.val := congrArg Subtype.val h
            exact (asymm (source i) (by simpa only [← e] using sink j)).elim
        | inr i =>
          cases q with
          | inl j =>
            have e : (t i).val.val = (s j).val.val := congrArg Subtype.val h
            exact (asymm (source j) (by simpa only [e] using sink i)).elim
          | inr j =>
            have e := t.injective (Subtype.ext h : t i = t j)
            subst j
            rfl
  have partition (k : C) (hk : k.val ≠ c) : A k.val c ∨ A c k.val := by
    apply (orient _ _).mp
    exact (R.coreEdge k.val k.property c R.center).mpr ⟨Or.inr rfl,hk⟩
  have surj : Function.Surjective f := by
    intro k
    by_cases hk : k.val = c
    · exact ⟨none,Subtype.ext hk.symm⟩
    · rcases partition k hk with he | he
      · obtain ⟨i,hi⟩ := s.surjective ⟨k,he⟩
        exact ⟨some (.inl i),congrArg Subtype.val hi⟩
      · obtain ⟨i,hi⟩ := t.surjective ⟨k,he⟩
        exact ⟨some (.inr i),congrArg Subtype.val hi⟩
  let h := Equiv.ofBijective f ⟨inj,surj⟩
  let x : Fin b → ℕ := fun i => E.inCount (t i).val
  let y : Fin a → ℕ := fun i => E.outCount (s i).val
  have hi (k : CrossCore a b) : crossIn x k = E.inCount (h k) := by
    cases k with
    | none => exact center.1.symm
    | some k =>
      cases k with
      | inl i => exact (src _ (source i)).1.symm
      | inr i => rfl
  have ho (k : CrossCore a b) : crossOut y k = E.outCount (h k) := by
    cases k with
    | none => exact center.2.symm
    | some k =>
      cases k with
      | inl i => rfl
      | inr i => exact (snk _ (sink i)).2.symm
  have heart (p q : CrossCore a b) :
      CrossArc a b p q ↔ A (h p).val (h q).val := by
    constructor
    · intro he
      cases he with
      | source i => exact source i
      | sink i => exact sink i
    · intro he
      have edge := (R.coreEdge _ (h p).property _ (h q).property).mp
        ((orient _ _).mpr (Or.inl he))
      cases p with
      | none =>
        cases q with
        | none => exact (edge.2 rfl).elim
        | some q =>
          cases q with
          | inl j => exact (asymm (source j) he).elim
          | inr j => exact .sink j
      | some p =>
        cases q with
        | none =>
          cases p with
          | inl i => exact .source i
          | inr i => exact (asymm (sink i) he).elim
        | some q =>
          have notc (z : Fin a ⊕ Fin b) : (h (some z)).val ≠ c := by
            cases z with
            | inl i => exact sn i
            | inr j => exact tn j
          exact ((edge.1.elim (notc p) (notc q))).elim
  let F := (layoutMap h hi ho).trans E.labels
  have pos : 0 < a+b := by
    obtain ⟨k,hk⟩ := hasArm
    rcases partition k hk with e | e
    · have z := ((s.symm) ⟨k,e⟩).isLt
      omega
    · have z := ((t.symm) ⟨k,e⟩).isLt
      omega
  refine ⟨a,b,x,y,F,pos,fun i => (snk _ (sink i)).1,fun i => (src _ (source i)).2,?_,?_⟩
  · exact crossed_layout_order x y F
  · intro p q
    exact (layoutMap_exact h hi ho heart p q).trans (E.exactArcs _ _)

/-- The actual fully crossed host theorem on arbitrary original labels, with
    the budget expressed solely using the true source order. -/
theorem original_fully_crossed_into_tournament {G : SimpleGraph D} {c : D}
    (R : RootedLeafCore G c) (A : D → D → Prop) (E : EncodedRootedWings A R.core)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (hasArm : ∃ k : ↥R.core, k.val ≠ c)
    (center : E.inCount ⟨c,R.center⟩ = 0 ∧ E.outCount ⟨c,R.center⟩ = 0)
    (src : ∀ k : ↥R.core, A k.val c → E.inCount k = 0 ∧ 0 < E.outCount k)
    (snk : ∀ k : ↥R.core, A c k.val → 0 < E.inCount k ∧ E.outCount k = 0)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  obtain ⟨a,b,x,y,F,pos,xp,yp,n,arcs⟩ :=
    original_fully_crossed_layout R A E orient asymm hasArm center src snk
  have cap : hostOrder (∑ i, x i) (∑ i, y i) a b = 2*Fintype.card D-2 := by
    simp only [hostOrder,half,arms]
    omega
  have room : hostOrder (∑ i, x i) (∑ i, y i) a b ≤ host.card := by
    rw [cap]
    exact budget
  obtain ⟨U,Usub,Ucard⟩ := Finset.exists_subset_card_eq room
  obtain ⟨f,hf⟩ := fully_crossed B T U a b x y pos xp yp Ucard
  let incl : ↥U ↪ ↥host :=
    ⟨fun u => ⟨u.val,Usub u.property⟩, by
      intro u v h
      exact Subtype.ext (congrArg (fun w : ↥host => w.val) h)⟩
  let g := F.symm.toEmbedding.trans (f.trans incl)
  refine ⟨g,?_⟩
  intro u v huv
  change B (f (F.symm u)).val (f (F.symm v)).val
  apply hf
  exact (arcs _ _).mpr (by simpa using huv)

/-- Intrinsic fully crossed condition, stated only with original graph edges,
    distances, and arc directions. Every center neighbor has a second
    neighbor, and no directed second edge aligns with its center edge. -/
def OriginalFullyCrossed (G : SimpleGraph D) (A : D → D → Prop) (c : D) : Prop :=
  (∀ u, G.dist c u ≤ 2) ∧
  (∃ u, G.Adj c u) ∧
  (∀ k, G.Adj c k → ∃ z, z ≠ c ∧ G.Adj k z) ∧
  (∀ k z, G.Adj c k → z ≠ c →
      (A k c → ¬ A z k) ∧ (A c k → ¬ A k z))

/-- Raw fully crossed tree input: no core representation or leaf
    enumerations are supplied by the caller. -/
theorem original_fully_crossed_of_edges {G : SimpleGraph D}
    (tree : G.IsTree) (A : D → D → Prop)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (c : D) (crossed : OriginalFullyCrossed G A c)
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  classical
  obtain ⟨radius,nontriv,second,directions⟩ := crossed
  obtain ⟨R⟩ := radius_two_leaf_core tree c radius
  obtain ⟨E⟩ := encode_rooted_leaf_core R A orient asymm
  let k₀ : ↥R.core := ⟨c,R.center⟩
  have adjCore (k : D) (he : G.Adj c k) : k ∈ R.core := by
    by_contra hk
    obtain ⟨z,hn,hz⟩ := second k he
    exact hn (((R.leafEdge k hk z).mp hz).trans
      ((R.leafEdge k hk c).mp he.symm).symm)
  have inOutside (k : ↥R.core) (i : Fin (E.inCount k)) :
      E.labels (.incoming k i) ∉ R.core := by
    intro hm
    let j : ↥R.core := ⟨E.labels (.incoming k i),hm⟩
    have h : E.labels (.heart j) = E.labels (.incoming k i) := E.heart_eq j
    have e := E.labels.injective h
    cases e
  have outOutside (k : ↥R.core) (i : Fin (E.outCount k)) :
      E.labels (.outgoing k i) ∉ R.core := by
    intro hm
    let j : ↥R.core := ⟨E.labels (.outgoing k i),hm⟩
    have h : E.labels (.heart j) = E.labels (.outgoing k i) := E.heart_eq j
    have e := E.labels.injective h
    cases e
  have inArc (k : ↥R.core) (i : Fin (E.inCount k)) :
      A (E.labels (.incoming k i)) k.val := by
    have e := (E.exactArcs _ _).mp
      (@WingArc.incoming _ (fun u v : ↥R.core => A u.val v.val) _ _ k i)
    simpa only [E.heart_eq] using e
  have outArc (k : ↥R.core) (i : Fin (E.outCount k)) :
      A k.val (E.labels (.outgoing k i)) := by
    have e := (E.exactArcs _ _).mp
      (@WingArc.outgoing _ (fun u v : ↥R.core => A u.val v.val) _ _ k i)
    simpa only [E.heart_eq] using e
  have has (k : ↥R.core) (hn : k.val ≠ c) :
      0 < E.inCount k + E.outCount k := by
    obtain ⟨z,hz,he⟩ := R.armLeaf k.val k.property hn
    rcases (orient _ _).mp he with h | h
    · have := E.outgoing_has_seat k z hz h
      omega
    · have := E.incoming_has_seat k z hz h
      omega
  have arm : ∃ k : ↥R.core, k.val ≠ c := by
    obtain ⟨u,hu⟩ := nontriv
    exact ⟨⟨u,adjCore u hu⟩,hu.ne.symm⟩
  have centerIn : E.inCount k₀ = 0 := by
    by_contra h
    let i : Fin (E.inCount k₀) := ⟨0,by omega⟩
    exact inOutside k₀ i (adjCore _ ((orient c _).mpr (Or.inr (inArc k₀ i))))
  have centerOut : E.outCount k₀ = 0 := by
    by_contra h
    let i : Fin (E.outCount k₀) := ⟨0,by omega⟩
    exact outOutside k₀ i (adjCore _ ((orient c _).mpr (Or.inl (outArc k₀ i))))
  have incomingSource (k : ↥R.core) (hk : A k.val c) :
      E.inCount k = 0 ∧ 0 < E.outCount k := by
    have he := (orient c k.val).mpr (Or.inr hk)
    have hmass := has k he.ne.symm
    have no : E.inCount k = 0 := by
      by_contra h
      let i : Fin (E.inCount k) := ⟨0,by omega⟩
      have hn : E.labels (.incoming k i) ≠ c :=
        fun e => inOutside k i (by simpa only [e] using R.center)
      exact (directions _ _ he hn).1 hk (inArc k i)
    omega
  have outgoingSink (k : ↥R.core) (hk : A c k.val) :
      0 < E.inCount k ∧ E.outCount k = 0 := by
    have he := (orient c k.val).mpr (Or.inl hk)
    have hmass := has k he.ne.symm
    have no : E.outCount k = 0 := by
      by_contra h
      let i : Fin (E.outCount k) := ⟨0,by omega⟩
      have hn : E.labels (.outgoing k i) ≠ c :=
        fun e => outOutside k i (by simpa only [e] using R.center)
      exact (directions _ _ he hn).2 hk (outArc k i)
    omega
  exact original_fully_crossed_into_tournament R A E orient asymm arm
    ⟨centerIn,centerOut⟩ incomingSource outgoingSink B T host budget

/-- The covered geometric families, on arbitrary finite oriented tree labels. -/
theorem original_covered_radius_two_into_tournament {G : SimpleGraph D}
    (tree : G.IsTree) (A : D → D → Prop)
    (orient : ∀ u v, G.Adj u v ↔ A u v ∨ A v u)
    (asymm : ∀ {u v}, A u v → ¬ A v u)
    (order : 2 ≤ Fintype.card D)
    (covered : (∃ c, ∀ u, u = c ∨ G.Adj c u) ∨ (∃ c, OriginalFullyCrossed G A c))
    (B : V → V → Prop) [DecidableRel B] (T : Tournament B)
    (host : Finset V) (budget : 2*Fintype.card D-2 ≤ host.card) :
    ∃ f : D ↪ ↥host, ∀ u v, A u v → B (f u).val (f v).val := by
  rcases covered with ⟨c,h⟩ | ⟨c,h⟩
  · exact original_signed_star_into_tournament tree A orient asymm c h order B T host budget
  · exact original_fully_crossed_of_edges tree A orient asymm c h B T host budget

#print axioms Sumner.DiameterFour.original_signed_star_layout
#print axioms Sumner.DiameterFour.original_signed_star_into_tournament
#print axioms Sumner.DiameterFour.original_fully_crossed_layout
#print axioms Sumner.DiameterFour.original_fully_crossed_into_tournament

#print axioms Sumner.DiameterFour.original_fully_crossed_of_edges
#print axioms Sumner.DiameterFour.original_covered_radius_two_into_tournament

end Sumner.DiameterFour
