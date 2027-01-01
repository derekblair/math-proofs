import MathProofs.HasseJump.Selection
import MathProofs.HasseJump.Treedepth
import MathProofs.URMTreewidth.Reduction

/-! # The height-two six-cycle construction for directed feedback vertex set

The two private pairs per arc are extra indices of the ordinary pair lift.
The base relation need not be acyclic. Only diagonals chosen at original
vertices must induce a DAG.
-/
namespace HasseJump.SixCycle
open Finset URMTreewidth HasseTreedepth

variable {V : Type*} [DecidableEq V] (D : Digraph V)

abbrev Index := V ⊕ (↥D.arcs × Bool)
abbrev Vertex := HasseJump.Node (Index D)

/-- The four off-diagonal pairs contributed by one arc. -/
def viaArc (i j : Index D) (e : ↥D.arcs) : Prop :=
  (i = .inl e.val.1 ∧ j = .inl e.val.2) ∨
  (i = .inl e.val.1 ∧ j = .inr (e,false)) ∨
  (i = .inr (e,false) ∧ j = .inr (e,true)) ∨
  (i = .inr (e,true) ∧ j = .inl e.val.2)

instance (i j : Index D) : DecidablePred (viaArc D i j) := by
  intro e
  letI : DecidableEq (Index D) := inferInstance
  unfold viaArc
  infer_instance

def cross (i j : Index D) : Prop := ∃ e, viaArc D i j e

instance : DecidableRel (cross D) := by
  intro i j
  unfold cross
  infer_instance

abbrev rel := LiftRel (cross D)

theorem height : HeightLE (rel D) 2 := heightLE_lift _

def edge (i j : Index D) : Vertex D × Vertex D := ((i,false),(j,true))

/-- Edges in cyclic order, starting with the original directed arc. -/
def cycleEdges (e : ↥D.arcs) : List (Vertex D × Vertex D) :=
  let u : Index D := .inl e.val.1
  let v : Index D := .inl e.val.2
  let a : Index D := .inr (e,false)
  let b : Index D := .inr (e,true)
  [edge D u v,edge D u a,edge D a a,edge D a b,edge D b b,edge D b v]

def diagonal (v : V) := edge D (.inl v) (.inl v)

variable [Fintype V]

theorem order_size : Fintype.card (Vertex D) = 2 * Fintype.card V + 4 * D.arcs.card := by
  simp only [Vertex,HasseJump.Node,Index,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_bool,Fintype.card_coe]
  omega

private theorem cov {i j : Index D} (h : i = j ∨ cross D i j) :
    coversB (rel D) (i,false) (j,true) = true :=
  (coversB_eq_true _).mpr ((covers_lift _).mpr ⟨rfl,rfl,h⟩)

variable (S : Vertex D → Vertex D → Bool)

def chosen := univ.filter fun v : V => S (.inl v,false) (.inl v,true)

theorem chosen_dag (ok : Feasible (coversB (rel D)) S) : IsInducedDAG D (chosen D S) := by
  obtain ⟨_,out,_,f,hf⟩ := ok
  apply isInducedDAG_iff_exists_topoOrder.mpr
  refine ⟨fun v => f (.inl v,false),?_⟩
  rintro u v ⟨hu,hv,arc⟩
  have du := (mem_filter.mp hu).2
  have dv := (mem_filter.mp hv).2
  have miss : S (.inl u,false) (.inl v,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have e := out _ _ _ du hit
    exact D.loopless (u,v) arc (Sum.inl.inj (congrArg Prod.fst e))
  have h := cov D (i := .inl u) (j := .inl v) (.inr ⟨⟨(u,v),arc⟩,.inl ⟨rfl,rfl⟩⟩)
  exact lt_of_lt_of_eq ((hf _ _ h).2 miss) ((hf _ _ (cov D (i := .inl v) (.inl rfl))).1 dv).symm

set_option maxHeartbeats 800000 in
/-- A matching with three edges would alternate around the cycle. -/
private theorem six_bits : ∀ a b c d e f : Bool,
    (a = true → b = true → False) → (b = true → c = true → False) →
    (c = true → d = true → False) → (d = true → e = true → False) →
    (e = true → f = true → False) → (f = true → a = true → False) →
    (a = true → b = false → c = true → d = false → e = true → f = false → False) →
    (a = false → b = true → c = false → d = true → e = false → f = true → False) →
    ([a,b,c,d,e,f].filter id).length ≤ 2 := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp +decide

private theorem filter_bits {X : Type*} (p : X → Bool) (l : List X) :
    (l.filter p).length = ((l.map p).filter id).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h,ih]

/-- Count selected positions directly. No distinctness of the list is needed
for the upper bound, even if different lists were to overlap. -/
def selectedEdges (e : ↥D.arcs) : List (Vertex D × Vertex D) :=
  (cycleEdges D e).filter fun p => S p.1 p.2

theorem cycle_bound (ok : Feasible (coversB (rel D)) S) (e : ↥D.arcs) :
    (selectedEdges D S e).length ≤ 2 := by
  obtain ⟨_,out,inn,f,hf⟩ := ok
  let u : Index D := .inl e.val.1
  let v : Index D := .inl e.val.2
  let a : Index D := .inr (e,false)
  let b : Index D := .inr (e,true)
  have uv := hf _ _ (cov D (i := u) (j := v) (.inr ⟨e,.inl ⟨rfl,rfl⟩⟩))
  have ua := hf _ _ (cov D (i := u) (j := a) (.inr ⟨e,.inr (.inl ⟨rfl,rfl⟩)⟩))
  have aa := hf _ _ (cov D (i := a) (.inl rfl))
  have ab := hf _ _ (cov D (i := a) (j := b) (.inr ⟨e,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩))
  have bb := hf _ _ (cov D (i := b) (.inl rfl))
  have bv := hf _ _ (cov D (i := b) (j := v) (.inr ⟨e,.inr (.inr (.inr ⟨rfl,rfl⟩))⟩))
  unfold selectedEdges
  rw [filter_bits]
  refine six_bits (S (u,false) (v,true)) (S (u,false) (a,true))
    (S (a,false) (a,true)) (S (a,false) (b,true))
    (S (b,false) (b,true)) (S (b,false) (v,true)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun h j => (show (v,true) ≠ (a,true) by simp [v,a]) (out _ _ _ h j)
  · exact fun h j => (show (u,false) ≠ (a,false) by simp [u,a]) (inn _ _ _ h j)
  · exact fun h j => (show (a,true) ≠ (b,true) by simp [a,b]) (out _ _ _ h j)
  · exact fun h j => (show (a,false) ≠ (b,false) by simp [a,b]) (inn _ _ _ h j)
  · exact fun h j => (show (b,true) ≠ (v,true) by simp [b,v]) (out _ _ _ h j)
  · exact fun h j => (show (b,false) ≠ (u,false) by simp [b,u]) (inn _ _ _ h j)
  · intro h i j k l m
    have := uv.1 h
    have := ua.2 i
    have := aa.1 j
    have := ab.2 k
    have := bb.1 l
    have := bv.2 m
    omega
  · intro h i j k l m
    have := uv.2 h
    have := ua.1 i
    have := aa.2 j
    have := ab.1 k
    have := bb.2 l
    have := bv.1 m
    omega

private theorem covered (ok : Feasible (coversB (rel D)) S) :
    ∀ p ∈ arcsOf S, (∃ v ∈ chosen D S, diagonal D v = p) ∨
      ∃ e : ↥D.arcs, p ∈ selectedEdges D S e := by
  rintro ⟨⟨i,l⟩,⟨j,r⟩⟩ h
  have hit := mem_arcsOf.mp h
  have hrel := (covers_lift _).mp ((coversB_eq_true _).mp (ok.1 _ _ hit))
  change l = false ∧ r = true ∧ (i = j ∨ cross D i j) at hrel
  obtain ⟨rfl,rfl,hij⟩ := hrel
  have add (e : ↥D.arcs) (hmem : edge D i j ∈ cycleEdges D e) :
      ∃ f : ↥D.arcs, edge D i j ∈ selectedEdges D S f :=
    ⟨e,List.mem_filter.mpr ⟨hmem,hit⟩⟩
  rcases hij with he | ⟨e,hij⟩
  · subst j
    rcases i with u | ⟨e,b⟩
    · exact .inl ⟨u,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩
    · right
      apply add e
      cases b <;> simp [cycleEdges]
  · right
    apply add e
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [cycleEdges]

private theorem count_cover {X Y E : Type*} [Fintype E] (A : Finset X) (B : Finset Y)
    (f : Y → X) (g : E → List X)
    (cover : ∀ x ∈ A, (∃ y ∈ B, f y = x) ∨ ∃ e, x ∈ g e) :
    A.card ≤ B.card + ∑ e, (g e).length := by
  classical
  have sub : A ⊆ B.image f ∪ univ.biUnion (fun e => (g e).toFinset) := by
    intro x hx
    rcases cover x hx with h | ⟨e,h⟩
    · exact mem_union_left _ (mem_image.mpr h)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨e,mem_univ _,List.mem_toFinset.mpr h⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le ?_))
  exact card_biUnion_le.trans (sum_le_sum fun e _ => List.toFinset_card_le (g e))

theorem upper_chosen (ok : Feasible (coversB (rel D)) S) :
    cardRel S ≤ (chosen D S).card + 2 * D.arcs.card := by
  refine (count_cover (arcsOf S) (chosen D S) (diagonal D) (selectedEdges D S)
    (covered D S ok)).trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ _e : ↥D.arcs, 2 := sum_le_sum fun e _ => cycle_bound D S ok e
    _ = 2 * D.arcs.card := by simp [Nat.mul_comm]

theorem upper (ok : Feasible (coversB (rel D)) S) :
    cardRel S ≤ maxInducedDAG D + 2 * D.arcs.card :=
  (upper_chosen D S ok).trans
    (Nat.add_le_add_right (card_le_maxInducedDAG (chosen_dag D S ok)) _)

/-- Select a diagonal exactly where the two endpoint ranks coincide. -/
def paired (lo hi : Index D → ℕ) (x y : Vertex D) :=
  decide (x.2 = false ∧ y.2 = true ∧ x.1 = y.1 ∧ lo x.1 = hi y.1)

omit [Fintype V] in
private theorem paired_iff {lo hi : Index D → ℕ} {x y : Vertex D} :
    paired D lo hi x y = true ↔
      x.2 = false ∧ y.2 = true ∧ x.1 = y.1 ∧ lo x.1 = hi y.1 := by
  simp [paired]

private theorem paired_ok (lo hi : Index D → ℕ) (le : ∀ i, lo i ≤ hi i)
    (lt : ∀ i j, cross D i j → lo i < hi j) :
    Feasible (coversB (rel D)) (paired D lo hi) := by
  refine ⟨?_,?_,?_,fun x => if x.2 then hi x.1 else lo x.1,?_⟩
  · intro x y h
    obtain ⟨hx,hy,e,_⟩ := (paired_iff D).mp h
    exact (coversB_eq_true _).mpr ((covers_lift _).mpr ⟨hx,hy,.inl e⟩)
  · intro x y z h k
    obtain ⟨_,hy,ey,_⟩ := (paired_iff D).mp h
    obtain ⟨_,hz,ez,_⟩ := (paired_iff D).mp k
    exact Prod.ext (ey.symm.trans ez) (hy.trans hz.symm)
  · intro x y z h k
    obtain ⟨hy,_,ey,_⟩ := (paired_iff D).mp h
    obtain ⟨hz,_,ez,_⟩ := (paired_iff D).mp k
    exact Prod.ext (ey.trans ez.symm) (hy.trans hz.symm)
  · intro x y h
    obtain ⟨hx,hy,e⟩ := (covers_lift _).mp ((coversB_eq_true _).mp h)
    simp only [hx,hy,Bool.false_eq_true,ite_false,ite_true]
    constructor
    · exact fun hs => ((paired_iff D).mp hs).2.2.2
    · intro hs
      rcases e with eq | edge'
      · have ne : lo x.1 ≠ hi y.1 := by
          intro hit
          have yes : paired D lo hi x y = true := (paired_iff D).mpr ⟨hx,hy,eq,hit⟩
          rw [hs] at yes
          contradiction
        exact lt_of_le_of_ne (by rw [eq]; exact le _) ne
      · exact lt _ _ edge'

private def pick (U : Finset V) : (↥U ⊕ (↥D.arcs × Bool)) → Index D
  | .inl v => .inl v.val
  | .inr p => .inr p

omit [Fintype V] in
private theorem pick_inj (U : Finset V) : Function.Injective (pick D U) := by
  rintro (u|u) (v|v) h
  · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
  · simp [pick] at h
  · simp [pick] at h
  · exact congrArg Sum.inr (Sum.inr.inj h)

private theorem paired_size (U : Finset V) (lo hi : Index D → ℕ)
    (same : ∀ i, lo (pick D U i) = hi (pick D U i)) :
    U.card + 2 * D.arcs.card ≤ cardRel (paired D lo hi) := by
  let f : (↥U ⊕ (↥D.arcs × Bool)) → ↥(arcsOf (paired D lo hi)) := fun i =>
    ⟨edge D (pick D U i) (pick D U i),
      mem_arcsOf.mpr ((paired_iff D).mpr ⟨rfl,rfl,rfl,same i⟩)⟩
  have inj : Function.Injective f := by
    intro i j h
    apply pick_inj D U
    exact congrArg (fun e : ↥(arcsOf (paired D lo hi)) => e.val.1.1) h
  simpa only [cardRel,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_coe,Nat.mul_comm] using Fintype.card_le_of_injective f inj

/-- Read the original vertices whose lower and upper copies are consecutive. -/
def kept (w : List (Vertex D)) := chosen D (selOf (rel D) (posUnder w))

/-- Put the two private levels in the gap after the lower endpoint of an arc.
Unchosen original vertices straddle every selected level. -/
theorem lift_induced (U : Finset V) (dag : IsInducedDAG D U) :
    ∃ w ∈ exts (rel D) univ, U ⊆ kept D w ∧ U.card + 2 * D.arcs.card ≤ bumps (rel D) w := by
  obtain ⟨f,hf⟩ := isInducedDAG_iff_exists_topoOrder.mp dag
  let l := fun u => if u ∈ U then 4*f u+4 else 0
  let r := fun u => if u ∈ U then 4*f u+4 else 4*(univ.sup f)+8
  have gap (e : ↥D.arcs) : l e.val.1 + 2 < r e.val.2 := by
    have top : f e.val.1 ≤ univ.sup f := le_sup (f := f) (mem_univ _)
    have inc (hu : e.val.1 ∈ U) (hv : e.val.2 ∈ U) := hf _ _ ⟨hu,hv,e.property⟩
    by_cases hu : e.val.1 ∈ U <;> by_cases hv : e.val.2 ∈ U
    · have := inc hu hv
      simp only [l,r,ite_eq_left hu,ite_eq_left hv]
      omega
    · simp only [l,r,ite_eq_left hu,ite_eq_right hv]
      omega
    · simp only [l,r,ite_eq_right hu,ite_eq_left hv]
      omega
    · simp only [l,r,ite_eq_right hu,ite_eq_right hv]
      omega
  let aux := fun p : ↥D.arcs × Bool => l p.1.val.1 + (if p.2 then 2 else 1)
  let lo : Index D → ℕ := Sum.elim l aux
  let hi : Index D → ℕ := Sum.elim r aux
  have le (i : Index D) : lo i ≤ hi i := by
    cases i with
    | inl u =>
      change l u ≤ r u
      by_cases h : u ∈ U <;> simp [l,r,h]
    | inr p => exact le_rfl
  have lt (i j : Index D) (e : cross D i j) : lo i < hi j := by
    obtain ⟨e,h⟩ := e
    have := gap e
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change l e.val.1 < r e.val.2
      omega
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_self _
    · exact gap e
  have same (i : ↥U ⊕ (↥D.arcs × Bool)) : lo (pick D U i) = hi (pick D U i) := by
    cases i with
    | inl u =>
      change l u.val = r u.val
      rw [show l u.val = 4*f u.val+4 from ite_eq_left u.property,
        show r u.val = 4*f u.val+4 from ite_eq_left u.property]
    | inr p => rfl
  obtain ⟨w,hw,adj,count⟩ := feasible_witness (lt := rel D) (paired_ok D lo hi le lt)
  refine ⟨w,hw,?_,(paired_size D U lo hi same).trans count⟩
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,adj (.inl v,false) (.inl v,true)
    ((paired_iff D).mpr ⟨rfl,rfl,rfl,same (.inl ⟨v,hv⟩)⟩)⟩

theorem lower (U : Finset V) (dag : IsInducedDAG D U) :
    U.card + 2 * D.arcs.card ≤ maxBumps (R := rel D) univ := by
  obtain ⟨_,hw,_,count⟩ := lift_induced D U dag
  exact count.trans (bumps_le_maxBumps hw)

theorem max_bumps :
    maxBumps (R := rel D) univ = maxInducedDAG D + 2 * D.arcs.card := by
  obtain ⟨S,ok,eq⟩ := exists_feasible_of_maxBumps (lt := rel D)
  obtain ⟨U,dag,size⟩ := exists_inducedDAG_eq_maxInducedDAG D
  exact le_antisymm (eq.symm.le.trans (upper D S ok)) (by rw [← size]; exact lower D U dag)

/-- Truncated subtraction includes the empty digraph. -/
theorem jumps_optimal {w : List (Vertex D)} (hw : w ∈ minJumpExts (R := rel D) univ) :
    jumps (R := rel D) w = Fintype.card V + 2 * D.arcs.card + dfvs D - 1 := by
  have ext := (mem_minJumpExts.mp hw).1
  rw [(mem_minJumpExts_iff_jumps ext).mp hw,card_univ,order_size,max_bumps,dfvs]
  have le : maxInducedDAG D ≤ Fintype.card V := by
    obtain ⟨U,_,eq⟩ := exists_inducedDAG_eq_maxInducedDAG D
    rw [← eq]
    exact card_le_univ U
  omega

end HasseJump.SixCycle
