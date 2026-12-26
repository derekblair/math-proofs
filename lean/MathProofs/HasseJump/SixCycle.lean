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

def cross (i j : Index D) : Prop :=
  ∃ e : ↥D.arcs,
    (i = .inl e.val.1 ∧ j = .inl e.val.2) ∨
    (i = .inl e.val.1 ∧ j = .inr (e,false)) ∨
    (i = .inr (e,false) ∧ j = .inr (e,true)) ∨
    (i = .inr (e,true) ∧ j = .inl e.val.2)

instance : DecidableRel (cross D) := by
  intro i j
  unfold cross
  infer_instance

abbrev rel := LiftRel (cross D)

theorem height : HeightLE (rel D) 2 := heightLE_lift _

def edge (i j : Index D) : Vertex D × Vertex D := ((i,false),(j,true))

/-- Edges in cyclic order, starting with the original directed arc. -/
def cycleEdges (e : ↥D.arcs) :=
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
  exact lt_of_lt_of_eq ((hf _ _ h).2 miss) ((hf _ _ (cov D (.inl rfl))).1 dv).symm

/-- A matching with three edges would alternate around the cycle. -/
private theorem six_bits : ∀ a b c d e f : Bool,
    (a = true → b = true → False) → (b = true → c = true → False) →
    (c = true → d = true → False) → (d = true → e = true → False) →
    (e = true → f = true → False) → (f = true → a = true → False) →
    (a = true → b = false → c = true → d = false → e = true → f = false → False) →
    (a = false → b = true → c = false → d = true → e = false → f = true → False) →
    ([a,b,c,d,e,f].filter id).length ≤ 2 := by decide

private theorem filter_bits {X : Type*} (p : X → Bool) (l : List X) :
    (l.filter p).length = ((l.map p).filter id).length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h,ih]

def selectedEdges (e : ↥D.arcs) :=
  ((cycleEdges D e).filter fun p => S p.1 p.2).toFinset

theorem cycle_bound (ok : Feasible (coversB (rel D)) S) (e : ↥D.arcs) :
    (selectedEdges D S e).card ≤ 2 := by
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
  apply le_trans (List.toFinset_card_le _)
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
    arcsOf S ⊆ (chosen D S).image (diagonal D) ∪ univ.biUnion (selectedEdges D S) := by
  rintro ⟨⟨i,l⟩,⟨j,r⟩⟩ h
  have hit := mem_arcsOf.mp h
  have hrel := (covers_lift _).mp ((coversB_eq_true _).mp (ok.1 _ _ hit))
  change l = false ∧ r = true ∧ (i = j ∨ cross D i j) at hrel
  obtain ⟨rfl,rfl,hij⟩ := hrel
  have add (e : ↥D.arcs) (hmem : edge D i j ∈ cycleEdges D e) :
      edge D i j ∈ univ.biUnion (selectedEdges D S) :=
    mem_biUnion.mpr ⟨e,mem_univ _,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem,hit⟩)⟩
  rcases hij with he | ⟨e,hij⟩
  · subst j
    rcases i with u | ⟨e,b⟩
    · exact mem_union_left _ (mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hit⟩,rfl⟩)
    · apply mem_union_right
      apply add e
      cases b <;> simp [cycleEdges]
  · apply mem_union_right
    apply add e
    rcases hij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [cycleEdges]

theorem upper (ok : Feasible (coversB (rel D)) S) :
    cardRel S ≤ maxInducedDAG D + 2 * D.arcs.card := by
  apply (card_le_card (covered D S ok)).trans
  refine (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (card_le_maxInducedDAG (chosen_dag D S ok))) ?_)
  calc
    _ ≤ ∑ e : ↥D.arcs, (selectedEdges D S e).card := card_biUnion_le
    _ ≤ ∑ _e : ↥D.arcs, 2 := sum_le_sum fun e _ => cycle_bound D S ok e
    _ = 2 * D.arcs.card := by simp [Nat.mul_comm]

end HasseJump.SixCycle
