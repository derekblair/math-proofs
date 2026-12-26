import URMTransition
import URMJoinCells
import URMSigns

namespace URMForestLift.Reduction
open Summary Summary.Bits Finset

namespace Output
variable {E V R : Type} [LinearOrder E] [LinearOrder V] [LinearOrder R]

/- B is the whole labelled bag, b its active terminals. Inactive labels
keep their slots but do not expose a rank. -/
variable (B b : Finset V) (t : Tree E V)

def slot (x : ↥t.vertices) : Vertex B.card (t.vertices \ B).card :=
  if h : x.val ∈ B then .inl ((B.orderIsoOfFin rfl).symm ⟨x.val,h⟩)
  else .inr (((t.vertices \ B).orderIsoOfFin rfl).symm
    ⟨x.val,mem_sdiff.mpr ⟨x.property,h⟩⟩)

def unpack : Vertex B.card (t.vertices \ B).card → V :=
  Sum.elim (B.orderEmbOfFin rfl) ((t.vertices \ B).orderEmbOfFin rfl)

theorem unindex (s : Finset V) (x : ↥s) :
    s.orderEmbOfFin rfl ((s.orderIsoOfFin rfl).symm x) = x.val :=
  congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply x)

theorem unpack_slot (x : ↥t.vertices) : unpack B t (slot B t x) = x.val := by
  unfold slot
  split
  next h => exact unindex B ⟨x.val,h⟩
  next h => exact unindex (t.vertices \ B) ⟨x.val,mem_sdiff.mpr ⟨x.property,h⟩⟩

/-- Read both endpoints from the final tree. Only the score is inherited
from the original occurrence name. -/
def endpoints (i : Fin t.edges.card) :
    Vertex B.card (t.vertices \ B).card × Vertex B.card (t.vertices \ B).card :=
  let j := t.edges.orderIsoOfFin rfl i
  let h := t.inside j.val j.property
  (slot B t ⟨(t.ends j.val).1,h.1⟩,slot B t ⟨(t.ends j.val).2,h.2⟩)

theorem endpoints_spec (i : Fin t.edges.card) :
    Prod.map (unpack B t) (unpack B t) (endpoints B t i) =
      t.ends (t.edges.orderEmbOfFin rfl i) := by
  simp only [endpoints,Prod.map,unpack_slot,coe_orderIsoOfFin_apply,Prod.mk.eta]

def mask (i : Fin B.card) : Bool := decide (B.orderEmbOfFin rfl i ∈ b)

def selected (w : E → R ×ₗ Bool) (i : Fin t.edges.card) : Bool :=
  !(ofLex (w (t.edges.orderEmbOfFin rfl i))).2

def ranks (u : V → R) (w : E → R ×ₗ Bool) : Token B.card t.edges.card → R :=
  Sum.elim (fun i => u (B.orderEmbOfFin rfl i))
    (fun i => (ofLex (w (t.edges.orderEmbOfFin rfl i))).1)

def row (d : V → Bool) (u : V → R) (w : E → R ×ₗ Bool) :
    Row B.card (t.vertices \ B).card t.edges.card :=
  (mask B b,d ∘ B.orderEmbOfFin rfl,endpoints B t,selected t w,indexRank (ranks B t u w))

theorem row_read (d : V → Bool) (u : V → R) (w : E → R ×ₗ Bool) :
    (Summary.Bits.decode (row B b t d u w)).read =
      pack (fun i => mask B b i = true) (fun i => d (B.orderEmbOfFin rfl i) = true)
        (endpoints B t) (fun i => selected t w i = true) (ranks B t u w) := by
  exact read_indexRank (mask B b) (d ∘ B.orderEmbOfFin rfl)
    (endpoints B t) (selected t w) (ranks B t u w)

/-- Only active pins count, and repeated values contribute just once. -/
def values (b : Finset V) (H : Finset E) (u : V → R) (w : E → R ×ₗ Bool) :=
  b.image u ∪ H.image (fun e => (ofLex (w e)).1)

theorem pin_values (hb : b ⊆ B) (u : V → R) (w : E → R ×ₗ Bool) :
    univ.image (ranks B t u w ∘ token (mask B b)) = values b t.edges u w := by
  ext y
  rw [values,mem_union]
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    cases i with
    | inl i =>
      have hi : B.orderEmbOfFin rfl i.val ∈ b := of_decide_eq_true i.property
      exact .inl (mem_image.mpr ⟨_,hi,rfl⟩)
    | inr j =>
      exact .inr (mem_image.mpr ⟨_,t.edges.orderEmbOfFin_mem rfl j,rfl⟩)
  · rintro (h|h)
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      let i := (B.orderIsoOfFin rfl).symm ⟨x,hb hx⟩
      have eq : B.orderEmbOfFin rfl i = x := unindex B ⟨x,hb hx⟩
      have hi : mask B b i = true := by simp [mask,eq,hx]
      exact mem_image.mpr ⟨.inl ⟨i,hi⟩,mem_univ _,congrArg u eq⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      let i := (t.edges.orderIsoOfFin rfl).symm ⟨e,he⟩
      have eq : t.edges.orderEmbOfFin rfl i = e := unindex t.edges ⟨e,he⟩
      exact mem_image.mpr ⟨.inr i,mem_univ _,congrArg (fun j => (ofLex (w j)).1) eq⟩

variable {g : Tree E V}

/-- Factor the loss into rejected edges and subsequent contractions.
The first set of exposed values may also include a forgotten terminal. -/
theorem scan_charge {w : E → R ×ₗ Bool} (c : Compression w b g) (u : V → R)
    (old : Finset V) (H : Finset E) (hb : b ⊆ old) (hg : g.edges ⊆ H) :
    URMSignedRank.charge (values old H u w) (values b g.edges u w) *
    URMSignedRank.charge (values b g.edges u w) (values b c.tree.edges u w) =
    URMSignedRank.charge (values old H u w) (values b c.tree.edges u w) := by
  apply URMSignedRank.charge_trans
  · exact union_subset_union (image_subset_image hb) (image_subset_image hg)
  · exact union_subset_union (Finset.Subset.refl _)
      (image_subset_image (Trace.paths g w b c.trace).1)

abbrev Entry (k : ℕ) := Σ n : ℕ, Σ m : ℕ, Row k n m × ℤ

def entry (old : Finset V) (H : Finset E) (d : V → Bool) (u : V → R)
    (w : E → R ×ₗ Bool) (c : Compression w b g) : Entry B.card :=
  ⟨_,_,row B b c.tree d u w,
    URMSignedRank.charge (values old H u w) (values b c.tree.edges u w)⟩

theorem entry_bound (old : Finset V) (H : Finset E) (d : V → Bool) (u : V → R)
    (w : E → R ×ₗ Bool) (c : Compression w b g) :
    (entry B b old H d u w c).1 ≤ 3 * b.card ∧
    (entry B b old H d u w c).2.1 ≤ 3 * b.card :=
  ⟨(card_le_card (sdiff_subset (s := c.tree.vertices) (t := B))).trans c.bounds.1,
    c.bounds.2⟩

variable [Fintype E] [Fintype V] (p : E → V × V) (w : E → R ×ₗ Bool)
    (old X : Finset V) (H : Finset E) (d : V → Bool) (u : V → R)
    (hb : b ⊆ X) (inside : ∀ i, i ∈ H → (p i).1 ∈ X ∧ (p i).2 ∈ X)

/-- Scan, reject losses, recompress, then emit a numbered row and its
projection sign. Coverage comes from the matching, not the surviving tree. -/
def emit : Option (Entry B.card) :=
  (transition p w (fun i => i ∈ H) X b (fun x => !(ofLex x).2) hb inside).map
    (entry B b old H d u w)

include hb inside in
theorem emit_iff :
    (emit B b p w old X H d u hb inside).isSome = true ↔
    ∀ i ∈ H, (ofLex (w i)).2 = false → i ∈ accepted p w (fun e => e ∈ H) := by
  unfold emit
  rw [Option.isSome_map, transition_ok p w (fun i => i ∈ H) X b
    (hb := hb) (inside := inside) (sel := fun x => !(ofLex x).2) (rank := u)]
  change (∀ i ∈ H, (!(ofLex (w i)).2) = true →
    i ∈ accepted p w (fun e => e ∈ H)) ↔ _
  have selected_iff (z : Bool) : (!z) = true ↔ z = false := by
    cases z <;> simp
  exact ⟨fun ok i hi h => ok i hi ((selected_iff (ofLex (w i)).2).mpr h),
    fun ok i hi h => ok i hi ((selected_iff (ofLex (w i)).2).mp h)⟩

end Output
end URMForestLift.Reduction

#print axioms URMForestLift.Reduction.Output.unindex
#print axioms URMForestLift.Reduction.Output.unpack_slot
#print axioms URMForestLift.Reduction.Output.endpoints_spec
#print axioms URMForestLift.Reduction.Output.row_read
#print axioms URMForestLift.Reduction.Output.pin_values
#print axioms URMForestLift.Reduction.Output.scan_charge
#print axioms URMForestLift.Reduction.Output.entry_bound
#print axioms URMForestLift.Reduction.Output.emit_iff
