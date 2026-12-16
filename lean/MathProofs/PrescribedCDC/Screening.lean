import MathProofs.PrescribedCDC.Fullness
import MathProofs.PrescribedCDC.Seed

/-!
# A smaller sufficient test for the original equality

Keep the definition of Register.accepted fixed. Each remaining relative
order needs only the clauses not covered by the order-independent tests.
We need just one orientation of each pair of representatives.
-/

namespace MarkedTreeCut.FivePalette
open Finset

theorem Represents.move {D : List Row} {a : Row} (h : Represents D a) (e : Rename) :
    Represents D (a.act e) :=
  (represents_iff _ _).mpr (((represents_iff _ _).mp h).act e)

theorem Row.Gap.move {a b : Row} (g : a.Gap b) (e : Rename) :
    (a.act e).Gap (b.act e) := by
  rwa [Gap,act_rich,act_rich,act_card,act_card]

theorem Row.Pass.move {a b : Row} (p : a.Pass b) (e : Rename) :
    (a.act e).Pass (b.act e) := by
  intro h
  have he := h.act e.symm
  rw [act_inv,act_inv] at he
  rcases p he with ⟨x,hx,hy⟩ | g | g
  · exact .inl ⟨rename e x,mem_image_of_mem _ hx,mem_image_of_mem _ hy⟩
  · exact .inr (.inl (g.move e))
  · exact .inr (.inr (g.move e))

theorem Row.Pass.flip {a b : Row} (p : a.Pass b) : b.Pass a := by
  intro h
  have k : a.CanGlue b := by
    intro s hs
    rw [Nat.add_comm]
    exact h s hs
  rcases p k with ⟨x,hx,hy⟩|g|g
  · exact .inl ⟨x,hy,hx⟩
  · exact .inr (.inr g)
  · exact .inr (.inl g)

theorem PairTest.move {D : List Row} {a b : Row} (h : PairTest D a b) (e : Rename) :
    PairTest D (a.act e) (b.act e) := by
  refine ⟨?_,h.2.move e⟩
  rw [← Row.act_join,Row.act_rich,Row.act_rich]
  intro na nb
  rcases h.1 na nb with full|found
  · left
    simp only [Row.act,full,image_univ_of_surjective (rename_onto e)]
  · exact .inr (found.move e)

theorem PairTest.flip {D : List Row} {a b : Row} (h : PairTest D a b)
    (sa : a.Stable) (sb : b.Stable) : PairTest D b a := by
  refine ⟨fun nb na => ?_,h.2.flip⟩
  rw [join_comm_stable sb sa]
  exact h.1 na nb

namespace Register

theorem Orders.flip {D : List Row} {a b : Row} (h : Orders D a b)
    (sa : a.Stable) (sb : b.Stable) : Orders D b a := by
  intro le _ e
  rw [Nat.add_comm] at le
  have p := (h.pair le e.symm).move e
  rw [show (b.act e.symm).act e = b from b.act_inv e.symm] at p
  exact p.flip (sa.act e) sb

def Remaining (D : List Row) (a b : Row) : Prop :=
  a.points.card + b.points.card ≤ 256 → ¬Separated a.points.card b.points.card →
    (¬Contact a b → ∀ e : Rename, a.Pass (b.act e)) ∧
    (¬a.Rich → ¬b.Rich → ¬Full a b → ∀ e : Rename,
      (a.join (b.act e)).points = univ ∨ Represents D (a.join (b.act e)))

instance (D : List Row) (a b : Row) : Decidable (Remaining D a b) := by
  unfold Remaining
  infer_instance

theorem Remaining.orders {D : List Row} {a b : Row} (h : Remaining D a b)
    (sa : a.Stable) (sb : b.Stable) : Orders D a b := by
  intro le narrow e
  obtain ⟨pass,step⟩ := h le narrow
  constructor
  · intro na nb
    by_cases w : Full a b
    · exact .inl (w.join sa sb e)
    · exact step na (mt (b.act_rich e).mpr nb) w e
  · by_cases c : Contact a b
    · exact c.pass sa sb e
    · exact pass c e

/-- Include the diagonal: a representative and a different labelling of
itself are distinct operands in general. -/
def Triangle (D xs : List Row) : Prop :=
  (∀ a ∈ xs, Remaining D a a) ∧ xs.Pairwise (Remaining D)

instance (D xs : List Row) : Decidable (Triangle D xs) := by unfold Triangle; infer_instance

theorem Triangle.either {D xs : List Row} (t : Triangle D xs)
    {a b : Row} (ha : a ∈ xs) (hb : b ∈ xs) : Remaining D a b ∨ Remaining D b a := by
  induction xs with
  | nil => contradiction
  | cons r rs ih =>
    obtain ⟨diag,off⟩ := t
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp off
    rcases List.mem_cons.mp ha with rfl|haTail
    · rcases List.mem_cons.mp hb with rfl|hbTail
      · exact .inl (diag _ (List.mem_cons_self ..))
      · exact .inl (first _ hbTail)
    · rcases List.mem_cons.mp hb with rfl|hbTail
      · exact .inr (first _ haTail)
      · exact ih ⟨fun x hx => diag x (List.mem_cons_of_mem _ hx),tail⟩ haTail hbTail

def LeafJoins (D : List Row) (b : Row) : Prop :=
  ¬b.Rich → ∀ i : Marks,
    let z := (Row.leaf i).join b
    z.points = univ ∨ Represents D z

instance (D : List Row) (b : Row) : Decidable (LeafJoins D b) := by
  unfold LeafJoins
  infer_instance

def screened (xs : List Row) : Bool := decide
  ((∀ b ∈ xs, LeafJoins (Row.leaf 4 :: xs) b) ∧ Triangle (Row.leaf 4 :: xs) xs)

theorem screened_sound (xs : List Row)
    (stableRows : ∀ a ∈ Row.leaf 4 :: xs, a.Stable)
    (leaves : ∀ b ∈ xs, ∀ i, (Row.leaf i).Pass b)
    (h : screened xs = true) : test xs = true := by
  let D := Row.leaf 4 :: xs
  have ht : (∀ b ∈ xs, LeafJoins D b) ∧ Triangle D xs := of_decide_eq_true h
  have seed := stableRows _ (List.mem_cons_self ..)
  have st (a : Row) (ha : a ∈ xs) := stableRows a (List.mem_cons_of_mem _ ha)
  have withLeaf (b : Row) (hb : b ∈ xs) : Orders D (Row.leaf 4) b := by
    intro _ _ e
    have base : PairTest D (Row.leaf (e.symm 4)) b :=
      ⟨fun _ nb => ht.1 b hb nb (e.symm 4),leaves b hb _⟩
    simpa only [Row.act_leaf,Equiv.apply_symm_apply] using base.move e
  apply decide_eq_true
  refine ⟨withLeaf,?_⟩
  intro a ha b hb
  rcases List.mem_cons.mp hb with rfl|hbTail
  · exact (withLeaf _ ha).flip seed (st _ ha)
  rcases ht.2.either ha hbTail with ab|ba
  · exact ab.orders (st _ ha) (st _ hbTail)
  · exact (ba.orders (st _ hbTail) (st _ ha)).flip (st _ hbTail) (st _ ha)

def residual : Bool := screened rest

theorem accepted_of_residual (h : residual = true) : accepted = true :=
  screened_sound rest rows_stable leaf_pass h

end Register
end MarkedTreeCut.FivePalette
