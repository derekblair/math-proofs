import URMPortEncoding

namespace URMPortEncoding
variable {W V L : Type*}

inductive Term (W L : Type*) where
  | vertex (w : W) (i : L)
  | union (l r : Term W L)
  | rename (t : Term W L) (f : L → L)
  | join (t : Term W L) (R : L → L → Prop)

namespace Term

def support : Term W L → Set W
  | .vertex w _ => {w}
  | .union l r => l.support ∪ r.support
  | .rename t _ | .join t _ => t.support

def Valid : Term W L → Prop
  | .vertex _ _ => True
  | .union l r => Disjoint l.support r.support ∧ l.Valid ∧ r.Valid
  | .rename t _ | .join t _ => t.Valid

open scoped Classical in
noncomputable def label : Term W L → W → L
  | .vertex _ i => fun _ => i
  | .union l r => fun x => if x ∈ l.support then l.label x else r.label x
  | .rename t f => f ∘ t.label
  | .join t _ => t.label

def edge : Term W L → W → W → Prop
  | .vertex _ _ => fun _ _ => False
  | .union l r => fun x y =>
    (x ∈ l.support ∧ y ∈ l.support ∧ l.edge x y) ∨
    (x ∈ r.support ∧ y ∈ r.support ∧ r.edge x y)
  | .rename t _ => t.edge
  | .join t R => fun x y => t.edge x y ∨ R (t.label x) (t.label y)

variable {G : V → V → Prop} {b : V → L}

noncomputable def extract (ι : V ↪ W) (t : Term W L) (ok : t.Valid)
    (up : ∀ S a, Context S a (ι ⁻¹' t.support) (t.label ∘ ι)
      (fun x y => t.edge (ι x) (ι y)) → Cut G S a) :
    Parse G L (Cut G) (ι ⁻¹' t.support) := by
  induction t with
  | vertex w i =>
    exact .leaf (fun _ hx _ hy => ι.injective ((show ι _ = w from hx).trans
      (show ι _ = w from hy).symm))
  | rename t f ih =>
    exact ih ok (fun S a h => up S a (h.rename f))
  | join t R ih =>
    exact ih ok (fun S a h => up S a (h.join R))
  | union l r il ir =>
    rw [Valid] at ok
    have d : Disjoint (ι ⁻¹' l.support) (ι ⁻¹' r.support) :=
      Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp ok.1 hx hy
    have left : ∀ S a, Context S a (ι ⁻¹' l.support) (l.label ∘ ι)
        (fun x y => l.edge (ι x) (ι y)) → Cut G S a := by
      intro S a h
      apply up
      simp only [support, Set.preimage_union, edge]
      exact h.union _ d ((l.union r).label ∘ ι)
        (fun x hx => by simp [label, show ι x ∈ l.support from hx])
        (fun x y => r.edge (ι x) (ι y))
    have right : ∀ S a, Context S a (ι ⁻¹' r.support) (r.label ∘ ι)
        (fun x y => r.edge (ι x) (ι y)) → Cut G S a := by
      intro S a h
      apply up
      have k := h.union _ d.symm ((l.union r).label ∘ ι)
        (fun x hx => by simp [label, show ι x ∉ l.support from Set.disjoint_right.mp ok.1 hx])
        (fun x y => l.edge (ι x) (ι y))
      simpa only [support, Set.preimage_union, edge, Set.mem_preimage,
        Set.union_comm, or_comm] using k
    exact .fork _ _ (left _ _ (.start _)) (right _ _ (.start _)) d
      (il ok.2.1 left) (ir ok.2.2 right)

noncomputable def tree (t : Term W L) (ok : t.Valid) (S : Set W) (hs : S ⊆ t.support) :
    Parse (fun x y : S => t.edge x y) L (Cut (fun x y : S => t.edge x y)) Set.univ := by
  let ι : S ↪ W := Function.Embedding.subtype _
  have e : ι ⁻¹' t.support = Set.univ := Set.eq_univ_of_forall fun x => hs x.property
  rw [← e]
  exact extract ι t ok fun _ _ h => ⟨_, e ▸ h⟩

end Term
end URMPortEncoding
