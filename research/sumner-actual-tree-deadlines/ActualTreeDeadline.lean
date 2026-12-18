import TreeOrientation
import MedianDeadlineEmbedding

namespace SumnerTree
open SimpleGraph SumnerMedian
variable {V H : Type*} {G : SimpleGraph V} [DecidableEq H]

/-- The actual original orientation embeds in the actual host. The connected core,
component order and certified local branch bounds are explicit inputs. -/
theorem actualTreeEmbedsFromDeadlines
    (core : Set V) (tree : G.IsTree) (con : (G.induce core).Connected)
    (pattern : V → V → Prop)
    (sound : ∀ {x y}, pattern x y → G.Adj x y)
    (cover : ∀ {x y}, G.Adj x y → pattern x y ∨ pattern y x)
    (anti : ∀ {x y}, pattern x y → ¬ pattern y x)
    [∀ i : BranchIndex (G := G) core, Fintype (↑i.supp)]
    (arc : H → H → Bool) (spine : core → H)
    (left middle right : List H) (pre post : core → List H)
    (position : ∀ p, middle = pre p ++ spine p :: post p)
    (nd : (left ++ middle ++ right).Nodup)
    (opt : ∀ u, (left ++ middle ++ right).Perm u →
      score arc u ≤ score arc (left ++ middle ++ right))
    (orient : ∀ {x y}, x ≠ y → arc x y = !(arc y x))
    (need : BranchIndex (G := G) core → ℕ)
    (L R : List (BranchIndex (G := G) core)) (ndL : L.Nodup) (ndR : R.Nodup)
    (coverL : ∀ i, crossingDir core tree con pattern i = .inward → i ∈ L)
    (coverR : ∀ i, crossingDir core tree con pattern i = .outward → i ∈ R)
    (spineInj : Function.Injective spine)
    (spineArcs : ∀ x y : core, pattern x.val y.val → arc (spine x) (spine y) = true)
    (deadlineL : Deadline (fun i => Fintype.card (↑i.supp)) need
      (fun i => (pre (crossing core tree con i).1).length) left.length 0 L)
    (deadlineR : Deadline (fun i => Fintype.card (↑i.supp)) need
      (fun i => (post (crossing core tree con i).1).length) right.length 0 R)
    (localFit : ∀ (i : BranchIndex (G := G) core) (q : Finset H), need i ≤ q.card →
      ∃ f : i.supp → H, Function.Injective f ∧ (∀ x, f x ∈ q) ∧
        ∀ x y : i.supp, pattern x.val.val y.val.val → arc (f x) (f y) = true) :
    ∃ f : V → H, Function.Injective f ∧
      (∀ x y, pattern x y → arc (f x) (f y) = true) ∧
      ∀ x : core, f x.val = spine x := by
  obtain ⟨f,hf,hArc,hsp⟩ :=
    embedFromMedianDeadlines (fun i : BranchIndex (G := G) core => ↑i.supp)
      (fun (x y : core) => pattern x.val y.val)
      (fun i (x y : i.supp) => pattern x.val.val y.val.val)
      (fun i => (crossing core tree con i).1) (fun i => (crossing core tree con i).2)
      (crossingDir core tree con pattern) arc spine left middle right pre post position
      nd opt orient need L R ndL ndR coverL coverR spineInj spineArcs deadlineL deadlineR localFit
  let e := decomposeVertices (G := G) core
  refine ⟨f ∘ e, hf.comp e.injective, ?_, ?_⟩
  · intro x y hp
    apply hArc
    apply (orientedDecomposition core tree con pattern sound cover anti (e x) (e y)).mpr
    simpa only [e, Equiv.symm_apply_apply] using hp
  · intro x
    have ex : e x.val = .inl x := e.symm.injective (by simp [e])
    change f (e x.val) = spine x
    exact ex.symm ▸ hsp x

#print axioms actualTreeEmbedsFromDeadlines
end SumnerTree
