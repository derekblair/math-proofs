import MathProofs.PolyspacePoset.Grouping

/-! The two link matchings and the residual sets for prices B and C.
Residual independence is a statement about the original comparisons,
even when the matching acted on groups of groups. -/

namespace PolyspacePoset.Volume

variable {α : Type}

def cross (r : α → α → Bool) (a b : Component α) :=
  (members a).any fun x => (members b).any (r x)

theorem cross_false {r : α → α → Bool} {a b : Component α}
    (h : cross r a b = false) {x y : α} (hx : x ∈ members a) (hy : y ∈ members b) :
    r x y = false := by
  by_contra! e
  have g : cross r a b = true :=
    List.any_eq_true.mpr ⟨x,hx,List.any_eq_true.mpr ⟨y,hy,by simpa using e⟩⟩
  simp [h] at g

variable [DecidableEq α]

def keepB (r : α → α → Bool) (us : List (Component α)) :=
  remain (partition (cross r) us)

def keepC (r : α → α → Bool) (us : List (Component α)) :=
  (remain (partition (cross (cross r)) (partition (cross r) us))).map first

theorem leftovers (r : α → α → Bool) (us : List (Component α)) :
    (keepB r us).Pairwise (fun a b => cross r a b = false) ∧
    (keepC r us).Pairwise (fun a b => cross r a b = false) := by
  refine ⟨(partition_spec _ _).maximal,?_⟩
  rw [keepC,List.pairwise_map]
  exact (partition_spec _ _).maximal.imp (fun {a b} h =>
    cross_false h (first_mem a) (first_mem b))

theorem moved (r : α → α → Bool) (us : List (Component α)) :
    let groups := partition (cross r) us
    let second := partition (cross (cross r)) groups
    (keepB r us).length + 2*pairs groups = us.length ∧
    (keepC r us).length + (pairs groups + 2*pairs second) = us.length := by
  intro groups second
  have a := (partition_spec (cross r) us).cover.length_eq
  have b := (partition_spec (cross (cross r)) groups).cover.length_eq
  change (groups.flatMap members).length = _ at a
  change (second.flatMap members).length = _ at b
  obtain ⟨e,f⟩ := lengths groups
  obtain ⟨g,h⟩ := lengths second
  change (remain groups).length + _ = _ ∧ ((remain second).map first).length + _ = _
  rw [List.length_map]
  omega

variable [PartialOrder α] [DecidableLT α]

def comparable (x y : α) := decide (x < y ∨ y < x)

def orient : Component α → Component α
  | .single x => .single x
  | .pair x y => if x < y then .pair x y else .pair y x

def units (xs : List α) := (partition comparable xs).map orient

theorem units_cover (xs : List α) : ((units xs).flatMap members).Perm xs := by
  apply List.Perm.trans _ (partition_spec comparable xs).cover
  unfold units
  generalize partition comparable xs = cs
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    apply List.Perm.append _ ih
    cases c with
    | single a => exact .refl _
    | pair a b =>
      rw [orient]
      split
      · exact .refl _
      · exact List.Perm.swap ..

theorem unit_order (xs : List α) {x y : α} (h : Component.pair x y ∈ units xs) : x < y := by
  obtain ⟨c,hc,e⟩ := List.mem_map.mp h
  have g := (partition_spec comparable xs).edges c hc
  cases c with
  | single a => cases e
  | pair a b =>
    have or := of_decide_eq_true (show decide (a < b ∨ b < a) = true from g)
    rw [orient] at e
    split at e
    · cases e; assumption
    next ha => cases e; exact or.resolve_left ha

theorem independent_rest (xs : List α) :
    let r := comparable (α := α)
    let us := units xs
    let ok := fun a b : Component α =>
      ∀ x ∈ members a, ∀ y ∈ members b, ¬ x < y ∧ ¬ y < x
    (keepB r us).Pairwise ok ∧ (keepC r us).Pairwise ok := by
  intro r us ok
  have f : ∀ {a b}, cross r a b = false → ok a b := by
    intro a b h x hx y hy
    simpa [r,comparable] using cross_false h hx hy
  exact ⟨(leftovers r us).1.imp f,(leftovers r us).2.imp f⟩

end PolyspacePoset.Volume
