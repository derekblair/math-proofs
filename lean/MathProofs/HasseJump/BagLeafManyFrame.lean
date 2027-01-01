import MathProofs.HasseJump.BagLeafManyBlock
import MathProofs.HasseJump.BagLeafManyPeel
import MathProofs.HasseJump.BagLeafWeaveAttach

/-! # Reconstructing a common bag and seen set from arbitrary inputs

Two joint regions can meet in a local name or in a private name of
the same input. This suffices for all three linkedness conditions.
The capacity and the outgoing charge use the original slot loads,
even after independent expansions and removal of hidden branches.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Interior.Weave

structure Site (m n : ℕ) where
  area : Area n
  out : Area n
  side : Fin m → Area n
  apart : Apart area side
  sub : out ⊆ area

structure Label (m n : ℕ) where
  bag : Area n
  seen : Area n
  slot : Fin m → Slot n
  target : Target n

variable {m n k : ℕ} {c : Site m n} {v : Label m n}
  {B C E : Area n} {u w : Fin m → Area n} {i : Fin m}
  {a : Fin m → Slot n} {g : Fin m → GuideTree n}

def Site.adh (c : Site m n) (i : Fin m) := c.side i ∩ c.area

def Site.total (c : Site m n) := region c.area c.side

theorem mem_region {x : Fin n} :
    x ∈ region B u ↔ x ∈ B ∨ ∃ j, x ∈ u j := by
  simp only [region,mem_union,mem_biUnion,mem_univ,true_and]

theorem local_le (B : Area n) (u : Fin m → Area n) : B ⊆ region B u :=
  subset_union_left

theorem side_le (B : Area n) (u : Fin m → Area n) (i : Fin m) : u i ⊆ region B u :=
  fun _ h => mem_region.mpr (.inr ⟨i,h⟩)

structure Face (c : Site m n) (B : Area n) (u : Fin m → Area n) : Prop where
  sub : B ⊆ c.area
  inside : ∀ i, u i ⊆ c.side i
  shared : ∀ i, u i ∩ c.area ⊆ B

theorem Face.restrict (f : Face c B u) (sub : E ⊆ c.area) : region B u ∩ E = B ∩ E := by
  refine Subset.antisymm ?_ (inter_subset_inter (local_le _ _) subset_rfl)
  intro x h
  obtain ⟨p,q⟩ := mem_inter.mp h
  refine mem_inter.mpr ⟨?_,q⟩
  rcases mem_region.mp p with l | ⟨i,r⟩
  · exact l
  exact f.shared i (mem_inter.mpr ⟨r,sub q⟩)

theorem Face.cross (f : Face c B u) (t : Face c C w)
    (l : B ∩ C ⊆ E) (s : ∀ i, u i ∩ w i ⊆ E) : region B u ∩ region C w ⊆ E := by
  intro x h
  obtain ⟨p,q⟩ := mem_inter.mp h
  by_cases loc : x ∈ c.area
  · have a := mem_inter.mpr ⟨p,loc⟩
    have b := mem_inter.mpr ⟨q,loc⟩
    rw [f.restrict subset_rfl] at a
    rw [t.restrict subset_rfl] at b
    exact l (mem_inter.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp b).1⟩)
  obtain ⟨i,p⟩ := (mem_region.mp p).resolve_left fun a => loc (f.sub a)
  obtain ⟨j,q⟩ := (mem_region.mp q).resolve_left fun a => loc (t.sub a)
  by_cases eq : i = j
  · subst j
    exact s i (mem_inter.mpr ⟨p,q⟩)
  exact (loc (c.apart i j eq (mem_inter.mpr ⟨f.inside i p,t.inside j q⟩))).elim

def rootsOf (g : Fin m → GuideTree n) (i : Fin m) := (g i).bag

def namesOf (g : Fin m → GuideTree n) (i : Fin m) := (g i).names

def Label.root (v : Label m n) (g : Fin m → GuideTree n) := region v.bag (rootsOf g)

def Label.names (v : Label m n) (g : Fin m → GuideTree n) := region v.seen (namesOf g)

def Label.debt (v : Label m n) (S : Area n) :=
  (v.bag \ S).card + ∑ i, load (v.slot i)

structure Valid (c : Site m n) (k : ℕ) (v : Label m n) : Prop where
  bag : v.bag ⊆ v.seen
  seen : v.seen ⊆ c.area
  face : ∀ i, (body (v.slot i)).mask ⊆ v.bag
  view : ∀ i, (body (v.slot i)).boundary ⊆ v.seen
  fit : v.bag.card + ∑ i, load (v.slot i) ≤ k+1

structure Frame (c : Site m n) (k : ℕ) (v : Label m n) (g : Fin m → GuideTree n) : Prop where
  valid : Valid c k v
  root : Face c v.bag (rootsOf g)
  names : Face c v.seen (namesOf g)
  cost : ∀ i, ((g i).bag \ c.area).card ≤ load (v.slot i)

theorem read_face {p q : Slot n} (h : Reads p q) :
    (body q).mask = (body p).mask ∧ (body q).boundary = (body p).boundary ∧
      load (some (body q)) = load p := by
  cases h with
  | off => exact ⟨rfl,rfl,rfl⟩
  | on e => exact ⟨e.regions.1,e.regions.2,by cases e <;> rfl⟩

theorem frame (ok : Valid c k v) (s : ∀ i, Reads (v.slot i) (a i))
    (f : inputs c.side c.adh k a g) : Frame c k v g := by
  refine ⟨ok,⟨ok.bag.trans ok.seen,fun i => (g i).bag_subset_names.trans (f i).2.2,?_⟩,
    ⟨ok.seen,fun i => (f i).2.2,?_⟩,?_⟩
  · intro i
    have sub : (g i).bag ⊆ c.side i := (g i).bag_subset_names.trans (f i).2.2
    have h := (mem_filter.mp (supplied_choice (f i).1)).2.1
    rw [(read_face (s i)).1] at h
    exact (subset_inter inter_subset_left
      (subset_inter (inter_subset_left.trans sub) inter_subset_right)).trans
        (h.le.trans (ok.face i))
  · intro i
    have h := boundary (f i).1
    rw [(read_face (s i)).2.1] at h
    exact (subset_inter inter_subset_left
      (subset_inter (inter_subset_left.trans (f i).2.2) inter_subset_right)).trans
        (h.le.trans (ok.view i))
  intro i
  have h := (mem_filter.mp (supplied_choice (f i).1)).2.2.1
  rw [(read_face (s i)).2.2] at h
  exact (card_le_card (sdiff_subset_sdiff subset_rfl inter_subset_right)).trans h

theorem Frame.choice {j : ℕ} (f : Frame c k v g) (le : v.debt c.out ≤ j) :
    v.root g ∈ Leaf.choices c.total c.out k (v.bag ∩ c.out) j := by
  let A := fun (i : Fin m) (_ : ℕ) => (g i).bag
  have blk : Block c.area v.bag c.side (fun _ => 0) (fun i => load (v.slot i)) A :=
    ⟨f.root.sub,c.apart,fun i _ _ => f.root.inside i,fun i _ _ => f.root.shared i,
      fun i _ _ => f.cost i,fun _ _ _ _ _ _ _ => inter_subset_left⟩
  have lim := blk.charge 0 ∅
  rw [sdiff_empty,sdiff_empty] at lim
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,f.root.restrict c.sub,
    (blk.charge 0 c.out).trans le,lim.trans f.valid.fit⟩
  intro x h
  rcases mem_region.mp h with a | ⟨i,r⟩
  · exact local_le _ _ (f.root.sub a)
  exact side_le _ _ i (f.root.inside i r)

end HasseJump.Frontier.Detour.Leaf.Port.Many
