import MathProofs.HasseJump.BagProfileBlock

/-! # A join witness on a retained path

Intersecting any two opposite bags gives the fixed boundary mask.
In particular a vertex seen on both sides occurs everywhere. Each
other vertex inherits its interval from just one side.
-/

namespace HasseJump.Frontier.Profile.Block
open Finset

variable {V : Type} [DecidableEq V]
variable {M : Finset V} {xs ys zs : List (Finset V)} {ps : List (Finset V × Finset V)}

/-- Equal boundary masks and disjoint interiors, across *all* pairs. -/
def Shared (M : Finset V) (xs ys : List (Finset V)) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, x ∩ y = M

def Connected (xs : List (Finset V)) : Prop :=
  ∀ v : V, interval (xs.map fun x => v ∈ x)

def Contains (xs zs : List (Finset V)) : Prop :=
  ∀ x ∈ xs, ∃ z ∈ zs, x ⊆ z

def bags (ps : List (Finset V × Finset V)) :=
  ps.map fun p => p.1 ∪ p.2

def load (M x : Finset V) := x.card - M.card

theorem Grid.contains (g : Grid xs ys ps) :
    Contains xs (bags ps) ∧ Contains ys (bags ps) := by
  constructor
  · intro x hx
    obtain ⟨y,mem⟩ := g.left hx
    exact ⟨x ∪ y,List.mem_map.mpr ⟨(x,y),mem,rfl⟩,fun _ h => mem_union.mpr (.inl h)⟩
  intro y hy
  obtain ⟨x,mem⟩ := g.right hy
  exact ⟨x ∪ y,List.mem_map.mpr ⟨(x,y),mem,rfl⟩,fun _ h => mem_union.mpr (.inr h)⟩

/-- Every old edge witness survives, including a diagonal witness for a vertex. -/
theorem Contains.pair (h : Contains xs zs) {u v : V}
    (old : ∃ x ∈ xs, u ∈ x ∧ v ∈ x) : ∃ z ∈ zs, u ∈ z ∧ v ∈ z := by
  obtain ⟨x,m,a,b⟩ := old
  obtain ⟨z,n,sub⟩ := h x m
  exact ⟨z,n,sub a,sub b⟩

theorem Grid.connected (g : Grid xs ys ps) (both : Shared M xs ys)
    (cx : Connected xs) (cy : Connected ys) : Connected (bags ps) := by
  intro v
  by_cases seen : ∃ x ∈ xs, v ∈ x
  · obtain ⟨x,hx,hv⟩ := seen
    have eq : ((bags ps).map fun z => v ∈ z) =
        ((ps.map Prod.fst).map fun z => v ∈ z) := by
      rw [bags,List.map_map,List.map_map]
      apply List.map_congr_left
      intro p hp
      obtain ⟨a,b⟩ := g.mem hp
      apply propext
      change v ∈ p.1 ∪ p.2 ↔ v ∈ p.1
      rw [mem_union]
      refine ⟨fun h => h.elim id ?_,Or.inl⟩
      intro h
      have hm : v ∈ M := by
        rw [← both x hx p.2 b]
        exact mem_inter.mpr ⟨hv,h⟩
      rw [← both p.1 a p.2 b] at hm
      exact (mem_inter.mp hm).1
    rw [eq]
    exact (g.first.map (fun z => v ∈ z)).interval (cx v)
  have eq : ((bags ps).map fun z => v ∈ z) =
      ((ps.map Prod.snd).map fun z => v ∈ z) := by
    rw [bags,List.map_map,List.map_map]
    apply List.map_congr_left
    intro p hp
    apply propext
    change v ∈ p.1 ∪ p.2 ↔ v ∈ p.2
    rw [mem_union]
    exact ⟨fun h => h.resolve_left fun m => seen ⟨_,(g.mem hp).1,m⟩,Or.inr⟩
  rw [eq]
  exact (g.second.map (fun z => v ∈ z)).interval (cy v)

theorem Grid.mask (g : Grid xs ys ps) (both : Shared M xs ys) :
    ∀ z ∈ bags ps, M ⊆ z := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  obtain ⟨a,b⟩ := g.mem hp
  rw [← both p.1 a p.2 b]
  exact fun _ h => mem_union.mpr (.inl (mem_inter.mp h).1)

/-- Interior loads add exactly, with the common mask counted only once. -/
theorem Grid.loads_eq (g : Grid xs ys ps) (both : Shared M xs ys) :
    (bags ps).map (load M) = loads (load M) (load M) ps := by
  rw [bags,List.map_map,loads]
  apply List.map_congr_left
  intro p hp
  obtain ⟨a,b⟩ := g.mem hp
  have eq := both p.1 a p.2 b
  have count := card_union_add_card_inter p.1 p.2
  have l := card_le_card (show p.1 ∩ p.2 ⊆ p.1 from inter_subset_left)
  have r := card_le_card (show p.1 ∩ p.2 ⊆ p.2 from inter_subset_right)
  rw [eq] at count l r
  change (p.1 ∪ p.2).card - M.card = p.1.card - M.card + (p.2.card - M.card)
  omega

/-- A real path realizing a stored (possibly shortened) load word. -/
structure Witness (M : Finset V) (k : ℕ) (xs : List (Finset V)) (a : List ℕ) : Prop where
  connected : Connected xs
  mask : ∀ x ∈ xs, M ⊆ x
  small : ∀ x ∈ xs, x.card ≤ M.card + k
  below : Below (xs.map (load M)) a

variable {k : ℕ} {a b s : List ℕ}

/-- A successful enumerated join has a witness directly on the two
input paths. No extra length charge for the repeated load cells. -/
theorem realize (both : Shared M xs ys) (cx : Connected xs) (cy : Connected ys)
    (hx : Below (xs.map (load M)) a) (hy : Below (ys.map (load M)) b)
    (hit : s ∈ sums k a b) :
    ∃ ps, Grid xs ys ps ∧ Witness M k (bags ps) (reduce s) ∧
      Contains xs (bags ps) ∧ Contains ys (bags ps) ∧
      (bags ps).length ≤ xs.length + ys.length := by
  obtain ⟨ps,g,le,cap⟩ := lift_sums hx hy hit
  rw [← g.loads_eq both] at le cap
  refine ⟨ps,g,⟨g.connected both cx cy,g.mask both,?_,le⟩,
    g.contains.1,g.contains.2,?_⟩
  · intro z hz
    have bound := cap (load M z) (List.mem_map.mpr ⟨z,hz,rfl⟩)
    unfold load at bound
    omega
  rw [bags,List.length_map]
  exact g.bound

end HasseJump.Frontier.Profile.Block
