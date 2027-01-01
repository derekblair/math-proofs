import MathProofs.HasseJump.BagProfileReduce
import MathProofs.HasseJump.BagProfileMarkCut

/-! # Lifting a load path to the objects that carry its loads

The columns of a grid path are pairs. Their projections repeat
individual objects, even when adjacent objects have the same load.
This distinction matters for keeping vertex occurrences connected.
-/

namespace HasseJump.Frontier.Profile

namespace Mark

variable {α β : Type}
variable {xs us : List α}

theorem Copies.mem_iff (h : Copies xs us) (x : α) : x ∈ us ↔ x ∈ xs := by
  induction h with
  | nil => exact Iff.rfl
  | step _ ih => simp only [List.mem_cons,ih]
  | more _ ih => rw [List.mem_cons,ih,List.mem_cons]; tauto

theorem Copies.map (h : Copies xs us) (f : α → β) :
    Copies (xs.map f) (us.map f) := by
  induction h with
  | nil => exact .nil
  | step _ ih => exact .step ih
  | more _ ih => exact .more ih

end Mark

namespace Block

/-- After leaving a bag containing the vertex, it cannot return. -/
def initial : List Prop → Prop
  | [] => True
  | p :: ps => (¬p → ∀ q ∈ ps, ¬q) ∧ initial ps

/-- The true positions form a possibly empty interval. -/
def interval : List Prop → Prop
  | [] => True
  | p :: ps => (p → initial ps) ∧ interval ps

end Block

namespace Mark

theorem Copies.initial {ps qs : List Prop} (h : Copies ps qs)
    (ok : Block.initial ps) : Block.initial qs := by
  induction h with
  | nil => exact ok
  | step c ih =>
    exact ⟨fun no q mem => ok.1 no q ((c.mem_iff q).mp mem),ih ok.2⟩
  | more c ih =>
    refine ⟨?_,ih ok⟩
    intro no q mem
    rcases List.mem_cons.mp ((c.mem_iff q).mp mem) with rfl | m
    · exact no
    · exact ok.1 no q m

theorem Copies.interval {ps qs : List Prop} (h : Copies ps qs)
    (ok : Block.interval ps) : Block.interval qs := by
  induction h with
  | nil => exact ok
  | step c ih => exact ⟨fun p => c.initial (ok.1 p),ih ok.2⟩
  | more c ih =>
    refine ⟨fun p => c.initial ⟨fun no => False.elim (no p),ok.1 p⟩,ih ok⟩

end Mark

namespace Block
open Mark

variable {α β : Type} {xs : List α} {ys : List β}

/-- An alignment of *objects*, retaining the positive run witnesses. -/
structure Grid (xs : List α) (ys : List β) (ps : List (α × β)) : Prop where
  first : Copies xs (ps.map Prod.fst)
  second : Copies ys (ps.map Prod.snd)
  bound : ps.length ≤ xs.length + ys.length

variable {ps : List (α × β)}

theorem Grid.mem (g : Grid xs ys ps) {p : α × β} (hp : p ∈ ps) :
    p.1 ∈ xs ∧ p.2 ∈ ys :=
  ⟨(g.first.mem_iff _).mp (List.mem_map.mpr ⟨p,hp,rfl⟩),
   (g.second.mem_iff _).mp (List.mem_map.mpr ⟨p,hp,rfl⟩)⟩

theorem Grid.left (g : Grid xs ys ps) {x : α} (hx : x ∈ xs) : ∃ y, (x,y) ∈ ps := by
  obtain ⟨⟨a,b⟩,hm,eq⟩ := List.mem_map.mp ((g.first.mem_iff x).mpr hx)
  change a = x at eq
  exact ⟨b,eq ▸ hm⟩

theorem Grid.right (g : Grid xs ys ps) {y : β} (hy : y ∈ ys) : ∃ x, (x,y) ∈ ps := by
  obtain ⟨⟨a,b⟩,hm,eq⟩ := List.mem_map.mp ((g.second.mem_iff y).mpr hy)
  change b = y at eq
  exact ⟨a,eq ▸ hm⟩

def loads (f : α → ℕ) (g : β → ℕ) (ps : List (α × β)) :=
  ps.map fun p => f p.1 + g p.2

variable {a b s : List ℕ}

/-- Each one-sided advance repeats the object on the stationary side.
No lookup by load, hence no injectivity of either load function, is used. -/
theorem grid_of_path (f : α → ℕ) (g : β → ℕ) (path : SumPath a b s)
    (hx : xs.map f = a) (hy : ys.map g = b) :
    ∃ ps, Grid xs ys ps ∧ loads f g ps = s := by
  induction path generalizing xs ys with
  | nil =>
    cases xs with
    | cons => cases hx
    | nil =>
      cases ys with
      | cons => cases hy
      | nil => exact ⟨[],⟨.nil,.nil,le_rfl⟩,rfl⟩
  | step _ ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
        rw [List.map_cons] at hx hy
        obtain ⟨u,v⟩ := List.cons.inj hx
        obtain ⟨w,z⟩ := List.cons.inj hy
        obtain ⟨ps,grid,e⟩ := ih v z
        refine ⟨(x,y) :: ps,⟨.step grid.first,.step grid.second,?_⟩,?_⟩
        · have := grid.bound
          simp only [List.length_cons]
          omega
        · simp only [loads,List.map_cons] at e ⊢
          rw [u,w,e]
  | left _ ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
        rw [List.map_cons] at hx hy
        obtain ⟨u,v⟩ := List.cons.inj hx
        have w := (List.cons.inj hy).1
        obtain ⟨ps,grid,e⟩ := ih (ys := y :: ys) v hy
        refine ⟨(x,y) :: ps,⟨.step grid.first,.more grid.second,?_⟩,?_⟩
        · have := grid.bound
          simp only [List.length_cons] at this ⊢
          omega
        · simp only [loads,List.map_cons] at e ⊢
          rw [u,w,e]
  | right _ ih =>
    cases xs with
    | nil => cases hx
    | cons x xs =>
      cases ys with
      | nil => cases hy
      | cons y ys =>
        rw [List.map_cons] at hx hy
        have u := (List.cons.inj hx).1
        obtain ⟨w,z⟩ := List.cons.inj hy
        obtain ⟨ps,grid,e⟩ := ih (xs := x :: xs) hx z
        refine ⟨(x,y) :: ps,⟨.more grid.first,.step grid.second,?_⟩,?_⟩
        · have := grid.bound
          simp only [List.length_cons] at this ⊢
          omega
        · simp only [loads,List.map_cons] at e ⊢
          rw [u,w,e]

/-- Realize a successful table entry directly on the unshortened inputs.
The real path is bounded by the *sum* of their lengths. -/
theorem lift_sums {k : ℕ} {f : α → ℕ} {g : β → ℕ}
    (hx : Below (xs.map f) a) (hy : Below (ys.map g) b) (hit : s ∈ sums k a b) :
    ∃ ps, Grid xs ys ps ∧ Below (loads f g ps) (reduce s) ∧
      ∀ t ∈ loads f g ps, t ≤ k := by
  obtain ⟨t,ok,le⟩ := sums_replace hx hy hit
  obtain ⟨path,cap⟩ := mem_sums.mp ok
  obtain ⟨ps,grid,e⟩ := grid_of_path f g path (xs := xs) (ys := ys) rfl rfl
  refine ⟨ps,grid,?_⟩
  rw [e]
  exact ⟨le.trans (reduce_spec s).1.1,cap⟩

end Block
end HasseJump.Frontier.Profile
