import URMJoinForest

namespace URMForestLift.Reduction
open Finset
variable {E V W : Type} {g r : Tree E V}

theorem Tree.data_eq (v : g.vertices = r.vertices) (e : g.edges = r.edges)
    (p : g.ends = r.ends) : g = r := by
  cases g with
  | mk a b c _ _ =>
    cases r with
    | mk d f k _ _ =>
      change a = d at v
      change b = f at e
      change c = k at p
      subst d f k
      rfl

variable [LinearOrder V] {u x : V} {b : Finset V}

/-- The new terminal has no occurrences. The ambient endpoint function,
including its values off the edge set, stays unchanged. -/
def Tree.withTerminal (g : Tree E V) (u : V) : Tree E V where
  vertices := insert u g.vertices
  edges := g.edges
  ends := g.ends
  inside i hi := ⟨mem_insert_of_mem (g.inside i hi).1,mem_insert_of_mem (g.inside i hi).2⟩
  bridge := g.bridge

theorem Tree.terminal_private (hu : u ∉ g.vertices) (b : Finset V) :
    (g.withTerminal u).vertices \ insert u b = g.vertices \ b := by
  ext v
  simp only [Tree.withTerminal,mem_sdiff,mem_insert]
  grind

theorem Tree.terminal_erase (hu : u ∉ g.vertices) (hx : x ∈ g.vertices) :
    (g.withTerminal u).vertices.erase x = insert u (g.vertices.erase x) := by
  have ne : x ≠ u := fun e => hu (e ▸ hx)
  ext v
  simp only [Tree.withTerminal,mem_erase,mem_insert]
  grind

theorem Tree.terminal_candidates (hu : u ∉ g.vertices) (b : Finset V) :
    candidates (g.withTerminal u) (insert u b) = candidates g b := by
  unfold candidates
  rw [Tree.terminal_private hu] <;> rfl

theorem Tree.terminal_choice (hu : u ∉ g.vertices) (hc : (candidates g b).Nonempty)
    (hx : x = (candidates g b).min' hc) :
    x ∈ g.vertices ∧ ∃ a : (candidates (g.withTerminal u) (insert u b)).Nonempty,
      x = (candidates (g.withTerminal u) (insert u b)).min' a := by
  have mem : x ∈ candidates g b := hx.symm ▸ min'_mem _ hc
  refine ⟨(mem_sdiff.mp (mem_filter.mp mem).1).1,?_⟩
  rw [Tree.terminal_candidates hu]
  exact ⟨hc,hx⟩

variable [LinearOrder E] [LinearOrder W] {w : E → W} {l : List (V × Option E)}

/-- A fresh isolated terminal changes neither the least eligible vertex
nor the strongest incidence at any stage of the deterministic trace. -/
theorem Trace.withTerminal (tr : Trace w b g l r) (hu : u ∉ g.vertices) :
    Trace w (insert u b) (g.withTerminal u) l (r.withTerminal u) := by
  induction tr with
  | stop h =>
    exact .stop (by rw [Tree.terminal_candidates hu]; exact h)
  | @alone t x l r hc hx h tail ih =>
    obtain ⟨mem,a,pick⟩ := Tree.terminal_choice hu hc hx
    refine .alone a pick h ?_
    have eq : isolate (t.withTerminal u) x h = (isolate t x h).withTerminal u :=
      Tree.data_eq (Tree.terminal_erase (g := t) hu mem) rfl rfl
    rw [eq]
    exact ih (fun hit => hu (mem_erase.mp hit).2)
  | @step t x y i l r hc hx h best hi ends tail ih =>
    obtain ⟨mem,a,pick⟩ := Tree.terminal_choice hu hc hx
    refine .step a pick h best hi ends ?_
    have eq : contract (t.withTerminal u) i hi x y ends =
        (contract t i hi x y ends).withTerminal u :=
      Tree.data_eq (Tree.terminal_erase (g := t) hu mem) rfl rfl
    rw [eq]
    exact ih (fun hit => hu (mem_erase.mp hit).2)

def Compression.withTerminal (c : Compression w b g) (hu : u ∉ g.vertices)
    {d : Finset V} (eq : d = insert u b) : Compression w d (g.withTerminal u) :=
  let done : ¬ (candidates (c.tree.withTerminal u) d).Nonempty := by
    rw [eq,Tree.terminal_candidates (show u ∉ c.tree.vertices from
      fun hit => hu (c.trace.vertices_subset hit))]
    exact c.done
  let bag : d ⊆ (c.tree.withTerminal u).vertices := by
    rw [eq]
    exact insert_subset_insert u c.bag
  ⟨c.log,c.tree.withTerminal u,by rw [eq]; exact c.trace.withTerminal hu,bag,done,small _ _ done⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Tree.data_eq
#print axioms URMForestLift.Reduction.Tree.terminal_private
#print axioms URMForestLift.Reduction.Tree.terminal_erase
#print axioms URMForestLift.Reduction.Tree.terminal_candidates
#print axioms URMForestLift.Reduction.Tree.terminal_choice
#print axioms URMForestLift.Reduction.Trace.withTerminal
