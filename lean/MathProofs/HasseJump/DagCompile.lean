import MathProofs.HasseJump.DagJoin
import MathProofs.HasseJump.LinearPins

/-! # Directed transitive reduction on the original cut tree

The induction takes the reachability order of the whole term as input.
In particular it never recomputes reachability on an induced subgraph.
-/

namespace HasseJump.Clique.Dag
open HasseTreedepth Term

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V]

def assemble (xs : List V) (lt : V → V → Prop) [DecidableRel lt] :
    Term V K → Bool → Term V (Label K)
  | .empty i, s => .empty (some s,i,∅,∅)
  | .leaf x i, s => .leaf x (some s,profile lt (.leaf x i) x)
  | .link _ _ t, s => assemble xs lt t s
  | .paint i j t, s => assign xs lt (.paint i j t) s (assemble xs lt t s)
  | .fork l r, s =>
    let w := fork (assemble xs lt l false) (assemble xs lt r true)
    assign xs lt (.fork l r) s (links (rectangles xs (Covers lt) w) w)

variable {xs : List V} {lt : V → V → Prop} [DecidableRel lt] {D : V → V → Prop}

theorem assemble_spec [IsStrictOrder V lt] (all : ∀ x, x ∈ xs)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y)
    (t : Term V K) (ctx : t.Context true D) (s : Bool) :
    Compiled lt t s (assemble xs lt t s) := by
  induction t generalizing s with
  | empty i =>
    rw [assemble]
    refine ⟨trivial,rfl,?_,?_⟩ <;> simp [verts]
  | leaf x i =>
    rw [assemble]
    refine ⟨trivial,rfl,?_,?_⟩
    · intro y hy
      rw [verts,Finset.mem_singleton] at hy
      subst y
      rfl
    · intro a ha b hb
      rw [verts,Finset.mem_singleton] at ha hb
      subst a
      subst b
      exact iff_of_false id (fun h => irrefl_of lt x h.1)
  | link i j t ih =>
    have h := ih (s := s) ctx.link
    rw [assemble]
    exact ⟨h.valid,h.support,h.colors,h.arcs⟩
  | paint i j t ih =>
    rw [assemble]
    exact ((ih (s := s) ctx.paint).paint_pending reach ctx.paint.outside i j).assign_spec all s
  | fork l r il ir =>
    rw [assemble]
    have h := split_fork reach ctx (il (s := false) ctx.left) (ir (s := true) ctx.right)
    exact (h.join all).assign_spec all s

theorem assemble_cuts (xs : List V) (lt : V → V → Prop) [DecidableRel lt]
    (t : Term V K) (s : Bool) : cuts (assemble xs lt t s) = cuts t := by
  induction t generalizing s with
  | empty i => rfl
  | leaf x i => rfl
  | link i j t ih => exact ih s
  | paint i j t ih => rw [assemble,assign,route_cuts,cuts,ih]
  | fork l r il ir => simp only [assemble,assign,route_cuts,cuts_links,cuts,il,ir]

omit [DecidableEq V] [Fintype V] in
private theorem linear_paints {w : Term V K} (h : Linear w) (f : K → K) (ks : List K) :
    Linear (paints f ks w) := by
  induction ks with
  | nil => exact h
  | cons i ks ih =>
    simp only [paints]
    split
    · exact ih
    · exact ih.rename _ _

omit [Fintype V] in
private theorem linear_assign (xs : List V) (lt : V → V → Prop) [DecidableRel lt]
    (t : Term V K) (s : Bool) {w : Term V (Label K)} (h : Linear w) :
    Linear (assign xs lt t s w) := by
  unfold assign route pass
  apply linear_paints
  exact linear_paints h _ _

theorem assemble_linear (xs : List V) (lt : V → V → Prop) [DecidableRel lt]
    {t : Term V K} (h : Linear t) (s : Bool) : Linear (assemble xs lt t s) := by
  induction h generalizing s with
  | seed i => exact .seed _
  | add h x i ih =>
    simp only [assemble]
    apply linear_assign
    exact ((ih false).add _ _).batch _
  | rename h i j ih =>
    rw [assemble]
    exact linear_assign _ _ _ _ (ih s)
  | join h i j ih => exact ih s

theorem assemble_nodes [Fintype K] (xs : List V) (lt : V → V → Prop) [DecidableRel lt]
    (t : Term V K) (s : Bool) :
    (assemble xs lt t s).nodes ≤ t.nodes * (min xs.length (Fintype.card (Label K)) + 1)^2 := by
  let m := min xs.length (Fintype.card (Label K))
  have factor : (m+1)^2 = m*m + 2*m + 1 := by ring
  change _ ≤ t.nodes * (m+1)^2
  rw [factor]
  induction t generalizing s with
  | empty i => rw [assemble,nodes,nodes,one_mul]; omega
  | leaf x i => rw [assemble,nodes,nodes,one_mul]; omega
  | link i j t ih =>
    rw [assemble,nodes,Nat.add_mul]
    exact (ih s).trans (Nat.le_add_right _ _)
  | paint i j t ih =>
    rw [assemble,assign]
    apply (route_nodes xs _ s (assemble xs lt t s)).trans
    rw [nodes,Nat.add_mul,one_mul]
    have child := ih s
    change (assemble xs lt t s).nodes + 2*m ≤ _
    omega
  | fork l r il ir =>
    let w := fork (assemble xs lt l false) (assemble xs lt r true)
    have bound : (rectangles xs (Covers lt) w).length ≤ m*m :=
      rectangles_length xs (Covers lt) w
    rw [nodes,Nat.add_mul,Nat.add_mul,one_mul,assemble]
    change (assign xs lt (.fork l r) s (links (rectangles xs (Covers lt) w) w)).nodes ≤ _
    unfold assign
    apply (route_nodes xs _ s (links (rectangles xs (Covers lt) w) w)).trans
    rw [nodes_links]
    have left := il false
    have right := ir true
    change (assemble xs lt l false).nodes + (assemble xs lt r true).nodes + 1 +
      (rectangles xs (Covers lt) w).length + 2*m ≤ _
    omega

theorem reduce_correct [IsStrictOrder V lt] {t : Term V K} (all : ∀ x, x ∈ xs)
    (reach : ∀ x y, lt x y ↔ Relation.TransGen D x y) (h : t.Presents true D) :
    (assemble xs lt t false).Presents true (Covers lt) ∧
    (assemble xs lt t false).Presents false (und (Covers lt)) := by
  have ok := assemble_spec all reach t h.context false
  have support : ∀ x, x ∈ (assemble xs lt t false).verts := by
    rw [ok.support]
    exact h.2.1
  have arcs := fun x y => ok.arcs x (h.2.1 x) y (h.2.1 y)
  refine ⟨⟨ok.valid,support,arcs⟩,ok.valid,support,?_⟩
  intro x y
  rw [symmetric_read,arcs,arcs,und]

end HasseJump.Clique.Dag
