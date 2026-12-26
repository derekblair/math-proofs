import MathProofs.HasseJump.CliqueJoin

/-! # Orienting an undirected Hasse expression on four times the palette

The compiler takes the actual directed relation as a separate input.
Input links contribute no instructions. At every union we consult all
final cross contacts, even those added by links far above that union.
-/

namespace HasseJump.Clique
open HasseTreedepth Term

variable {V K : Type}

def palette (k : ℕ) : List (Hue (Fin k)) :=
  (List.finRange k).product ([false,true].product [false,true])

theorem palette_all {k : ℕ} (q : Hue (Fin k)) : q ∈ palette k := by
  rcases q with ⟨i,a,b⟩
  cases a <;> cases b <;> simp [palette,List.mem_product]

theorem palette_length (k : ℕ) : (palette k).length = 4*k := by
  simp [palette,List.length_product,Nat.mul_comm]

theorem palette_card (k : ℕ) : Fintype.card (Hue (Fin k)) = 4*k := by
  simp only [Hue,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

variable [DecidableEq K]

def changeName (i j : K) (q : Hue K) : Hue K := (recode i j q.1,q.2)

theorem change_idem (i j : K) (q : Hue K) :
    changeName i j (changeName i j q) = changeName i j q := by
  by_cases h : q.1 = i
  · by_cases e : j = i
    · subst j
      simp [changeName,recode,h]
    · simp [changeName,recode,h,e]
  · simp [changeName,recode,h]

variable [DecidableEq V] [Fintype V]

def directedTerm (D : V → V → Prop) [DecidableRel D] (ks : List (Hue K)) :
    Term V K → Bool → Term V (Hue K)
  | .empty i, s => .empty (i,s,false)
  | .leaf x i, s => .leaf x (i,s,sends D {x} x)
  | .fork l r, s => finish D ks s (.fork (directedTerm D ks l false) (directedTerm D ks r true))
  | .paint i j t, s => paints (changeName i j) ks (directedTerm D ks t s)
  | .link _ _ t, s => directedTerm D ks t s

theorem convert_tracks {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    {ks : List (Hue K)} (all : ∀ a, a ∈ ks) (t : Term V K)
    (ctx : t.Context false (und (Covers lt))) (s : Bool) :
    Tracks (Covers lt) t s (directedTerm (Covers lt) ks t s) := by
  induction t generalizing s with
  | empty i =>
    rw [directedTerm]
    refine ⟨trivial,rfl,?_,?_⟩
    · simp [verts]
    · simp [verts]
  | leaf x i =>
    rw [directedTerm]
    refine ⟨trivial,rfl,?_,?_⟩
    · simp [verts,color]
    · intro a ha b hb
      rw [verts,Finset.mem_singleton] at ha hb
      subst a
      subst b
      exact iff_of_false id (fun h => irrefl_of lt x h.1)
  | fork l r il ir =>
    rw [directedTerm]
    exact (fork_ready ctx (il (s := false) ctx.left) (ir (s := true) ctx.right)).finish all s
  | paint i j t ih =>
    have child := ih (s := s) ctx.paint
    have step := paints_spec _ (change_idem i j) ks all _ child.valid
    rw [directedTerm]
    refine ⟨step.valid,step.support.trans child.support,?_,?_⟩
    · intro x hx
      exact (step.colors x).trans (congrArg (changeName i j) (child.colors x hx))
    · intro x hx y hy
      exact (step.arcs x y).trans (child.arcs x hx y hy)
  | link i j t ih =>
    rw [directedTerm]
    have child := ih (s := s) ctx.link
    exact ⟨child.valid,child.support,child.colors,child.arcs⟩

theorem convert_nodes (D : V → V → Prop) [DecidableRel D]
    (ks : List (Hue K)) (t : Term V K) (s : Bool) :
    (directedTerm D ks t s).nodes ≤ t.nodes * (ks.length + 1)^2 := by
  have factor : (ks.length + 1)^2 = ks.length * ks.length + 2 * ks.length + 1 := by ring
  rw [factor]
  induction t generalizing s with
  | empty i => rw [directedTerm,nodes,nodes,one_mul]; omega
  | leaf x i => rw [directedTerm,nodes,nodes,one_mul]; omega
  | fork l r il ir =>
    rw [directedTerm]
    apply (finish_nodes D ks s (.fork (directedTerm D ks l false)
      (directedTerm D ks r true))).trans
    rw [nodes,nodes,Nat.add_mul,Nat.add_mul,one_mul]
    have left := il false
    have right := ir true
    omega
  | paint i j t ih =>
    rw [directedTerm]
    apply (nodes_paints (changeName i j) ks (directedTerm D ks t s)).trans
    rw [nodes,Nat.add_mul,one_mul]
    have child := ih s
    omega
  | link i j t ih =>
    rw [directedTerm,nodes,Nat.add_mul]
    exact (ih s).trans (Nat.le_add_right _ _)

def orient {k : ℕ} (lt : V → V → Prop) [DecidableRel lt] (t : Term V (Fin k)) :=
  directedTerm (Covers lt) (palette k) t false

/-- The resulting syntax has the original vertex names and base colours.
Every operation is an ordinary clique-width instruction. -/
theorem orient_correct {k : ℕ} {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    {t : Term V (Fin k)} (h : t.Presents false (und (Covers lt))) :
    (orient lt t).Presents true (Covers lt) ∧
    (∀ x, (orient lt t).color x = (t.color x,false,false)) ∧
    (orient lt t).nodes ≤ t.nodes * (4*k+1)^2 := by
  have ok : Tracks (Covers lt) t false (orient lt t) :=
    convert_tracks palette_all t h.context false
  refine ⟨⟨ok.valid,?_,fun x y => ok.arcs x (h.2.1 x) y (h.2.1 y)⟩,?_,?_⟩
  · rw [ok.support]
    exact h.2.1
  · intro x
    rw [ok.colors x (h.2.1 x)]
    simp [sends,h.2.1]
  · simpa only [orient,palette_length] using convert_nodes (Covers lt) (palette k) t false

end HasseJump.Clique
