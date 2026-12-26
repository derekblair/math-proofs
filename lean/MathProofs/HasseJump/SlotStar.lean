import MathProofs.HasseJump.SlotLeaves
import MathProofs.HasseJump.CliqueTerm

/-! # Replacing a vertex by a directed star with private leaves

The old colour remains on the centre. Only the fresh leaf ever has
the temporary colour. Every other new vertex has the retired colour.
-/

namespace HasseJump.Clique.Slots
open Term Finset

variable {V W K : Type}

abbrev Paint (K : Type) := K ⊕ Bool
abbrev Tree (V W K : Type) := Term (V ⊕ W) (Paint K)

def addLeaf (i : K) (w : W) (d : Bool) (t : Tree V W K) : Tree V W K :=
  let u := fork t (.leaf (.inr w) (.inr false))
  paint (.inr false) (.inr true)
    (if d then link (.inl i) (.inr false) u else link (.inr false) (.inl i) u)

def star (owner : W → V × Bool) (x : V) (i : K) : List W → Tree V W K
  | [] => .leaf (.inl x) (.inl i)
  | w :: ws => addLeaf i w (owner w).2 (star owner x i ws)

def shade (c : V → K) : V ⊕ W → Paint K
  | .inl x => .inl (c x)
  | .inr _ => .inr true

def base (owner : W → V × Bool) : V ⊕ W → V
  | .inl x => x
  | .inr w => (owner w).1

theorem star_nodes (owner : W → V × Bool) (x : V) (i : K) (ws : List W) :
    (star owner x i ws).nodes = 1 + 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have step (d : Bool) (t : Tree V W K) : (addLeaf i w d t).nodes = t.nodes + 4 := by
      cases d <;> rfl
    rw [star,step,ih,List.length_cons]
    omega

variable [DecidableEq V] [DecidableEq W] {owner : W → V × Bool} {x : V}
  {ws : List W}

theorem add_verts (i : K) (w : W) (d : Bool) (t : Tree V W K) :
    (addLeaf i w d t).verts = t.verts ∪ {Sum.inr w} := by
  cases d <;> rfl

theorem star_center (owner : W → V × Bool) (x : V) (i : K) (ws : List W) (y : V) :
    Sum.inl y ∈ (star owner x i ws).verts ↔ y = x := by
  induction ws with
  | nil => simp [star,verts]
  | cons w ws ih => simp [star,add_verts,ih]

theorem star_leaf (owner : W → V × Bool) (x : V) (i : K) (ws : List W) (v : W) :
    Sum.inr v ∈ (star owner x i ws).verts ↔ v ∈ ws := by
  induction ws with
  | nil => simp [star,verts]
  | cons w ws ih => simp [star,add_verts,ih,or_comm]

theorem star_valid (owner : W → V × Bool) (x : V) (i : K) (nd : ws.Nodup) :
    (star owner x i ws).Valid := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have sep : (fork (star owner x i ws) (.leaf (.inr w) (.inr false))).Valid := by
      refine ⟨ih tail,trivial,?_⟩
      intro z hz e
      rw [verts,mem_singleton] at e
      subst z
      exact fresh ((star_leaf _ _ _ _ _).mp hz)
    have step (d : Bool) : (addLeaf i w d (star owner x i ws)).Valid := by
      cases d <;> exact ⟨sep,by simp⟩
    exact step (owner w).2

variable [DecidableEq K]

theorem star_color (owner : W → V × Bool) (x : V) (i : K) (ws : List W) :
    ∀ z ∈ (star owner x i ws).verts, (star owner x i ws).color z = shade (fun _ => i) z := by
  induction ws with
  | nil =>
    intro z hz
    rw [star,verts,mem_singleton] at hz
    subst z
    rfl
  | cons w ws ih =>
    intro z hz
    rw [star,add_verts,mem_union,mem_singleton] at hz
    by_cases h : z ∈ (star owner x i ws).verts
    · have eq := ih z h
      cases z <;> cases e : (owner w).2 <;>
        simp [star,addLeaf,e,color,h,eq,shade,recode]
    · have eq := hz.resolve_left h
      subst z
      cases e : (owner w).2 <;> simp [star,addLeaf,e,color,h,shade,recode]
/-- On a star the only edges are the prescribed incidences. -/
theorem star_edges (i : K) (nd : ws.Nodup) (own : ∀ v ∈ ws, (owner v).1 = x) :
    ∀ a ∈ (star owner x i ws).verts, ∀ b ∈ (star owner x i ws).verts,
    (star owner x i ws).edge true a b ↔
      attach owner (fun _ _ => false) (fun _ => true) a b = true := by
  induction ws with
  | nil =>
    intro a ha b hb
    rw [star,verts,mem_singleton] at ha hb
    subst a
    subst b
    simp [star,edge,attach]
  | cons w ws ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hw := own w List.mem_cons_self
    have old := ih tail (fun v h => own v (List.mem_cons_of_mem _ h))
    have new : Sum.inr w ∉ (star owner x i ws).verts := mt (star_leaf _ _ _ _ _).mp fresh
    have dead {z : V ⊕ W} (h : z ∈ (star owner x i ws).verts) :
        (star owner x i ws).color z ≠ Sum.inr false := by
      rw [star_color _ _ _ _ z h]
      cases z <;> simp [shade]
    intro a ha b hb
    rw [star,add_verts,mem_union,mem_singleton] at ha hb
    rcases ha with ha | rfl <;> rcases hb with hb | rfl
    · cases e : (owner w).2 <;>
        simp [star,addLeaf,e,edge,rect,color,ha,hb,dead ha,dead hb,old _ ha _ hb]
    · have col := star_color _ _ _ _ a ha
      cases a with
      | inl y =>
        have eq := (star_center _ _ _ _ _).mp ha
        subst y
        have p : owner w = (x,(owner w).2) := Prod.ext hw rfl
        cases d : (owner w).2 <;> rw [d] at p <;>
          simp [star,addLeaf,p,edge,rect,color,ha,new,col,shade,attach]
      | inr v =>
        cases d : (owner w).2 <;>
          simp [star,addLeaf,d,edge,rect,color,ha,new,col,shade,attach]
    · have col := star_color _ _ _ _ b hb
      cases b with
      | inl y =>
        have eq := (star_center _ _ _ _ _).mp hb
        subst y
        have p : owner w = (x,(owner w).2) := Prod.ext hw rfl
        cases d : (owner w).2 <;> rw [d] at p <;>
          simp [star,addLeaf,p,edge,rect,color,hb,new,col,shade,attach]
      | inr v =>
        cases d : (owner w).2 <;>
          simp [star,addLeaf,d,edge,rect,color,hb,new,col,shade,attach]
    · cases d : (owner w).2 <;> simp [star,addLeaf,d,edge,rect,color,new,attach]

end HasseJump.Clique.Slots
