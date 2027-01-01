import MathProofs.HasseJump.ExpressionCutSeparate
import MathProofs.HasseJump.LinearPins
import MathProofs.HasseJump.CliqueProfile

/-! # Orienting one link on a graph without a directed two-step walk

Every nonempty rectangle must have a single direction. Two contrary
examples would force a third edge that continues one of them.
-/

namespace HasseJump.Clique.Flat
open Term Finset Search.Cuts

variable {V K : Type}

def Shallow (D : V → V → Prop) : Prop :=
  ∀ x y z, D x y → D y z → False

variable [DecidableEq V] [DecidableEq K] (D : V → V → Prop) [DecidableRel D]

def backwards (t : Term V K) (i j : K) :=
  decide (∃ x ∈ t.verts, ∃ y ∈ t.verts, t.color x = i ∧ t.color y = j ∧ D y x)

def direct : Term V K → Term V K
  | .empty i => .empty i
  | .leaf x i => .leaf x i
  | .fork l r => .fork (direct l) (direct r)
  | .paint i j t => .paint i j (direct t)
  | .link i j t =>
    let b := backwards D t i j
    .link (bif b then j else i) (bif b then i else j) (direct t)

theorem size (t : Term V K) : (direct D t).nodes = t.nodes := by
  induction t <;> simp_all only [direct,nodes]

theorem support (t : Term V K) : (direct D t).verts = t.verts := by
  induction t <;> simp_all only [direct,verts]

theorem colors (t : Term V K) (x : V) : (direct D t).color x = t.color x := by
  induction t <;> simp_all only [direct,color,support]

theorem separated (t : Term V K) : Separated (direct D t) ↔ Separated t := by
  induction t <;> simp_all only [direct,Separated,Search.Cuts.Apart,support,colors]

theorem undirected (t : Term V K) (x y : V) :
    (direct D t).edge false x y ↔ t.edge false x y := by
  induction t with
  | empty i => rfl
  | leaf a i => rfl
  | fork l r il ir => rw [direct,edge,edge,support,support,il,ir]
  | paint i j t ih => exact ih
  | link i j t ih =>
    simp only [direct,edge,ih,colors]
    cases backwards D t i j <;> simp [rect,or_comm]

variable {D} {t : Term V K} {i j : K}

theorem valid (D : V → V → Prop) [DecidableRel D] (ok : t.Valid) : (direct D t).Valid := by
  induction t with
  | empty _ => trivial
  | leaf _ _ => trivial
  | fork l r il ir =>
    rw [direct,Valid,support,support]
    exact ⟨il ok.1,ir ok.2.1,ok.2.2⟩
  | paint i j t ih => exact ih ok
  | link i j t ih =>
    simp only [direct,Valid]
    refine ⟨ih ok.1,?_⟩
    cases backwards D t i j
    · exact ok.2
    · exact ok.2.symm

omit [DecidableRel D] in
theorem rectangle (ctx : (link i j t).Context false (und D))
    {x y : V} (hx : x ∈ t.verts) (hy : y ∈ t.verts) (a : t.color x = i) (b : t.color y = j) :
    und D x y := by
  obtain ⟨_,h⟩ := ctx.inside
  exact (h x hx y hy).mpr (.inl (.inr (.inl ⟨a,b⟩)))

theorem link_safe (short : Shallow D) (ctx : (link i j t).Context false (und D))
    {x y : V} (hx : x ∈ t.verts) (hy : y ∈ t.verts)
    (a : t.color x = bif backwards D t i j then j else i)
    (b : t.color y = bif backwards D t i j then i else j) : D x y := by
  cases e : backwards D t i j with
  | false =>
    rw [e,Bool.cond_false] at a b
    refine (rectangle ctx hx hy a b).resolve_right fun rev => ?_
    exact Bool.false_ne_true (e.symm.trans (decide_eq_true
      (show ∃ u ∈ t.verts, ∃ v ∈ t.verts, t.color u = i ∧ t.color v = j ∧ D v u from
        ⟨x,hx,y,hy,a,b,rev⟩)))
  | true =>
    rw [e,Bool.cond_true] at a b
    rw [backwards,decide_eq_true_eq] at e
    obtain ⟨u,hu,v,_,f,_,vu⟩ := e
    refine (rectangle ctx hy hx b a).resolve_left fun yx => ?_
    exact (rectangle ctx hu hx f a).elim (short v u x vu) (short y x u yx)

end HasseJump.Clique.Flat
