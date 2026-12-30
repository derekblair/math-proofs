import MathProofs.HasseJump.ExpressionCorePrunePeel

/-! # Reversing a twin deletion at a single leaf

Duplicate the original leaf before its first repaint. In particular,
that leaf may already have a subtree attached at the time of insertion.
-/

namespace HasseJump.Clique.Search.Cores.Prune
open HasseTreedepth Param Term Finset
open Woods (Quiet)
open Slots.Syntax (Tape OpCode named encode)

def double {V : Type} [DecidableEq V] (u v : V) : Woods.Tree V → Woods.Tree V
  | .empty i => .empty i
  | .leaf x i => if x = u then .fork (.leaf x i) (.leaf v i) else .leaf x i
  | .fork l r => .fork (double u v l) (double u v r)
  | .paint i j t => .paint i j (double u v t)
  | .link i j t => .link i j (double u v t)

def duplicate (u v : ℕ) (op : OpCode) : Tape :=
  bif decide (op.1 = 1) && decide (op.2.2 = u)
    then [op,(1,op.2.1,v),(2,0,0)] else [op]

theorem duplicate_eq {n : ℕ} (u v : Fin n) (t : Woods.Tree (Fin n)) :
    (named t).flatMap (duplicate u.val v.val) = named (double u v t) := by
  unfold named
  induction t with
  | empty => rfl
  | leaf x i =>
    by_cases e : x = u
    · subst x
      simp [double,encode,duplicate]
    · simp [double,e,encode,duplicate,Fin.val_inj]
  | fork l r il ir =>
    rw [double,encode,encode,List.flatMap_append,List.flatMap_append,il,ir]; rfl
  | paint _ _ _ ih => rw [double,encode,encode,List.flatMap_append,ih]; rfl
  | link _ _ _ ih => rw [double,encode,encode,List.flatMap_append,ih]; rfl

variable {V : Type} [DecidableEq V] {u v : V} {t : Woods.Tree V}

theorem double_quiet (u v : V) (q : Quiet t) : Quiet (double u v t) := by
  induction t with
  | empty => exact True.intro
  | leaf x i => rw [double]; split; exact ⟨q,q⟩; exact q
  | fork _ _ l r => exact ⟨l q.1,r q.2⟩
  | paint _ _ _ ih => exact ⟨ih q.1,q.2⟩
  | link _ _ _ ih => exact ⟨ih q.1,q.2⟩

theorem double_size (u v : V) (ok : t.Valid) :
    (double u v t).nodes = t.nodes + if u ∈ t.verts then 2 else 0 := by
  induction t with
  | empty => simp [double,nodes,verts]
  | leaf x i =>
    by_cases h : x = u
    · simp [double,h,nodes,verts]
    · simp [double,h,Ne.symm h,nodes,verts]
  | fork l r il ir =>
    rw [double,nodes,nodes,il ok.1,ir ok.2.1,verts]
    by_cases a : u ∈ l.verts
    · rw [ite_eq_left (mem_union_left r.verts a),ite_eq_left a,ite_eq_right (ok.2.2 _ a)]
      omega
    · simp only [mem_union,a,false_or,ite_false]
      omega
  | paint _ _ _ ih => rw [double,nodes,nodes,ih ok,verts]; omega
  | link _ _ _ ih => rw [double,nodes,nodes,ih ok.1,verts]; omega

theorem double_pull (d : Bool) (p : Poset) (u v : Fin p.code.N)
    {t : Woods.Tree (Fin p.code.N)} (ok : t.Valid) (fresh : v ∉ t.verts) :
    Profiles.Pull d (replace p u v) t (double u v t) := by
  induction t with
  | empty i =>
    exact ⟨trivial,fun _ => by simp [double,verts],fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩
  | leaf x i =>
    have ne : v ≠ x := fun e => fresh (mem_singleton.mpr e)
    by_cases e : x = u
    · subst x
      rw [double,ite_eq_left rfl]
      refine ⟨⟨trivial,trivial,?_⟩,?_,?_,?_⟩
      · intro y hy m
        exact ne ((mem_singleton.mp m).symm.trans (mem_singleton.mp hy))
      · intro y
        by_cases a : y = v
        · simp [a,replace,verts]
        · simp [a,replace,verts]
      · intro y _
        simp [color]
      · intro y _ z _
        simp [edge]
    · rw [double,ite_eq_right e]
      refine ⟨trivial,?_,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩
      intro y
      by_cases a : y = v
      · simp [a,replace,verts,ne,Ne.symm e]
      · simp [a,replace,verts]
  | fork l r il ir =>
    exact (il ok.1 (fun h => fresh (mem_union_left _ h))).fork
      (ir ok.2.1 (fun h => fresh (mem_union_right _ h))) ok
  | paint i j _ ih => exact (ih ok fresh).paint i j
  | link _ _ _ ih => exact (ih ok.1 fresh).link ok.2

end HasseJump.Clique.Search.Cores.Prune
