import MathProofs.HasseJump.ExpressionTrim

/-! # Expanding a leaf without extra colours or redundant empty nodes -/

namespace HasseJump.Clique.Search.Profiles
open Term Finset

variable {W K : Type}

def cluster (i : K) : List W → Term W K
  | [] => .empty i
  | [x] => .leaf x i
  | x :: y :: xs => .fork (.leaf x i) (cluster i (y :: xs))

variable [DecidableEq W] [DecidableEq K]

theorem cluster_spec (d : Bool) (i : K) {xs : List W} (nd : xs.Nodup) (live : xs ≠ []) :
    let t := cluster i xs
    t.Valid ∧ (∀ x, x ∈ t.verts ↔ x ∈ xs) ∧ (∀ x, t.color x = i) ∧
      (∀ x y, ¬ t.edge d x y) ∧ t.nodes + 1 = 2*t.verts.card := by
  induction xs with
  | nil => exact (live rfl).elim
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil => simp [cluster,Valid,verts,color,edge,nodes]
    | cons y ys =>
      obtain ⟨ok,supp,col,none,size⟩ := ih tail (by simp)
      let t := cluster i (y :: ys)
      have valid : (fork (.leaf x i) t).Valid := by
        refine ⟨trivial,ok,fun z hz he => ?_⟩
        have e : z = x := mem_singleton.mp hz
        exact fresh (e ▸ (supp z).mp he)
      rw [cluster]
      refine ⟨valid,?_,?_,?_,?_⟩
      · simp [verts,supp]
      · simp [color,col]
      · simp [edge,none]
      · rw [fork_card valid,nodes,nodes,verts,card_singleton]
        change t.nodes + 1 = 2*t.verts.card at size
        change 1 + t.nodes + 1 + 1 = 2*(1+t.verts.card)
        omega

variable {m n : ℕ} (q : Fin n → Fin m)

def members (x : Fin m) := (List.finRange n).filter fun y => decide (q y = x)

theorem members_iff (x : Fin m) (y : Fin n) : y ∈ members q x ↔ q y = x := by
  simp [members]

def clone (q : Fin n → Fin m) : Term (Fin m) K → Term (Fin n) K
  | .empty i => .empty i
  | .leaf x i => cluster i (members q x)
  | .fork l r => .fork (clone q l) (clone q r)
  | .paint i j t => .paint i j (clone q t)
  | .link i j t => .link i j (clone q t)

theorem clone_spec (d : Bool) (all : Function.Surjective q)
    {t : Term (Fin m) K} (ok : t.Valid) :
    Pull d q t (clone q t) ∧
      (clone q t).nodes + 2*t.verts.card = t.nodes + 2*(clone q t).verts.card := by
  induction t with
  | empty i =>
    rw [clone]
    exact ⟨⟨trivial,by simp [verts],by simp [verts],by simp [verts]⟩,rfl⟩
  | leaf x i =>
    obtain ⟨y,e⟩ := all x
    have hit := (members_iff q x y).mpr e
    have nd : (members q x).Nodup := (List.nodup_finRange n).filter _
    obtain ⟨v,s,c,a,b⟩ := cluster_spec d i nd (by intro e; rw [e] at hit; simp at hit)
    rw [clone]
    refine ⟨⟨v,?_,fun z _ => c z,?_⟩,?_⟩
    · intro z
      rw [s,members_iff,verts,mem_singleton]
    · intro z _ w _
      simp [edge,a]
    · rw [verts,card_singleton,nodes]
      omega
  | fork l r il ir =>
    obtain ⟨a,sa⟩ := il ok.1
    obtain ⟨b,sb⟩ := ir ok.2.1
    have h := a.fork b ok
    rw [clone]
    refine ⟨h,?_⟩
    rw [fork_card ok,fork_card h.valid,nodes,nodes]
    omega
  | paint i j t ih =>
    obtain ⟨a,s⟩ := ih ok
    rw [clone]
    refine ⟨a.paint i j,?_⟩
    rw [nodes,nodes,verts,verts]
    omega
  | link i j t ih =>
    obtain ⟨a,s⟩ := ih ok.1
    rw [clone]
    refine ⟨a.link ok.2,?_⟩
    rw [nodes,nodes,verts,verts]
    omega

end HasseJump.Clique.Search.Profiles
