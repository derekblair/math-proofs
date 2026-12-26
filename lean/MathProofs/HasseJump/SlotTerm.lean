import MathProofs.HasseJump.SlotStar

/-! # Attaching a family of leaves to the vertices of a directed term -/

namespace HasseJump.Clique.Slots
open Term Finset

variable {V W K : Type} [DecidableEq V]

def decorate (owner : W → V × Bool) (ws : List W) : Term V K → Tree V W K
  | .empty i => .empty (.inl i)
  | .leaf x i => star owner x i (ws.filter fun w => decide ((owner w).1 = x))
  | .fork l r => .fork (decorate owner ws l) (decorate owner ws r)
  | .paint i j t => .paint (.inl i) (.inl j) (decorate owner ws t)
  | .link i j t => .link (.inl i) (.inl j) (decorate owner ws t)

theorem decorate_nodes (owner : W → V × Bool) (ws : List W) (t : Term V K) :
    (decorate owner ws t).nodes ≤ t.nodes * (1 + 4 * ws.length) := by
  induction t with
  | empty i => rw [decorate,nodes,nodes,one_mul]; omega
  | leaf x i =>
    rw [decorate,star_nodes,nodes,one_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_filter_le _ _)) _
  | fork l r il ir =>
    rw [decorate,nodes,nodes,Nat.add_mul,Nat.add_mul,one_mul]
    omega
  | paint i j t ih =>
    rw [decorate,nodes,nodes,Nat.add_mul,one_mul]
    omega
  | link i j t ih =>
    rw [decorate,nodes,nodes,Nat.add_mul,one_mul]
    omega

variable [DecidableEq K] [DecidableEq W] {owner : W → V × Bool}

structure Decorated (owner : W → V × Bool) (t : Term V K) (u : Tree V W K) : Prop where
  valid : u.Valid
  support : ∀ z, z ∈ u.verts ↔ base owner z ∈ t.verts
  colors : ∀ z ∈ u.verts, u.color z = shade t.color z
  arcs : ∀ a ∈ u.verts, ∀ b ∈ u.verts, u.edge true a b ↔
    attach owner (t.edgeBit true) (fun _ => true) a b = true

variable {l r t : Term V K} {u v : Tree V W K}

theorem Decorated.fork_spec (hl : Decorated owner l u) (hr : Decorated owner r v)
    (sep : ∀ x ∈ l.verts, x ∉ r.verts) : Decorated owner (.fork l r) (.fork u v) := by
  refine ⟨⟨hl.valid,hr.valid,?_⟩,?_,?_,?_⟩
  · exact fun x hx hy => sep _ ((hl.support x).mp hx) ((hr.support x).mp hy)
  · intro z
    rw [verts,verts,mem_union,mem_union,hl.support,hr.support]
  · intro z hz
    rw [verts,mem_union] at hz
    by_cases h : z ∈ u.verts
    · rw [color,ite_eq_left h,hl.colors _ h]
      have m := (hl.support z).mp h
      cases z with
      | inl x => simp [shade,color,show x ∈ l.verts from m]
      | inr w => rfl
    · rw [color,ite_eq_right h,hr.colors _ (hz.resolve_left h)]
      have m := mt (hl.support z).mpr h
      cases z with
      | inl x => simp [shade,color,show x ∉ l.verts from m]
      | inr w => rfl
  · intro a ha b hb
    have half {t : Term V K} {w : Tree V W K} (h : Decorated owner t w) :
        (a ∈ w.verts ∧ b ∈ w.verts ∧ w.edge true a b) ↔
        base owner a ∈ t.verts ∧ base owner b ∈ t.verts ∧
          attach owner (t.edgeBit true) (fun _ => true) a b = true := by
      rw [← h.support,← h.support]
      exact and_congr_right fun x => and_congr_right fun y => h.arcs a x b y
    rw [edge,half hl,half hr]
    rw [verts,mem_union,hl.support,hr.support] at ha hb
    cases a with
    | inl x =>
      cases b with
      | inl y => simp only [attach,base,edgeBit_iff,edge]
      | inr w =>
        change x ∈ l.verts ∨ x ∈ r.verts at ha
        by_cases e : owner w = (x,true)
        · simp [attach,base,e,ha]
        · simp [attach,e]
    | inr w =>
      cases b with
      | inl y =>
        change y ∈ l.verts ∨ y ∈ r.verts at hb
        by_cases e : owner w = (y,false)
        · simp [attach,base,e,hb]
        · simp [attach,e]
      | inr z => simp [attach]

theorem Decorated.paint_spec (h : Decorated owner t u) (i j : K) :
    Decorated owner (.paint i j t) (.paint (.inl i) (.inl j) u) := by
  refine ⟨h.valid,h.support,?_,h.arcs⟩
  intro z hz
  rw [color,h.colors _ hz]
  cases z with
  | inl x => by_cases e : t.color x = i <;> simp [shade,color,recode,e]
  | inr w => simp [shade,recode]

theorem Decorated.link_spec (h : Decorated owner t u) {i j : K} (ne : i ≠ j) :
    Decorated owner (.link i j t) (.link (.inl i) (.inl j) u) := by
  refine ⟨⟨h.valid,fun e => ne (Sum.inl.inj e)⟩,h.support,h.colors,?_⟩
  intro a ha b hb
  rw [edge,h.arcs a ha b hb,h.colors _ ha,h.colors _ hb]
  cases a <;> cases b <;> simp [attach,shade,edgeBit_iff,edge,rect]

variable {ws : List W}

theorem decorate_spec (owner : W → V × Bool) (nd : ws.Nodup) (all : ∀ w, w ∈ ws)
    (t : Term V K) (ok : t.Valid) : Decorated owner t (decorate owner ws t) := by
  induction t with
  | empty i =>
    rw [decorate]
    refine ⟨trivial,?_,?_,?_⟩ <;> simp [verts]
  | leaf x i =>
    rw [decorate]
    refine ⟨star_valid _ _ _ (nd.filter _),?_,star_color _ _ _ _,?_⟩
    · intro z
      cases z with
      | inl y => simp [star_center,base,verts]
      | inr w => simp [star_leaf,base,verts,all]
    · exact star_edges i (nd.filter _) (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
  | fork l r il ir =>
    exact (il ok.1).fork_spec (ir ok.2.1) ok.2.2
  | paint i j t ih => exact (ih ok).paint_spec i j
  | link i j t ih => exact (ih ok.1).link_spec ok.2

theorem decorate_correct {C : V → V → Bool} (owner : W → V × Bool)
    (nd : ws.Nodup) (all : ∀ w, w ∈ ws) (h : t.Presents true (fun x y => C x y = true)) :
    (decorate owner ws t).Presents true
      (fun x y => attach owner C (fun _ => true) x y = true) := by
  have ok := decorate_spec owner nd all t h.1
  have full := fun x => (ok.support x).mpr (h.2.1 _)
  have eq : t.edgeBit true = C := funext fun x => funext fun y =>
    Bool.eq_iff_iff.mpr ((edgeBit_iff t true x y).trans (h.2.2 x y))
  refine ⟨ok.valid,full,?_⟩
  intro x y
  rw [ok.arcs x (full x) y (full y),eq]

end HasseJump.Clique.Slots
