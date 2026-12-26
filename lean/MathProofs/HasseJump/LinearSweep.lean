import MathProofs.HasseJump.LinearLinks

/-! # Linear expressions from labelled intervals

Each vertex costs a paint, a leaf, a union and at most two links per
earlier vertex. Reading the output in either mode retains the same syntax.
-/

namespace HasseJump.Clique.Sweep
open Term Finset

variable {V K : Type} (A : Intervals V K) (G : V → V → Prop) [DecidableRel G]

def compile : List V → Term V (Option K)
  | [] => .empty none
  | v :: l => links (contacts A G v l) (introduce A v (compile l))

theorem linear (l : List V) : Linear (compile A G l) := by
  induction l with
  | nil => exact .seed _
  | cons v l ih => exact ((ih.rename (some (A.key v)) none).add v (some (A.key v))).batch
      (contacts A G v l)

theorem length_bound (l : List V) : (compile A G l).nodes ≤ (l.length+1)^2 := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [compile,nodes_links,introduce,nodes,nodes,nodes,List.length_cons]
    have := contacts_length A G v l
    nlinarith

variable [DecidableEq V] [DecidableEq K]

structure Correct (A : Intervals V K) (G : V → V → Prop) (l : List V)
    (t : Term V (Option K)) : Prop where
  valid : t.Valid
  support : ∀ x, x ∈ t.verts ↔ x ∈ l
  pins : Pins A l t
  arcs : ∀ x ∈ l, ∀ y ∈ l, t.edge true x y ↔ G x y

variable {A G}

omit [DecidableRel G] in
private theorem old_edges {t : Term V (Option K)} {l : List V} (h : Correct A G l t)
    (v x y : V) :
    (introduce A v t).edge true x y ↔ x ∈ l ∧ y ∈ l ∧ G x y := by
  simp only [introduce,edge,verts,h.support,and_false,or_false]
  by_cases hx : x ∈ l
  · by_cases hy : y ∈ l
    · rw [h.arcs x hx y hy]
    · simp [hy]
  · simp [hx]

omit [DecidableRel G] [DecidableEq V] [DecidableEq K] in
private theorem all_edges (irr : ∀ x, ¬ G x x) {l : List V} {v x y : V}
    (hx : x ∈ v :: l) (hy : y ∈ v :: l) :
    (x ∈ l ∧ y ∈ l ∧ G x y) ∨ NewArc G v l x y ↔ G x y := by
  refine ⟨fun h => h.elim (fun e => e.2.2) (fun e => e.1),fun e => ?_⟩
  rcases List.mem_cons.mp hx with a | a <;> rcases List.mem_cons.mp hy with b | b
  · subst x
    subst y
    exact (irr v e).elim
  · exact Or.inr ⟨e,Or.inl ⟨a,b⟩⟩
  · exact Or.inr ⟨e,Or.inr ⟨a,b⟩⟩
  · exact Or.inl ⟨a,b,e⟩

theorem compile_correct (meet : A.Supports G) (irr : ∀ x, ¬ G x x) (l : List V)
    (nd : l.Nodup) (sorted : l.Pairwise fun x y => A.lo y ≤ A.lo x) :
    Correct A G l (compile A G l) := by
  induction l with
  | nil =>
    refine ⟨trivial,?_,?_,?_⟩
    · simp [compile,verts]
    · simp [Pins]
    · simp
  | cons v l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨first,order⟩ := List.pairwise_cons.mp sorted
    have h := ih nd order
    let t := compile A G l
    let u := introduce A v t
    have ok : u.Valid := by
      refine ⟨h.valid,trivial,?_⟩
      intro x hx hv
      have old := (h.support x).mp hx
      have eq : x = v := mem_singleton.mp hv
      exact fresh (eq ▸ old)
    have added := links_spec (contacts A G v l) (contacts_ne meet irr) u ok
    have pins : Pins A (v :: l) u := introduce_pins h.support h.pins fresh first
    rw [compile]
    refine ⟨added.valid,?_,?_,?_⟩
    · intro x
      rw [added.support]
      simp [u,introduce,verts,t,h.support,or_comm]
    · intro x hx alive y hy
      rw [added.colors]
      exact pins x hx alive y hy
    · intro x hx y hy
      rw [added.arcs,linked meet pins first hx hy]
      exact (or_congr (old_edges h v x y) Iff.rfl).trans (all_edges irr hx hy)

variable (A G)

/-- Sorting uses start times only. No tie breaking rule is required. -/
def emit (l : List V) :=
  compile A G (l.mergeSort fun x y => decide (A.lo y ≤ A.lo x))

theorem emit_spec (meet : A.Supports G) (irr : ∀ x, ¬ G x x)
    (l : List V) (nd : l.Nodup) (all : ∀ x, x ∈ l) :
    let t := emit A G l
    Linear t ∧ t.nodes ≤ (l.length+1)^2 ∧ t.Presents true G ∧
      t.Presents false (fun x y => G x y ∨ G y x) := by
  let cmp := fun x y => decide (A.lo y ≤ A.lo x)
  let s := l.mergeSort cmp
  have sort : s.Pairwise (fun x y => cmp x y = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp,decide_eq_true_eq]
      intro x y z h k
      exact k.trans h
    · simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      exact fun x y => le_total _ _
  simp only [cmp,decide_eq_true_eq] at sort
  have perm : s.Perm l := List.mergeSort_perm _ _
  have h := compile_correct meet irr s (perm.nodup_iff.mpr nd) sort
  have mem (x) : x ∈ s := perm.mem_iff.mpr (all x)
  have support (x) := (h.support x).mpr (mem x)
  have arcs (x y) := h.arcs x (mem x) y (mem y)
  refine ⟨linear A G s,?_,⟨h.valid,support,arcs⟩,h.valid,support,?_⟩
  · exact (length_bound A G s).trans_eq (by rw [perm.length_eq])
  · intro x y
    exact (symmetric_read (compile A G s) x y).trans (or_congr (arcs x y) (arcs y x))

end HasseJump.Clique.Sweep
