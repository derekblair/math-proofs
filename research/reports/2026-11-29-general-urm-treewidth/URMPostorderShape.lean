import URMPostorderPath

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth Finset

/-- A binary parenthesization of graph edges. The empty shape suffices
for an edgeless graph. Internal nodes carry no vertex or bag labels. -/
inductive Shape (V : Type) where
  | nil
  | edge (u v : V)
  | fork (l r : Shape V)
  deriving DecidableEq

namespace Shape
variable {V : Type}

def rows : Shape V → List (V × V)
  | .nil => []
  | .edge u v => [(u,v)]
  | .fork l r => l.rows ++ r.rows

def edges (q : Shape V) := q.rows.map fun e => s(e.1,e.2)

def Trim : Shape V → Prop
  | .nil | .edge _ _ => True
  | .fork l r => l ≠ .nil ∧ r ≠ .nil ∧ l.Trim ∧ r.Trim

def branch : Shape V → Shape V → Shape V
  | .nil, r => r
  | l, .nil => l
  | l, r => .fork l r

def erase : NiceTD V → Shape V
  | .leaf => .nil
  | .introV _ c | .forgetV _ c => erase c
  | .introE u v c => branch (.edge u v) (erase c)
  | .join l r => branch (erase l) (erase r)

theorem branch_trim {l r : Shape V} (hl : l.Trim) (hr : r.Trim) :
    (branch l r).Trim := by
  cases l <;> cases r <;> simp_all [branch,Trim]

theorem erase_trim (td : NiceTD V) : (erase td).Trim := by
  induction td with
  | leaf => trivial
  | introV _ _ ih | forgetV _ _ ih => exact ih
  | introE u v c ih => exact branch_trim (l := .edge u v) trivial ih
  | join _ _ hl hr => exact branch_trim hl hr

theorem branch_rows (l r : Shape V) : (branch l r).rows = l.rows ++ r.rows := by
  cases l <;> cases r <;> simp [branch,rows]

theorem fork_edges (l r : Shape V) : (fork l r).edges = l.edges ++ r.edges :=
  List.map_append

theorem branch_edges (l r : Shape V) : (branch l r).edges = l.edges ++ r.edges := by
  rw [edges,branch_rows,List.map_append]
  rfl

variable [DecidableEq V] {G : SimpleGraph V} {td : NiceTD V} {t : ℕ}

def verts : Shape V → Finset V
  | .nil => ∅
  | .edge u v => {u,v}
  | .fork l r => l.verts ∪ r.verts

/-- Vertices meeting two or more of the three regions, namely the
outside and the two children. These must coexist in one bag. -/
def junction (s a b : Finset V) := (s ∩ (a ∪ b)) ∪ (a ∩ b)

def capacity : Finset V → Shape V → ℕ
  | _, .nil => 0
  | _, .edge u v => ({u,v} : Finset V).card
  | s, .fork l r => max (junction s l.verts r.verts).card
      (max (capacity (s ∪ r.verts) l) (capacity (s ∪ l.verts) r))

def width (q : Shape V) := capacity ∅ q - 1

theorem branch_verts (l r : Shape V) :
    (branch l r).verts = l.verts ∪ r.verts := by
  cases l <;> cases r <;> simp [branch,verts]

theorem verts_le (q : Shape V) : q.verts.card ≤ 2*q.rows.length := by
  induction q with
  | nil => exact Nat.zero_le _
  | edge u v =>
    have := card_insert_le u ({v} : Finset V)
    simpa [verts,rows] using this
  | fork l r hl hr =>
    rw [verts,rows,List.length_append,mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add hl hr)

theorem capacity_le (s : Finset V) (q : Shape V) :
    capacity s q ≤ q.verts.card := by
  induction q generalizing s with
  | nil => exact Nat.zero_le _
  | edge => exact le_rfl
  | fork l r hl hr =>
    rw [capacity,verts]
    refine max_le (card_le_card ?_) (max_le ((hl _).trans (card_le_card subset_union_left))
      ((hr _).trans (card_le_card subset_union_right)))
    exact union_subset inter_subset_right (inter_subset_left.trans subset_union_left)

theorem width_le (q : Shape V) : q.width ≤ 2*q.rows.length :=
  (Nat.sub_le _ _).trans ((capacity_le ∅ q).trans (verts_le q))

theorem erase_edges (td : NiceTD V) : (erase td).edges.toFinset = td.introEdges := by
  induction td with
  | leaf => rfl
  | introV _ _ ih | forgetV _ _ ih => exact ih
  | introE u v c ih =>
    rw [erase,branch_edges]
    change (s(u,v) :: (erase c).edges).toFinset = _
    rw [List.toFinset_cons,ih,NiceTD.introEdges]
  | join _ _ hl hr =>
    rw [erase,branch_edges,List.toFinset_append,hl,hr,NiceTD.introEdges]

theorem erase_simple (h : td.SubtreeValid G t) : (erase td).edges.Nodup := by
  induction td with
  | leaf => exact List.nodup_nil
  | introV _ _ ih => exact ih h.2.2
  | forgetV _ _ ih => exact ih h.2
  | introE u v c ih =>
    rw [erase,branch_edges]
    change (s(u,v) :: (erase c).edges).Nodup
    rw [List.nodup_cons,← List.mem_toFinset,erase_edges]
    exact ⟨h.2.2.2.1,ih h.2.2.2.2⟩
  | join l r hl hr =>
    rw [erase,branch_edges,List.nodup_append']
    refine ⟨hl h.2.2.2.1,hr h.2.2.2.2,?_⟩
    intro e he hf
    rw [← List.mem_toFinset,erase_edges] at he hf
    exact disjoint_left.mp h.2.2.1 he hf

theorem erase_verts (h : td.SubtreeValid G t) : (erase td).verts ⊆ td.allVerts := by
  induction td with
  | leaf => exact Subset.rfl
  | introV _ _ ih => exact fun _ m => mem_insert_of_mem (ih h.2.2 m)
  | forgetV _ _ ih => exact ih h.2
  | introE u v c ih =>
    rw [erase,branch_verts,verts,NiceTD.allVerts]
    exact union_subset (insert_subset (c.bag_subset_allVerts h.2.1)
      (singleton_subset_iff.mpr (c.bag_subset_allVerts h.2.2.1))) (ih h.2.2.2.2)
  | join _ _ hl hr =>
    rw [erase,branch_verts,NiceTD.allVerts]
    exact union_subset_union (hl h.2.2.2.1) (hr h.2.2.2.2)

theorem branch_fit {l r : Shape V} {s : Finset V}
    (hj : (junction s l.verts r.verts).card ≤ t+1)
    (hl : capacity (s ∪ r.verts) l ≤ t+1)
    (hr : capacity (s ∪ l.verts) r ≤ t+1) :
    capacity s (branch l r) ≤ t+1 := by
  cases l <;> cases r <;>
    simp only [branch,verts,union_empty,capacity,max_le_iff] at * <;> tauto

/-- Suppressing all vertex operations and empty branches never
increases the largest bag size. For an edge introduction, split off
just that one edge. Both its endpoints already belong to the bag. -/
theorem erase_capacity (h : td.SubtreeValid G t) (s : Finset V)
    (cut : s ∩ td.allVerts ⊆ td.bag) : capacity s (erase td) ≤ t+1 := by
  induction td generalizing s with
  | leaf => exact Nat.zero_le _
  | introV v c ih =>
    apply ih h.2.2 s
    intro x hx
    obtain ⟨xs,xc⟩ := mem_inter.mp hx
    have hit : x ∈ insert v c.bag := cut (mem_inter.mpr ⟨xs,mem_insert_of_mem xc⟩)
    exact (mem_insert.mp hit).resolve_left (fun eq => h.1 (eq ▸ xc))
  | forgetV v c ih => exact ih h.2 s fun _ hx => (mem_erase.mp (cut hx)).2
  | introE u v c ih =>
    have pair : ({u,v} : Finset V) ⊆ c.bag :=
      insert_subset h.2.1 (singleton_subset_iff.mpr h.2.2.1)
    have room := NiceTD.bag_card_le h.2.2.2.2
    rw [erase]
    apply branch_fit
    · refine (card_le_card (union_subset ?_ (inter_subset_left.trans pair))).trans room
      exact (inter_subset_inter Subset.rfl
        (union_subset (pair.trans c.bag_subset_allVerts) (erase_verts h.2.2.2.2))).trans cut
    · exact (card_le_card pair).trans room
    · apply ih h.2.2.2.2
      intro x hx
      obtain ⟨xs,xc⟩ := mem_inter.mp hx
      exact (mem_union.mp xs).elim (fun m => cut (mem_inter.mpr ⟨m,xc⟩)) (fun m => pair m)
  | join l r hl hr =>
    have sl := erase_verts h.2.2.2.1
    have sr := erase_verts h.2.2.2.2
    have cross := h.2.1
    rw [erase]
    apply branch_fit
    · apply le_trans _ (NiceTD.bag_card_le h.2.2.2.1)
      exact card_le_card (union_subset
        ((inter_subset_inter Subset.rfl (union_subset_union sl sr)).trans cut)
        ((inter_subset_inter sl sr).trans cross))
    · apply hl h.2.2.2.1
      intro x hx
      obtain ⟨xs,xl⟩ := mem_inter.mp hx
      exact (mem_union.mp xs).elim
        (fun m => cut (mem_inter.mpr ⟨m,mem_union_left _ xl⟩))
        (fun m => cross (mem_inter.mpr ⟨xl,sr m⟩))
    · apply hr h.2.2.2.2
      rw [← h.1]
      intro x hx
      obtain ⟨xs,xr⟩ := mem_inter.mp hx
      exact (mem_union.mp xs).elim
        (fun m => cut (mem_inter.mpr ⟨m,mem_union_right _ xr⟩))
        (fun m => cross (mem_inter.mpr ⟨sl m,xr⟩))

theorem minimal (h : td.RootValid G t) : (erase td).width ≤ t := by
  have le := erase_capacity h.1 ∅ (by simp)
  unfold width
  omega

end Shape
end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.branch_trim
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.erase_trim
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.branch_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.fork_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.branch_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.branch_verts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.verts_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.capacity_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.width_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.erase_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.erase_simple
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.erase_verts
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.branch_fit
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.erase_capacity
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.minimal
