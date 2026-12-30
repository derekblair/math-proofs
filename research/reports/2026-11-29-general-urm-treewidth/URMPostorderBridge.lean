import URMPostorderShape

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape
open URMTreewidth Finset
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {t : ℕ} {d : NiceTD V}

/-- Each junction is enumerated using only the input endpoints. We need
neither a linear order nor an enumeration of the entire vertex type. -/
def endpoints : Shape V → List V
  | .nil => []
  | .edge u v => [u,v]
  | .fork l r => l.endpoints ++ r.endpoints

def pick (q : Shape V) (j : Finset V) := q.endpoints.filter fun x => decide (x ∈ j)

theorem endpoint_set (q : Shape V) : q.endpoints.toFinset = q.verts := by
  induction q with
  | nil => rfl
  | edge u v => simp [endpoints,verts]
  | fork l r hl hr => rw [endpoints,List.toFinset_append,hl,hr,verts]

theorem pick_set {q : Shape V} {j : Finset V} (sub : j ⊆ q.verts) :
    (pick q j).toFinset = j := by
  ext x
  rw [List.mem_toFinset,pick,List.mem_filter,decide_eq_true_eq,← List.mem_toFinset,endpoint_set]
  exact ⟨And.right,fun h => ⟨sub h,h⟩⟩

theorem pick_length (q : Shape V) (j : Finset V) : (pick q j).length ≤ 2*q.rows.length := by
  apply (List.length_filter_le _ _).trans
  induction q with
  | nil => exact Nat.zero_le _
  | edge => exact le_rfl
  | fork l r hl hr =>
    rw [endpoints,List.length_append,rows,List.length_append,mul_add]
    exact Nat.add_le_add hl hr

/-- Skip repeated requests to introduce or forget the same vertex.
Only the final bag is consulted, including changes made by the tail. -/
def extend (d : NiceTD V) : List V → NiceTD V
  | [] => d
  | x :: xs =>
    let c := extend d xs
    Frontier.enter c.bag x c

def trimBag (d : NiceTD V) : List V → NiceTD V
  | [] => d
  | x :: xs =>
    let c := trimBag d xs
    if x ∈ c.bag then .forgetV x c else c

theorem extend_edges (d : NiceTD V) (xs : List V) :
    (extend d xs).introEdges = d.introEdges := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [extend,Frontier.enter]; split <;> exact ih

theorem trimBag_edges (d : NiceTD V) (xs : List V) :
    (trimBag d xs).introEdges = d.introEdges := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [trimBag]; split <;> exact ih

theorem extend_nodes (d : NiceTD V) (xs : List V) :
    (extend d xs).nodeCount ≤ d.nodeCount + xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [extend,Frontier.enter]
    split <;> simp only [NiceTD.nodeCount,List.length_cons] <;> omega

theorem trimBag_nodes (d : NiceTD V) (xs : List V) :
    (trimBag d xs).nodeCount ≤ d.nodeCount + xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [trimBag]
    split <;> simp only [NiceTD.nodeCount,List.length_cons] <;> omega

theorem extend_ok (h : d.SubtreeValid G t) (xs : List V)
    (cover : xs.toFinset ∩ d.allVerts ⊆ d.bag)
    (room : (xs.toFinset ∪ d.bag).card ≤ t+1) :
    (extend d xs).SubtreeValid G t ∧ (extend d xs).bag = xs.toFinset ∪ d.bag ∧
    (extend d xs).allVerts = xs.toFinset ∪ d.allVerts := by
  induction xs with
  | nil => simp [extend,h]
  | cons x xs ih =>
    rw [List.toFinset_cons] at cover room ⊢
    rw [insert_union] at room
    obtain ⟨ok,bag,all⟩ := ih (fun _ m =>
      cover (mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp m).1,(mem_inter.mp m).2⟩))
      ((card_le_card (subset_insert _ _)).trans room)
    have fresh : x ∉ (extend d xs).bag → x ∉ (extend d xs).allVerts := by
      rw [bag,all]
      intro miss mem
      apply miss
      rcases mem_union.mp mem with m|m
      · exact mem_union_left _ m
      · exact mem_union_right _ (cover (mem_inter.mpr ⟨mem_insert_self _ _,m⟩))
    obtain ⟨good,b,a⟩ := Frontier.enter_ok (extend d xs).bag x ok id fresh (by rw [bag]; exact room)
    rw [extend,insert_union,insert_union]
    exact ⟨good,by rw [b,bag],by rw [a,all]⟩

theorem trimBag_ok (h : d.SubtreeValid G t) (xs : List V) :
    (trimBag d xs).SubtreeValid G t ∧ (trimBag d xs).bag = d.bag \ xs.toFinset ∧
    (trimBag d xs).allVerts = d.allVerts := by
  induction xs with
  | nil => simp [trimBag,h]
  | cons x xs ih =>
    obtain ⟨ok,bag,all⟩ := ih
    have eq : (trimBag d xs).bag.erase x = d.bag \ (x :: xs).toFinset := by
      rw [bag,List.toFinset_cons]
      ext y
      simp only [mem_erase,mem_sdiff,mem_insert]
      tauto
    simp only [trimBag]
    split
    next hit => exact ⟨⟨hit,ok⟩,eq,all⟩
    next miss => exact ⟨ok,by rwa [erase_eq_of_notMem miss] at eq,all⟩

/-- Raise a child to the whole junction bag. Its old bag already
contains every junction vertex previously used in its subtree. -/
theorem bridge {q : Shape V} {j : Finset V}
    (h : d.SubtreeValid G t) (sub : j ⊆ q.verts)
    (cut : d.bag = j ∩ d.allVerts) (room : j.card ≤ t+1) :
    (extend d (q.pick j)).SubtreeValid G t ∧ (extend d (q.pick j)).bag = j ∧
    (extend d (q.pick j)).allVerts = j ∪ d.allVerts := by
  have eq : (q.pick j).toFinset ∪ d.bag = j := by
    rw [pick_set sub,cut]
    exact union_eq_left.mpr inter_subset_left
  obtain ⟨ok,bag,all⟩ := extend_ok h (q.pick j) (by rw [pick_set sub,cut]) (by rw [eq]; exact room)
  exact ⟨ok,bag.trans eq,by rw [all,pick_set sub]⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.endpoint_set
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.pick_set
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.pick_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.extend_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.trimBag_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.extend_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.trimBag_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.extend_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.trimBag_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.bridge
