import URMPostorderGenerate

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMTreewidth Finset
variable {V : Type} [DecidableEq V]

namespace Frontier

def vertices : List (V × V) → Finset V
  | [] => ∅
  | (u,v) :: xs => insert u (insert v (vertices xs))

/-- At an edge node both endpoints must be present, together with every
vertex occurring strictly before and strictly after this edge. -/
def live (s f : Finset V) (u v : V) := insert u (insert v (s ∩ f))

def capacity : Finset V → List (V × V) → ℕ
  | _, [] => 0
  | s, (u,v) :: xs =>
    max (live s (vertices xs) u v).card (capacity (insert u (insert v s)) xs)

def enter (f : Finset V) (v : V) (c : NiceTD V) :=
  if v ∈ f then c else NiceTD.introV v c

def leave (s : Finset V) (v : V) (c : NiceTD V) :=
  if v ∈ s then c else NiceTD.forgetV v c

/-- The input order runs downwards from the root. Thus an endpoint
enters bottom-up at its last occurrence in the input, and leaves
bottom-up at its first. Isolated vertices never enter a bag. -/
def build : Finset V → List (V × V) → NiceTD V
  | _, [] => .leaf
  | s, (u,v) :: xs =>
    let f := vertices xs
    let c := build (insert u (insert v s)) xs
    leave s u (leave s v (.introE u v (enter f u (enter f v c))))

def noJoin : NiceTD V → Prop
  | .leaf => True
  | .introV _ c | .forgetV _ c | .introE _ _ c => noJoin c
  | .join _ _ => False

theorem linear (xs : List (V × V)) (s : Finset V) : noJoin (build s xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [build,enter,leave]
    split_ifs <;> exact ih _

theorem vertices_le (xs : List (V × V)) : (vertices xs).card ≤ 2 * xs.length := by
  induction xs with
  | nil => simp [vertices]
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    rw [vertices,List.length_cons]
    exact (card_insert_le _ _).trans (by have := card_insert_le v (vertices xs); omega)

theorem capacity_le (xs : List (V × V)) (s : Finset V) :
    capacity s xs ≤ (vertices xs).card := by
  induction xs generalizing s with
  | nil => exact Nat.zero_le _
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    rw [capacity,vertices]
    apply max_le
    · exact card_le_card (insert_subset_insert _ (insert_subset_insert _ inter_subset_right))
    · apply (ih _).trans
      apply card_le_card
      exact fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

theorem nodes (xs : List (V × V)) (s : Finset V) :
    (build s xs).nodeCount ≤ 5 * xs.length + 1 := by
  induction xs generalizing s with
  | nil => simp [build,NiceTD.nodeCount]
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    specialize ih (insert u (insert v s))
    simp only [build,leave,enter,List.length_cons]
    split_ifs <;> simp only [NiceTD.nodeCount] <;> omega

theorem edges (xs : List (V × V)) (s : Finset V) :
    (build s xs).introEdges = (xs.map fun r => s(r.1,r.2)).toFinset := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    simp only [build,leave,enter,List.map_cons,List.toFinset_cons]
    split_ifs <;> simp only [NiceTD.introEdges,ih]

theorem leave_all (s : Finset V) (x : V) (c : NiceTD V) :
    (leave s x c).allVerts = c.allVerts := by unfold leave; split <;> rfl

theorem leave_mem (s : Finset V) (x v : V) (c : NiceTD V) :
    x ∈ (leave s v c).bag ↔ x ∈ c.bag ∧ (x = v → x ∈ s) := by
  by_cases h : x = v
  · subst x
    by_cases k : v ∈ s <;> simp [leave,k,NiceTD.bag]
  · by_cases k : v ∈ s <;> simp [leave,h,k,NiceTD.bag]

variable {G : SimpleGraph V} {t : ℕ} {c : NiceTD V}

theorem leave_ok (s : Finset V) (v : V) (h : c.SubtreeValid G t) (hv : v ∈ c.bag) :
    (leave s v c).SubtreeValid G t := by
  unfold leave
  split
  · exact h
  · exact ⟨hv,h⟩

theorem enter_ok (f : Finset V) (v : V) (h : c.SubtreeValid G t)
    (old : v ∈ f → v ∈ c.bag) (fresh : v ∉ f → v ∉ c.allVerts)
    (room : (insert v c.bag).card ≤ t+1) :
    (enter f v c).SubtreeValid G t ∧ (enter f v c).bag = insert v c.bag ∧
    (enter f v c).allVerts = insert v c.allVerts := by
  unfold enter
  split
  next hv =>
    exact ⟨h,(insert_eq_of_mem (old hv)).symm,
      (insert_eq_of_mem (c.bag_subset_allVerts (old hv))).symm⟩
  next hv => exact ⟨⟨fresh hv,room,h⟩,rfl,rfl⟩

theorem frame (f s : Finset V) (u v : V) (ne : u ≠ v)
    (h : c.SubtreeValid G t) (hb : c.bag = insert u (insert v s) ∩ f)
    (ha : c.allVerts = f) (room : (live s f u v).card ≤ t+1) :
    let d := enter f u (enter f v c)
    d.SubtreeValid G t ∧ d.bag = live s f u v ∧ d.allVerts = insert u (insert v f) := by
  have eq : insert u (insert v c.bag) = live s f u v := by
    rw [hb]
    ext x
    simp only [live,mem_insert,mem_inter]
    tauto
  have small : (insert v c.bag).card ≤ t+1 :=
    (card_le_card (subset_insert u _)).trans (eq.symm ▸ room)
  obtain ⟨ok,bg,av⟩ := enter_ok f v h (by rw [hb]; simp) (by rw [ha]; exact id) small
  obtain ⟨ok',bg',av'⟩ := enter_ok f u ok (by rw [bg,hb]; simp [ne])
    (by rw [av,ha]; simp [ne]) (by rw [bg,eq]; exact room)
  exact ⟨ok',by rw [bg',bg,eq],by rw [av',av,ha]⟩

/-- At a cut the exposed vertices are *exactly* those occurring on
both sides. The proof tracks all vertices separately to justify
freshness at every vertex introduction. -/
theorem correct (s : Finset V) (xs : List (V × V))
    (hn : (xs.map fun r => s(r.1,r.2)).Nodup)
    (he : ∀ e ∈ xs.map (fun r => s(r.1,r.2)), e ∈ G.edgeSet)
    (room : capacity s xs ≤ t+1) :
    (build s xs).SubtreeValid G t ∧ (build s xs).bag = s ∩ vertices xs ∧
    (build s xs).allVerts = vertices xs := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,by simp [build,NiceTD.bag,vertices],rfl⟩
  | cons e xs ih =>
    obtain ⟨u,v⟩ := e
    rw [List.map_cons,List.nodup_cons] at hn
    rw [List.map_cons] at he
    rw [capacity,max_le_iff] at room
    have adj : G.Adj u v := G.mem_edgeSet.mp (he _ List.mem_cons_self)
    have ne := G.ne_of_adj adj
    obtain ⟨ok,bg,av⟩ := ih (insert u (insert v s)) hn.2
      (fun i hi => he i (List.mem_cons_of_mem _ hi)) room.2
    obtain ⟨h,b,a⟩ := frame (vertices xs) s u v ne ok bg av room.1
    let c := enter (vertices xs) u
      (enter (vertices xs) v (build (insert u (insert v s)) xs))
    have hu : u ∈ c.bag := by unfold c; rw [b]; simp [live]
    have hv : v ∈ c.bag := by unfold c; rw [b]; simp [live]
    have fresh : s(u,v) ∉ c.introEdges := by
      unfold c enter
      split_ifs <;> simp only [NiceTD.introEdges,edges,List.mem_toFinset] <;> exact hn.1
    have edge : (NiceTD.introE u v c).SubtreeValid G t := ⟨adj,hu,hv,fresh,h⟩
    rw [build,vertices]
    refine ⟨leave_ok s u (leave_ok s v edge hv) ?_,?_,?_⟩
    · exact (leave_mem _ _ _ _).mpr ⟨hu,fun eq => (ne eq).elim⟩
    · ext x
      simp only [leave_mem,NiceTD.bag,b,live,mem_insert,mem_inter]
      tauto
    · rw [leave_all,leave_all,NiceTD.allVerts,a]

end Frontier

def edgePath (xs : List (V × V)) := Frontier.build ∅ xs
def pathWidth (xs : List (V × V)) := Frontier.capacity ∅ xs - 1

theorem path_valid {G : SimpleGraph V} {xs : List (V × V)}
    (hn : (xs.map fun r => s(r.1,r.2)).Nodup)
    (he : (↑(xs.map fun r => s(r.1,r.2)).toFinset : Set (Sym2 V)) = G.edgeSet) :
    (edgePath xs).RootValid G (pathWidth xs) := by
  have cover : ∀ e ∈ xs.map (fun r => s(r.1,r.2)), e ∈ G.edgeSet := by
    intro i hi
    rw [← he]
    exact List.mem_toFinset.mpr hi
  have room : Frontier.capacity ∅ xs ≤ pathWidth xs + 1 := by unfold pathWidth; omega
  obtain ⟨ok,bag,_⟩ := Frontier.correct ∅ xs hn cover room
  refine ⟨ok,by simpa only [edgePath,empty_inter] using bag,?_⟩
  rw [edgePath,Frontier.edges,he]

theorem path_edges (xs : List (V × V)) :
    (edgePath xs).introEdges = (xs.map fun r => s(r.1,r.2)).toFinset :=
  Frontier.edges _ _

theorem path_nodes (xs : List (V × V)) : (edgePath xs).nodeCount ≤ 5 * xs.length + 1 :=
  Frontier.nodes _ _

theorem path_linear (xs : List (V × V)) : Frontier.noJoin (edgePath xs) :=
  Frontier.linear _ _

theorem path_width_le (xs : List (V × V)) : pathWidth xs ≤ 2 * xs.length :=
  (Nat.sub_le _ _).trans ((Frontier.capacity_le xs ∅).trans (Frontier.vertices_le xs))

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.linear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.vertices_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.capacity_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.leave_all
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.leave_mem
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.leave_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.enter_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.frame
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Frontier.correct
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_valid
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_edges
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_nodes
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_linear
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.path_width_le
