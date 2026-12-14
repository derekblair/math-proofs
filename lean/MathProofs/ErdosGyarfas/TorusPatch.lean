import Lean

namespace TorusPatch
set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev Vertex := Nat × Int × Int
abbrev Edge := Vertex × Vertex

def face : List Vertex := [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, -1), (0, 1, -1), (1, 0, -1)]
def translates : List (Int × Int) := [(0, 0), (-2, 0), (-2, 1), (-1, 0)]
def boundaryCycle : List Vertex := [(0, -2, 0), (1, -2, -1), (0, -1, -1), (1, -1, -1), (0, 0, -1), (1, 0, -1), (0, 1, -1), (1, 1, -1), (0, 1, 0), (1, 0, 0), (0, 0, 0), (1, -1, 0), (0, -1, 1), (1, -2, 1), (0, -2, 1), (1, -2, 0)]
def root : Vertex := (1,-1,0)

def faces : List (List Vertex) :=
  translates.map fun (i,j) => face.map fun (s,x,y) => (s,x+i,y+j)

def neighbors (u : Vertex) : List Vertex :=
  let (s,i,j) := u
  let r : Int := 2 * (s : Int) - 1
  [(1-s,i,j), (1-s,i+r,j), (1-s,i,j+r)]

def orient (u v : Vertex) : Edge := if u.1 = 0 then (u,v) else (v,u)

def closedEdges (vs : List Vertex) : List Edge :=
  (vs.zip (vs.drop 1 ++ vs.take 1)).map fun (u,v) => orient u v

def faceEdges : List Edge := faces.flatMap closedEdges
def vertices : List Vertex := faces.flatten.eraseDups

def unitEdge (e : Edge) : Prop := e.1.1 = 0 ∧ e.2 ∈ neighbors e.1
instance (e : Edge) : Decidable (unitEdge e) := by unfold unitEdge; infer_instance

theorem face_cycles :
    faces.all (fun vs => decide (vs.length = 6 ∧ vs.Nodup)) = true := by decide

theorem face_edges_unit :
    faceEdges.all (fun e => decide (unitEdge e)) = true := by decide

theorem face_edge_count : faceEdges.length = 24 := by decide
theorem vertex_count : vertices.length = 17 := by decide

theorem face_edge_multiplicities :
    faceEdges.all (fun e => decide (faceEdges.count e = 1 ∨ faceEdges.count e = 2)) =
      true := by decide

theorem shared_edge_count :
    (faceEdges.eraseDups.filter fun e => decide (faceEdges.count e = 2)).length =
      4 := by decide

theorem boundary_length : boundaryCycle.length = 16 := by decide
theorem boundary_nodup : boundaryCycle.Nodup := by decide

def boundaryEdges : List Edge :=
  faceEdges.eraseDups.filter fun e => decide (faceEdges.count e = 1)

theorem boundary_is_cycle : boundaryEdges.Perm (closedEdges boundaryCycle) := by
  decide

theorem boundary_cycle_edges_unit :
    (closedEdges boundaryCycle).all (fun e => decide (unitEdge e)) = true := by decide

def patchNeighbors (u : Vertex) : List Vertex :=
  (neighbors u).filter fun v => decide (orient u v ∈ faceEdges)

def ball : Nat → List Vertex
  | 0 => [root]
  | n+1 => ((ball n) ++ (ball n).flatMap patchNeighbors).eraseDups

inductive Within : Nat → Vertex → Prop where
  | start : Within 0 root
  | stay {n : Nat} {v : Vertex} : Within n v → Within (n+1) v
  | step {n : Nat} {u v : Vertex} : Within n u → v ∈ patchNeighbors u →
      Within (n+1) v

theorem in_ball_iff (n : Nat) (v : Vertex) : v ∈ ball n ↔ Within n v := by
  induction n generalizing v with
  | zero =>
    simp only [ball, List.mem_singleton]
    constructor
    · rintro rfl
      exact Within.start
    · intro h
      cases h
      rfl
  | succ n ih =>
    simp only [ball, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (h | ⟨u, hu, huv⟩)
      · exact Within.stay ((ih v).mp h)
      · exact Within.step ((ih u).mp hu) huv
    · intro h
      cases h with
      | stay hv => exact Or.inl ((ih v).mpr hv)
      | step hu huv => exact Or.inr ⟨_, (ih _).mpr hu, huv⟩

theorem ball4_covers : vertices.all (fun v => decide (v ∈ ball 4)) = true := by decide
theorem marked_root_radius_le4 (v : Vertex) (hv : v ∈ vertices) : Within 4 v :=
  (in_ball_iff 4 v).mp (of_decide_eq_true (List.all_eq_true.mp ball4_covers v hv))

theorem marked_root_radius_ge4 : ∃ v, v ∈ vertices ∧ ¬ Within 3 v := by
  refine ⟨(1,1,-1), by decide, ?_⟩
  exact fun h => (by decide : (1,1,-1) ∉ ball 3) ((in_ball_iff 3 _).mpr h)

#print axioms face_cycles
#print axioms face_edges_unit
#print axioms face_edge_count
#print axioms vertex_count
#print axioms face_edge_multiplicities
#print axioms shared_edge_count
#print axioms boundary_length
#print axioms boundary_nodup
#print axioms boundary_is_cycle
#print axioms boundary_cycle_edges_unit
#print axioms in_ball_iff
#print axioms marked_root_radius_le4
#print axioms marked_root_radius_ge4

end TorusPatch
