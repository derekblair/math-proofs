
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
namespace Wallis
def normals : Array (Array Nat) := #[#[0, 0, 1], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[1, 0, 0], #[1, 0, 1], #[1, 0, 2], #[1, 1, 0], #[1, 1, 1], #[1, 1, 2], #[1, 2, 0], #[1, 2, 1], #[1, 2, 2]]
def reps : Array (Array (Array Nat)) := #[#[#[0, 0, 0], #[0, 1, 0], #[0, 2, 0], #[1, 0, 0], #[1, 1, 0], #[1, 2, 0], #[2, 0, 0], #[2, 1, 0], #[2, 2, 0]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[1, 0, 0], #[1, 0, 1], #[1, 0, 2], #[2, 0, 0], #[2, 0, 1], #[2, 0, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[1, 0, 0], #[1, 0, 1], #[1, 0, 2], #[2, 0, 0], #[2, 0, 1], #[2, 0, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[1, 0, 0], #[1, 0, 1], #[1, 0, 2], #[2, 0, 0], #[2, 0, 1], #[2, 0, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]], #[#[0, 0, 0], #[0, 0, 1], #[0, 0, 2], #[0, 1, 0], #[0, 1, 1], #[0, 1, 2], #[0, 2, 0], #[0, 2, 1], #[0, 2, 2]]]
def incid : Array (Array Nat) := #[#[1, 4, 7, 10], #[0, 4, 5, 6], #[3, 4, 9, 11], #[2, 4, 8, 12], #[0, 1, 2, 3], #[1, 6, 9, 12], #[1, 5, 8, 11], #[0, 10, 11, 12], #[3, 6, 8, 10], #[2, 5, 9, 10], #[0, 7, 8, 9], #[2, 6, 7, 11], #[3, 5, 7, 12]]
def block : Array (Array Nat) := #[#[13, 4, 4, 4, 1, 1, 1, 10, 10, 10, 7, 7, 7], #[4, 13, 4, 4, 0, 6, 5, 0, 6, 5, 0, 6, 5], #[4, 4, 13, 4, 3, 9, 11, 11, 3, 9, 9, 11, 3], #[4, 4, 4, 13, 2, 12, 8, 12, 8, 2, 8, 2, 12], #[1, 0, 3, 2, 13, 1, 1, 0, 3, 2, 0, 2, 3], #[1, 6, 9, 12, 1, 13, 1, 12, 6, 9, 9, 6, 12], #[1, 5, 11, 8, 1, 1, 13, 11, 8, 5, 8, 11, 5], #[10, 0, 11, 12, 0, 12, 11, 13, 10, 10, 0, 11, 12], #[10, 6, 3, 8, 3, 6, 8, 10, 13, 10, 8, 6, 3], #[10, 5, 9, 2, 2, 9, 5, 10, 10, 13, 9, 2, 5], #[7, 0, 9, 8, 0, 9, 8, 0, 8, 9, 13, 7, 7], #[7, 6, 11, 2, 2, 6, 11, 11, 6, 2, 7, 13, 7], #[7, 5, 3, 12, 3, 12, 5, 12, 3, 5, 7, 7, 13]]
def anchors : List Nat := [0, 1, 4]
def dot (a b : Array Nat) : Nat :=
  (a[0]! * b[0]! + a[1]! * b[1]! + a[2]! * b[2]!) % 3
def color (flips shifts : List (Nat × Nat)) (s u b : Nat) : Nat :=
  ((if flips.contains (s,b) then 2 else 1) * dot reps[s]![u]! normals[b]! +
    (if shifts.contains (s,b) then 1 else 0)) % 3
def adj (flips shifts : List (Nat × Nat)) (s u t v : Nat) : Bool :=
  s != t && color flips shifts s u block[s]![t]! == color flips shifts t v block[t]![s]!
def direct (flips shifts : List (Nat × Nat)) (picked : List (Nat × Nat)) : Bool :=
  picked.all fun (s,u) => picked.all fun (t,v) => s == t || adj flips shifts s u t v
def getRest (flips shifts : List (Nat × Nat)) (anchorsAssigned : List (Nat × Nat)) :
    Nat → List (Nat × Nat) → List (List (Nat × Nat))
  | 0, acc => if direct flips shifts acc then [acc] else []
  | s+1, acc =>
    if anchors.contains s then getRest flips shifts anchorsAssigned s acc
    else ((List.range 9).filter fun u =>
       anchorsAssigned.all fun (t,v) => adj flips shifts s u t v).flatMap
       fun u => getRest flips shifts anchorsAssigned s ((s,u)::acc)
def cliques (flips shifts : List (Nat × Nat)) : List (List (Nat × Nat)) :=
  (List.range 9).flatMap fun x => (List.range 9).flatMap fun y => (List.range 9).flatMap fun z =>
    let a := anchors.zip [x,y,z]
    if direct flips shifts a then getRest flips shifts a 13 a else []
def flags := [(0,1),(0,4),(1,0)]
theorem table :
    (cliques [] []).length = 27 ∧
    (cliques (flags.take 1) []).length = 9 ∧
    (cliques (flags.take 2) []).length = 3 ∧
    (cliques flags []).length = 1 ∧
    (cliques [] (flags.take 1)).length = 0 := by decide
#print axioms table

section
variable {S B P C : Type}
variable (inc : S → B → Prop) (join : S → S → B)
variable (lab : S → P → B → C) (pick : S → P)
variable (join_left : ∀ s t, s ≠ t → inc s (join s t))
variable (join_right : ∀ s t, s ≠ t → inc t (join s t))
variable (join_unique : ∀ s t b, s ≠ t → inc s b → inc t b → join s t = b)
variable (rep : B → S) (rep_inc : ∀ b, inc (rep b) b)

include join_left join_right join_unique rep rep_inc in
theorem clique_iff_common_colors :
    (∀ s t, s ≠ t → lab s (pick s) (join s t) = lab t (pick t) (join s t)) ↔
    (∃ labels : B → C, ∀ s b, inc s b → lab s (pick s) b = labels b) := by
  constructor
  · intro clique
    refine ⟨fun b => lab (rep b) (pick (rep b)) b, ?_⟩
    intro s b h
    classical
    by_cases equal : s = rep b
    · subst s
      rfl
    · have j := join_unique s (rep b) b equal h (rep_inc b)
      simpa only [j] using clique s (rep b) equal
  · rintro ⟨labels, all⟩ s t h
    exact (all s (join s t) (join_left s t h)).trans
      (all t (join s t) (join_right s t h)).symm

#print axioms clique_iff_common_colors
end
end Wallis

namespace Wallis
def getVertex (v : Nat) : Nat × Nat := (v/9,v%9)
def linked (shift : Bool) (u v : Nat) : Bool :=
  let (s,a) := getVertex u
  let (t,b) := getVertex v
  adj (if shift then [] else flags.take 1) (if shift then flags.take 1 else []) s a t b
def comp (shift : Bool) (u v : Nat) : Bool := u != v && !(linked shift u v)
def joint (shift : Bool) (u v : Nat) : List Nat :=
  (List.range 117).filter fun w => comp shift u w && comp shift v w
def grow (shift : Bool) : Nat → Nat → List Nat → List Nat → List (List Nat)
  | _, 0, _, a => [a]
  | 0, _+1, _, _ => []
  | _+1, _+1, [], _ => []
  | f+1, d+1, v::tail, a =>
    if tail.length < d then [] else
    grow shift f d (tail.filter (comp shift v)) (v::a) ++ grow shift f (d+1) tail a
def edgeClasses (shift : Bool) (u v : Nat) : List (List Nat) := grow shift 117 7 (joint shift u v) [u,v]

set_option maxHeartbeats 5000000 in
theorem anchor_terminals :
    (edgeClasses false 1 39).length = 4 ∧ (edgeClasses false 1 48).length = 4 ∧
    (edgeClasses false 1 39).all (fun c => c.contains 4 && !(c.contains 48)) = true ∧
    (edgeClasses false 1 48).all (·.contains 4) = true := by decide

set_option maxHeartbeats 5000000 in
theorem single_sign_nine_intersect :
    let C := cliques (flags.take 1) []
    C.length = 9 ∧ C.all (fun a => C.all fun b => a.any b.contains) = true := by decide
#print axioms anchor_terminals
#print axioms single_sign_nine_intersect
set_option maxHeartbeats 5000000 in
theorem shift_anchor_terminals :
    (edgeClasses true 0 12).length = 4 ∧ (edgeClasses true 0 21).length = 4 ∧
    (edgeClasses true 0 12).all (fun c => c.contains 1 && !(c.contains 21)) = true ∧
    (edgeClasses true 0 21).all (·.contains 1) = true := by decide
#print axioms shift_anchor_terminals
end Wallis
