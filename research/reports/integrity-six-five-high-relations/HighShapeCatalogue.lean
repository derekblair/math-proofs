import Mathlib

namespace HighShapeCatalogue

abbrev Edge := ℕ × ℕ
def labels : List ℕ := List.range 5
def upper : List Edge :=
  labels.flatMap fun i => (labels.filter (fun j => i<j)).map fun j => (i,j)

def bit (m : ℕ) (e : Edge) : Bool := m.testBit (upper.idxOf e)

def transitive : ℕ → Bool := fun m =>
 labels.all fun i => labels.all fun j => labels.all fun k =>
  if i<j ∧ j<k then !(bit m (i,j) && bit m (j,k)) || bit m (i,k) else true

def size (m : ℕ) := (upper.filter (bit m)).length

def candidates := (List.range 1024).filter (fun m => decide (7 ≤ size m) && transitive m)

def forms : List (List Edge) :=
 [[(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(4,2)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(3,2),(4,2)],
  [(0,1),(0,2),(0,3),(1,2),(1,3),(4,2),(4,3)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(2,3),(4,3)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(4,2),(4,3)],
  [(0,1),(0,2),(0,3),(1,2),(1,3),(4,1),(4,2),(4,3)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(4,3)],
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]]

def encoding (E : List Edge) : ℕ :=
 if E.all (fun e => e.1<e.2) then
   E.foldl (fun m e => m ||| 2^(upper.idxOf e)) 0
 else 1024

def perms : List (List ℕ) := labels.flatMap fun a =>
  labels.flatMap fun b => labels.flatMap fun c => labels.flatMap fun d =>
    (labels.map fun e => [a,b,c,d,e]).filter (fun p => decide p.Nodup)

def orbitCodes : List ℕ := forms.flatMap fun E =>
 perms.flatMap fun p =>
  let T := E.map fun (i,j) => (p[i]!,p[j]!)
  [encoding T,encoding (T.map Prod.swap)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem checked : candidates.all (fun m => orbitCodes.contains m) = true := by
  decide +kernel

theorem coverage (m : ℕ) (hm : m<1024)
    (hsize : 7 ≤ size m) (hc : transitive m = true) : m ∈ orbitCodes := by
  have hw : m ∈ candidates := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr hm,by simp [hsize,hc]⟩
  exact List.contains_iff_mem.mp ((List.all_eq_true.mp checked) _ hw)

theorem intersection_step {α : Type*} [DecidableEq α] {x : α}
    {A B : Finset α} (hA : x∈A) (hB : x∈B) : x∈A∩B :=
  Finset.mem_inter.mpr ⟨hA,hB⟩

theorem all_tests_keep_true_cut {α : Type*} [DecidableEq α] {x : α}
    (A : Finset α) (T : List (Finset α)) (hA : x∈A)
    (hT : ∀ B∈T, x∈B) :
    x ∈ T.foldl (· ∩ ·) A := by
  induction T generalizing A with
  | nil => exact hA
  | cons B T ih =>
    change x ∈ T.foldl (· ∩ ·) (A∩B)
    exact ih _ (intersection_step hA (hT _ List.mem_cons_self)) fun C h => hT C (List.mem_cons_of_mem _ h)

#print axioms checked
#print axioms coverage
#print axioms all_tests_keep_true_cut
end HighShapeCatalogue
