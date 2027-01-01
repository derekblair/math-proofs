import URMPostorderGraphOptimal
import URMPostorderGraphWork
import URMPostorderGraphOrdinal

/-!
Size of the signed tables, requests and competitions on the actual
numbered tree. The key bound counts directories, not the choices
that can realize a directory.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Profiles
open Typed
open Script (Code)
variable {p w t : Nat} {es : List (Row p w)}

theorem rows (d : Code p w t) (nd : Fresh d) :
    (solve (alg t) d).length ≤ capacity (t+1) := by
  have sub : (solve (alg t) d).map Prod.fst ⊆ keys t := by
    intro x m
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
    obtain ⟨f,ok,rfl⟩ := realized d nd a ma
    exact listed _ (bit f ok) _
  have h := (distinct d).length_le_of_subset sub
  rwa [List.length_map,(sizes t).2.2] at h

theorem binary (t : Nat) : Work.Binary (alg t) where
  start := Nat.le_succ _
  unary u k := by
    change (unary u k).length ≤ 2
    cases u with
    | add | drop => exact Nat.le_succ _
    | edge i j a b z =>
      rw [unary,List.length_map]
      exact List.length_filter_le _ _
  join x y := by
    change (join x y).length ≤ 2
    unfold join
    split <;> simp

theorem fits (t : Nat) : Ordinal.Fits (alg t) 1 :=
  ⟨(binary t).start,(binary t).unary,(binary t).join⟩

theorem costs (h : Simple.Promise es) :
    let t := width es
    let D := (tree es).nodes
    let r := Work.run (alg t) (tree es)
    r.rows = solve (alg t) (tree es) ∧
    probe (initial t) r.rows = Reference.solve es ∧
    Work.Bound (capacity (t+1)) D r.cost ∧
    D ≤ URMSeparator.Slots.budget es.length t ∧
    t ≤ 4*(URMSeparator.Build.treewidth names es+1) := by
  intro t D r
  have pos : 1 ≤ capacity (t+1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have le := (resources es).2
  rw [Script.length_emit,List.length_nil,Nat.add_zero] at le
  have same : r.rows = solve (alg t) (tree es) := Work.correct ..
  exact ⟨same,by rw [same]; exact equivalent h,
    Work.tree (alg t) (binary t) pos rows (tree es) (Simple.root h).2.2.2.1,le,(resources es).1⟩

def cap (t : Nat) := 2*2^(t+1)

theorem small (xs : List (Entry t)) : (normal xs).length ≤ cap t :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (sizes t).2.1)

theorem pairSize (xs ys : List (Entry t)) :
    (product xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    unfold product at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem localSizes (xs ys : List (Entry t)) (i j : Fin (t+1)) (f : Load t) (b : Bool) :
    (trim i f (normal xs)).length ≤ cap t ∧
    (alternatives i j b (normal xs)).length ≤ 2*cap t ∧
    (product (normal xs) (normal ys)).length ≤ cap t*cap t := by
  have count (us : List (Entry t)) : (alternatives i j b us).length = 2*us.length := by
    induction us with
    | nil => simp [alternatives]
    | cons x us ih =>
      unfold alternatives at *
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
      simp only [List.length_cons,List.length_nil]
      omega
  rw [trim,List.length_map,count,pairSize]
  exact ⟨Nat.le_trans (List.length_filter_le _ _) (small _),
    Nat.mul_le_mul_left _ (small _),Nat.mul_le_mul (small _) (small _)⟩

end URMBitRun.Graph.Profiles

#print axioms URMBitRun.Graph.Profiles.rows
#print axioms URMBitRun.Graph.Profiles.binary
#print axioms URMBitRun.Graph.Profiles.fits
#print axioms URMBitRun.Graph.Profiles.costs
#print axioms URMBitRun.Graph.Profiles.small
#print axioms URMBitRun.Graph.Profiles.pairSize
#print axioms URMBitRun.Graph.Profiles.localSizes
