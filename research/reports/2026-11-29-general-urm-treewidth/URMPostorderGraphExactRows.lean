import URMPostorderGraphPacked

/-!
Induct on the actual numbered operations. Bound every proposed
score before applying competition. Equality is ordered list equality,
including the key order after a whole right fold.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Bitmap
open Profiles
open Typed (solve collect single pair)
open Simple (records)
variable {p w t m n k : Nat}

def Tables (m w n : Nat) (xs : List (Proposal t))
    (ys : List (BitVec (size t) × BitVec (width m w))) :=
  (∀ x ∈ xs, Good w n x) ∧ ys = xs.map (store (width m w))

theorem Tables.fold {xs : List (Proposal t)} {ys} (le : n ≤ m)
    (h : Tables m w n xs ys) :
    Tables m w n (collect (alg t) xs) (collect (packed t (width m w)) ys) := by
  refine ⟨fun x hx => h.1 x (Winners.subset (alg t) (fun _ _ => rfl) _ hx),?_⟩
  rw [h.2]
  exact collected le h.1

private theorem mapped {α β γ δ : Type} (xs : List α) (a : α → β) (b : γ → δ)
    (f : α → List γ) (g : β → List δ)
    (eq : ∀ x ∈ xs, g (a x) = (f x).map b) :
    (xs.map a).flatMap g = (xs.flatMap f).map b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,eq x List.mem_cons_self,
      ih (fun z m => eq z (List.mem_cons_of_mem _ m))]

private theorem one {xs : List (Proposal t)} {ys} (u : Script.Unary t)
    (le : k ≤ m) (h : Tables m w n xs ys)
    (validRow : ∀ x, Good w n x → ∀ y ∈ single (alg t) u x, Good w k y) :
    Tables m w k (collect (alg t) (xs.flatMap (single (alg t) u)))
      (collect (packed t (width m w)) (ys.flatMap (single (packed t (width m w)) u))) := by
  apply Tables.fold le
  constructor
  · intro y hy
    obtain ⟨x,hx,my⟩ := List.mem_flatMap.mp hy
    exact validRow x (h.1 x hx) y my
  · rw [h.2]
    exact mapped _ _ _ _ _ (fun x m => singleRow _ _ _ (h.1 x m).1)

private theorem small {x : Load t} (h : Degree.bounded x = true) (i : Fin (t+1)) :
    x i ≤ 1 := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

private theorem addBound {a b : Int} (ha : a.natAbs ≤ n*2^w) (hb : b.natAbs ≤ k*2^w) :
    (a+b).natAbs ≤ (n+k)*2^w := by
  rw [Nat.add_mul]
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ha hb)

theorem initialValid (t : Nat) : Valid (initial t) := valid (fun _ => Nat.zero_le _) _

theorem tables (d : Script.Code p w t) (le : (records d).length ≤ m) :
    Tables m w (records d).length (solve (alg t) d) (solve (packed t (width m w)) d) := by
  induction d with
  | leaf =>
    rw [solve,solve]
    apply Tables.fold le
    refine ⟨?_,rfl⟩
    intro x hx
    obtain rfl := List.mem_singleton.mp (show x ∈ [(initial t,0)] from hx)
    exact ⟨initialValid t,Nat.zero_le _⟩
  | add x i d ih =>
    rw [solve,solve]
    apply one _ le (ih le)
    intro a h y hy
    change y ∈ [(a.1,a.2+0)] at hy
    rw [List.mem_singleton,Int.add_zero] at hy
    exact hy.symm ▸ h
  | drop x i d ih =>
    rw [solve,solve]
    apply one _ le (ih le)
    intro a h y hy
    change y ∈ [(forgetKey i a.1,a.2+0)] at hy
    rw [List.mem_singleton,Int.add_zero] at hy
    subst y
    refine ⟨valid ?_ _,h.2⟩
    intro j
    change (if i = j then 0 else a.1.1 j) ≤ 1
    split
    · exact Nat.zero_le _
    exact h.1.1 j
  | edge e i j d ih =>
    rw [records,List.length_append,List.length_singleton] at le
    rw [records,List.length_append,List.length_singleton,solve,solve]
    apply one _ le (ih (by omega))
    intro a h y hy
    obtain ⟨b,test,rfl⟩ := (oneEdge ..).mp hy
    rw [takeOk,Bool.and_eq_true] at test
    refine ⟨valid (small test.2) _,?_⟩
    exact addBound h.2 (k := 1) (by rw [Nat.one_mul]; exact amount b e.2.2.2)
  | join l r il ir =>
    rw [records,List.length_append] at le
    have left := il (by omega)
    have right := ir (by omega)
    rw [records,List.length_append,solve,solve]
    apply Tables.fold le
    constructor
    · intro a ha
      obtain ⟨x,mx,ha'⟩ := List.mem_flatMap.mp ha
      obtain ⟨y,my,m⟩ := List.mem_flatMap.mp ha'
      obtain ⟨test,rfl⟩ := (both ..).mp m
      exact ⟨valid (small test) _,addBound (left.1 x mx).2 (right.1 y my).2⟩
    · rw [left.2,right.2]
      apply mapped
      intro x mx
      exact mapped _ _ _ _ _ (fun y my => pairRow _ _ _ (left.1 x mx).1 (right.1 y my).1)

end URMBitRun.Graph.Bitmap

#print axioms URMBitRun.Graph.Bitmap.Tables.fold
#print axioms URMBitRun.Graph.Bitmap.initialValid
#print axioms URMBitRun.Graph.Bitmap.tables
