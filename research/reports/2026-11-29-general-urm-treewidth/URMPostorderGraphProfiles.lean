import URMPostorderGraphReference

/-!
A bounded directory for all possible rivals of one candidate. The
agreement bit concerns the edges, not the loads. Place each result in
a fixed order, independently of which choice first realized it.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Profiles
open Degree Reference
variable {t p w : Nat}

abbrev Load (t : Nat) := Fin (t+1) → Nat
abbrev Entry (t : Nat) := Load t × Bool
abbrev Key (t : Nat) := Load t × List (Entry t)

instance loadEq : DecidableEq (Load t) := fun f g =>
  decidable_of_iff ((List.finRange (t+1)).all (fun i => decide (f i = g i)) = true)
    (by
      rw [List.all_eq_true]
      exact ⟨fun h => funext fun i => of_decide_eq_true (h i (List.mem_finRange i)),
        fun h i _ => decide_eq_true (congrFun h i)⟩)

def loads (t : Nat) : List (Load t) :=
  (subfiles (List.finRange (t+1))).map fun xs i => if i ∈ xs then 1 else 0

def catalog (t : Nat) : List (Entry t) :=
  (loads t).map (·,true) ++ (loads t).map (·,false)

def normal (xs : List (Entry t)) := (catalog t).filter fun a => decide (a ∈ xs)

def keys (t : Nat) := (loads t).flatMap fun x => (subfiles (catalog t)).map (x,·)

def capacity (b : Nat) := 2^b * 2^(2*2^b)

theorem sizes (t : Nat) :
    (loads t).length = 2^(t+1) ∧ (catalog t).length = 2*2^(t+1) ∧
    (keys t).length = capacity (t+1) := by
  have l : (loads t).length = 2^(t+1) := by rw [loads,List.length_map,size,List.length_finRange]
  have u : (catalog t).length = 2*2^(t+1) := by
    rw [catalog,List.length_append,List.length_map,List.length_map,l,Nat.two_mul]
  refine ⟨l,u,?_⟩
  have len (xs : List (Load t)) :
      (xs.flatMap fun x => (subfiles (catalog t)).map (x,·)).length =
        xs.length * 2^(2*2^(t+1)) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,size,u,ih,
        List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
  rw [keys,len,l,capacity]

private theorem filtered {α : Type} (f : α → Bool) (xs : List α) :
    xs.filter f ∈ subfiles xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons e xs ih =>
    rw [subfiles,List.filter_cons]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

theorem loads_iff (f : Load t) : f ∈ loads t ↔ ∀ i, f i ≤ 1 := by
  rw [loads,List.mem_map]
  constructor
  · rintro ⟨xs,_,rfl⟩ i
    change (if i ∈ xs then 1 else 0) ≤ 1
    split <;> decide
  · intro le
    refine ⟨_,filtered (fun i => decide (f i = 1)) _,?_⟩
    funext i
    simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    have := le i
    split <;> omega

theorem catalog_iff (x : Entry t) : x ∈ catalog t ↔ ∀ i, x.1 i ≤ 1 := by
  obtain ⟨f,b⟩ := x
  cases b <;> simp [catalog,loads_iff]

theorem normal_iff (x : Entry t) (xs : List (Entry t)) :
    x ∈ normal xs ↔ (∀ i, x.1 i ≤ 1) ∧ x ∈ xs := by
  rw [normal,List.mem_filter,catalog_iff,decide_eq_true_eq]

theorem listed (f : Load t) (le : ∀ i, f i ≤ 1) (xs : List (Entry t)) :
    (f,normal xs) ∈ keys t :=
  List.mem_flatMap.mpr ⟨f,(loads_iff f).mpr le,List.mem_map.mpr ⟨_,filtered _ _,rfl⟩⟩

def zero (t : Nat) : Load t := fun _ => 0

def clear (i : Fin (t+1)) (f : Load t) : Load t := fun j => if i = j then 0 else f j

def trim (i : Fin (t+1)) (f : Load t) (xs : List (Entry t)) :=
  ((xs.filter fun x => decide (f i = x.1 i)).map fun x => (clear i x.1,x.2))

def extend (i j : Fin (t+1)) (take : Bool) (x : Entry t) (b : Bool) : Entry t :=
  (fun k => x.1 k + hits b i j k, x.2 && decide (take = b))

def alternatives (i j : Fin (t+1)) (take : Bool) (xs : List (Entry t)) :=
  xs.flatMap fun x => [false,true].map (extend i j take x)

def fuse (x y : Entry t) : Entry t := (fun k => x.1 k + y.1 k, x.2 && y.2)

def product (xs ys : List (Entry t)) := xs.flatMap fun x => ys.map (fuse x)

def raw (f : Choice p w) : Script.Code p w t → List (Entry t)
  | .leaf => [(zero t,true)]
  | .add _ _ d => raw f d
  | .drop _ i d => trim i (run f d).load (normal (raw f d))
  | .edge e i j d => alternatives i j (f e) (normal (raw f d))
  | .join l r => product (normal (raw f l)) (normal (raw f r))

def key (f : Choice p w) (d : Script.Code p w t) : Key t :=
  ((run f d).load,normal (raw f d))

end URMBitRun.Graph.Profiles

#print axioms URMBitRun.Graph.Profiles.sizes
#print axioms URMBitRun.Graph.Profiles.loads_iff
#print axioms URMBitRun.Graph.Profiles.catalog_iff
#print axioms URMBitRun.Graph.Profiles.normal_iff
#print axioms URMBitRun.Graph.Profiles.listed
