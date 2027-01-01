import URMPostorderGraphScript

/-!
Concrete first-hit insertion. Each emitted row has a fixed J-bit key
and an arbitrary payload. Competition changes only the payload; even
a zero or empty result retains its key. The operand length premise of
the postorder theorem follows for every generated table.
-/
namespace URMBitRun.Graph.Script.Keyed
open Trial

abbrev Entry (j : Nat) := BitVec j × Word
abbrev Best := Word → Word → Word

variable {p w j t : Nat}

def pack (e : Entry j) := word e.1 ++ e.2

def read (j : Nat) (x : Word) : Entry j :=
  (top j (x.take j).reverse,x.drop j)

theorem roundtrip (e : Entry j) : read j (pack e) = e := by
  have h : top j (word e.1).reverse = e.1 := by simpa using top_word e.1 []
  rw [pack,read,List.take_left' (length_word _),List.drop_left' (length_word _),h]

def put (best : Best) (x : Entry j) : List (Entry j) → List (Entry j)
  | [] => [x]
  | y::ys => if x.1 = y.1 then (y.1,best x.2 y.2)::ys else y::put best x ys

def insert (j : Nat) (best : Best) (x : Word) : Table → Table
  | [] => [x]
  | y::ys =>
    let u := read j x
    let v := read j y
    if u.1 = v.1 then pack (v.1,best u.2 v.2)::ys else y::insert j best x ys

variable (best : Best)

theorem insert_eq (x : Entry j) (ys : List (Entry j)) :
    insert j best (pack x) (ys.map pack) = (put best x ys).map pack := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,insert,roundtrip,put]
    split <;> simp only [List.map_cons,ih]

theorem collect_eq (xs : List (Entry j)) :
    (xs.map pack).foldr (insert j best) [] = (xs.foldr (put best) []).map pack := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.foldr_cons,ih,insert_eq,List.foldr_cons]

def keys (xs : List (Entry j)) := xs.map fun x => x.1.toFin

theorem keys_put (k : Fin (2^j)) (x : Entry j) (xs : List (Entry j)) :
    k ∈ keys (put best x xs) ↔ k = x.1.toFin ∨ k ∈ keys xs := by
  induction xs with
  | nil => simp [put,keys]
  | cons y ys ih =>
    rw [put]
    split
    · rename_i e
      simp [keys,e]
    · unfold keys at *
      rw [List.map_cons,List.mem_cons,ih,List.map_cons,List.mem_cons,or_left_comm]

theorem distinct_put (x : Entry j) (xs : List (Entry j)) (h : (keys xs).Nodup) :
    (keys (put best x xs)).Nodup := by
  induction xs with
  | nil => simp [put,keys]
  | cons y ys ih =>
    change (y.1.toFin :: keys ys).Nodup at h
    rw [put]
    split
    · exact h
    · rename_i ne
      obtain ⟨miss,nd⟩ := List.nodup_cons.mp h
      refine List.nodup_cons.mpr ⟨?_,ih nd⟩
      change y.1.toFin ∉ keys (put best x ys)
      rw [keys_put]
      intro e
      exact e.elim (fun eq => ne (BitVec.eq_of_toNat_eq (congrArg Fin.val eq.symm))) miss

/-- Applies also to any suffix of the emitted rows. -/
theorem bound (xs : List (Entry j)) :
    ((xs.map pack).foldr (insert j best) []).length ≤ 2^j := by
  have nd : (keys (xs.foldr (put best) [])).Nodup := by
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs ih => exact distinct_put best x _ ih
  have le := nd.length_le_of_subset (l₂ := List.finRange (2^j)) (fun i _ => List.mem_finRange i)
  rw [collect_eq,List.length_map]
  simpa only [keys,List.length_map,List.length_finRange] using le

abbrev Branch (t j : Nat) := Cmd t → Word → Word → Nat → Option (Entry j)

variable (branch : Branch t j) (h : Nat)

def rules : Rules t :=
  ⟨fun c x y k => (branch c x y k).map pack,insert j best⟩

theorem packed (c : Cmd t) (x y : Table) :
    raw h x y ((rules best branch).branch c) = (raw h x y (branch c)).map pack := by
  simp only [raw,rules,List.map_flatMap,List.map_filterMap]

theorem fits (d : Code p w t) : Fits (rules best branch) j h d := by
  have small (c : Cmd t) (x y : Table) : (combine (rules best branch) h c x y).length ≤ 2^j := by
    rw [combine,packed]; exact bound best _
  induction d <;> rw [Fits.eq_def,table] <;> exact ⟨small _ _ _,by first | trivial | assumption | constructor <;> assumption⟩

theorem scheduled (d : Code p w t) :
    let a := rules best branch
    (rounds (j+(j+h)) d.nodes).foldr (fun u => (jobs a).event j h (value u))
      ((emit d [],[]),[]) = (([],[table a h d]),[]) :=
  Script.scheduled _ _ _ d (fits best branch h d)

end URMBitRun.Graph.Script.Keyed

#print axioms URMBitRun.Graph.Script.Keyed.roundtrip
#print axioms URMBitRun.Graph.Script.Keyed.collect_eq
#print axioms URMBitRun.Graph.Script.Keyed.distinct_put
#print axioms URMBitRun.Graph.Script.Keyed.bound
#print axioms URMBitRun.Graph.Script.Keyed.packed
#print axioms URMBitRun.Graph.Script.Keyed.fits
#print axioms URMBitRun.Graph.Script.Keyed.scheduled
