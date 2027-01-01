import MathProofs.DyadicRank.LinkedCounter

/-! Two loops for the input side of discovery. The forward loop can
also generate vertex IDs without storing a list. The backward loop
uses a borrow to stop at zero. Both terminate on the cursor alone. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Neighbor
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (Segment segments cursorWidth before before_spec advance advance_spec)
open Radix.PrimeTape (retreat retreat_succ retreat_zero)
variable {n D : ℕ} {S : Type}

private theorem progress {i stop : Word D} (h : (before i stop).1 = true) :
    stop.val - (advance D i.val 1).1.val < stop.val - i.val := by
  rw [before_spec] at h
  have hi : i.val < stop.val := of_decide_eq_true h
  rw [(advance_spec (show i.val+1 < 2^D from Nat.lt_of_le_of_lt hi stop.isLt)).2]
  omega

def ascend (get : ℕ → Option (Fin n)) (step : S → Fin n → S)
    (stop i : Word D) (s : S) : S :=
  if _h : (before i stop).1 then
    match get i.val with
    | none => s
    | some x => ascend get step stop (advance D i.val 1).1 (step s x)
  else s
termination_by stop.val - i.val
decreasing_by exact progress _h

theorem ascend_spec (get : ℕ → Option (Fin n)) (step : S → Fin n → S)
    (stop i : Word D) (s : S) (xs : List (Fin n))
    (he : stop.val = i.val+xs.length)
    (hr : ∀ j, j < xs.length → get (i.val+j) = xs[j]?) :
    ascend get step stop i s = xs.foldl step s := by
  induction xs generalizing i s with
  | nil =>
    simp only [List.length_nil,add_zero] at he
    rw [ascend]
    simp [before_spec,he]
  | cons x xs ih =>
    rw [List.length_cons] at he
    have ht : i.val < stop.val := by omega
    have ha := (advance_spec (show i.val+1 < 2^D from Nat.lt_of_le_of_lt ht stop.isLt)).2
    have hx : get i.val = some x := hr 0 (by simp)
    have hb : (before i stop).1 = true := by simp [before_spec,ht]
    rw [ascend,dite_eq_left hb,hx,List.foldl_cons]
    apply ih
    · rw [ha]; omega
    · intro j hj
      rw [ha,add_assoc,add_comm 1 j]
      exact hr (j+1) (Nat.succ_lt_succ hj)

def vertices (step : S → Fin n → S) (s : S) :=
  ascend (fun j => if h : j < n then some (⟨j,h⟩ : Fin n) else none) step
    (narrow (cursorWidth n) n) (narrow _ 0) s

theorem vertices_spec (step : S → Fin n → S) (s : S) :
    vertices step s = (List.finRange n).foldl step s := by
  unfold vertices
  apply ascend_spec
  · rw [narrow_ok _ _ (Packed.vertex_fit n),narrow_ok (cursorWidth n) 0 (by positivity),
      zero_add,List.length_finRange]
  · intro j hj
    have hj' := hj
    rw [List.length_finRange] at hj'
    rw [narrow_ok (cursorWidth n) 0 (by positivity),zero_add,dite_eq_left hj',
      List.getElem?_eq_getElem hj,List.getElem_finRange]
    rfl

def descend (a : Array (Fin n)) (step : Fin n → S → S) (i : Word D) (s : S) : S :=
  match _h : (retreat i).1 with
  | none => s
  | some j =>
    match a[j.val]? with
    | none => s
    | some x => descend a step j (step x s)
termination_by i.val
decreasing_by exact Linked.retreat_lt _h

theorem descend_spec (a : Array (Fin n)) (step : Fin n → S → S) (i : Word D)
    (s : S) (xs : List (Fin n)) (hs : Segment D a 0 xs.reverse) (hi : i.val = xs.length) :
    descend a step i s = xs.foldl (fun t x => step x t) s := by
  induction xs generalizing i s with
  | nil =>
    rw [descend]
    split
    · rfl
    · rename_i j hj
      rw [retreat_zero _ hi] at hj
      cases hj
  | cons x xs ih =>
    rw [List.reverse_cons] at hs
    obtain ⟨ht,hx⟩ := segments hs
    rw [List.length_reverse,zero_add] at hx
    rw [List.length_cons] at hi
    have he : a[xs.length]? = some x := hx.2 0 (by simp)
    have hv := narrow_ok D xs.length ((Nat.lt_succ_self _).trans (hi.symm.trans_lt i.isLt))
    rw [descend]
    split
    · rename_i hj
      rw [retreat_succ _ _ hi] at hj
      cases hj
    · rename_i j hj
      rw [retreat_succ _ _ hi] at hj
      rw [← Option.some.inj hj,hv,he]
      exact ih _ _ ht hv

theorem reverse_fold (step : Fin n → S → S) (xs : List (Fin n)) (s : S) :
    xs.reverse.foldl (fun t x => step x t) s = xs.foldr step s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons,List.foldl_append,ih,List.foldl_cons,List.foldl_nil,List.foldr_cons]

theorem read_zero (a : Array (Fin n)) (step : Fin n → S → S) (i : Word D)
    (s : S) (xs : List (Fin n)) (ha : a.toList = xs) (hi : i.val = xs.length) :
    descend a step i s = xs.foldr step s := by
  have hs : Segment D a 0 xs.reverse.reverse := by
    rw [List.reverse_reverse]
    refine ⟨by rw [zero_add,← hi]; exact i.isLt,?_⟩
    intro j _
    rw [zero_add,← ha]
    simp
  rw [descend_spec a step i s xs.reverse hs (by rwa [List.length_reverse]),reverse_fold]

end DyadicRank.Sieve.Pinned.Discovery.Neighbor
