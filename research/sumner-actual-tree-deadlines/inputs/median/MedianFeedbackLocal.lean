import Mathlib.Data.List.Perm.Basic

namespace SumnerMedian
variable {V : Type*}

def one (b : Bool) : Nat := if b then 1 else 0

def vs (arc : V → V → Bool) (v : V) (l : List V) : Nat :=
  (l.map fun u => one (arc v u)).sum

def sv (arc : V → V → Bool) (l : List V) (v : V) : Nat :=
  (l.map fun u => one (arc u v)).sum

def score (arc : V → V → Bool) : List V → Nat
  | [] => 0
  | x :: xs => vs arc x xs + score arc xs

theorem moveLast (arc : V → V → Bool) (l : List V) (v : V) :
    score arc (l ++ [v]) = score arc l + sv arc l v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [score, vs, sv, List.map_append, ih]
    omega

theorem oppositeSeats (arc : V → V → Bool) (l : List V) (v : V)
    (orient : ∀ x ∈ l, arc x v = !(arc v x)) :
    sv arc l v + vs arc v l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := orient x (by simp)
    have hs := ih (fun z hz => orient z (by simp [hz]))
    have hpair : one (arc x v) + one (arc v x) = 1 := by
      rw [hx]
      cases arc v x <;> decide
    change one (arc x v) + sv arc xs v + (one (arc v x) + vs arc v xs) = xs.length + 1
    omega

theorem lastFeedback (arc : V → V → Bool) (l : List V) (v : V)
    (orient : ∀ x ∈ l, arc x v = !(arc v x))
    (optimal : score arc (v :: l) ≤ score arc (l ++ [v])) :
    l.length ≤ 2 * sv arc l v := by
  rw [moveLast] at optimal
  change vs arc v l + score arc l ≤ _ at optimal
  have h := oppositeSeats arc l v orient
  omega

theorem firstFeedback (arc : V → V → Bool) (l : List V) (v : V)
    (orient : ∀ x ∈ l, arc x v = !(arc v x))
    (optimal : score arc (l ++ [v]) ≤ score arc (v :: l)) :
    l.length ≤ 2 * vs arc v l := by
  rw [moveLast] at optimal
  change _ ≤ vs arc v l + score arc l at optimal
  have h := oppositeSeats arc l v orient
  omega

def cross (arc : V → V → Bool) (a b : List V) := (a.map fun x => vs arc x b).sum

theorem scoreAppend (arc : V → V → Bool) (a b : List V) :
    score arc (a ++ b) = score arc a + score arc b + cross arc a b := by
  induction a with
  | nil => simp [score, cross]
  | cons x xs ih =>
    have hx : vs arc x (xs ++ b) = vs arc x xs + vs arc x b := by
      simp [vs, List.map_append]
    change vs arc x (xs ++ b) + score arc (xs ++ b) =
      vs arc x xs + score arc xs + score arc b + (vs arc x b + cross arc xs b)
    rw [hx, ih]
    omega

theorem permSum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap x y l => simp [Nat.add_left_comm]
  | trans p q ih1 ih2 => exact ih1.trans ih2

theorem scoreContext (arc : V → V → Bool) (a b : List V) {u t : List V}
    (perm : u.Perm t) :
    score arc (a ++ u ++ b) ≤ score arc (a ++ t ++ b) ↔
    score arc u ≤ score arc t := by
  have h1 : cross arc a u = cross arc a t := by
    unfold cross
    congr 1
    apply List.map_congr_left
    intro x hx
    exact permSum (perm.map (fun z => one (arc x z)))
  have h2 : cross arc (a ++ u) b = cross arc (a ++ t) b :=
    permSum ((List.Perm.refl a).append perm |>.map (fun x => vs arc x b))
  simp only [scoreAppend, h1, h2]
  omega

theorem hostLastFeedback (arc : V → V → Bool) (a l b : List V) (v : V)
    (orient : ∀ x ∈ l, arc x v = !(arc v x))
    (optimal : ∀ u, (a ++ (l ++ [v]) ++ b).Perm u →
      score arc u ≤ score arc (a ++ (l ++ [v]) ++ b)) :
    l.length ≤ 2 * sv arc l v := by
  have hm : (v :: l).Perm (l ++ [v]) := by simpa only [List.singleton_append] using (List.perm_append_comm : ([v] ++ l).Perm (l ++ [v]))
  apply lastFeedback arc l v orient
  apply (scoreContext arc a b hm).mp
  exact optimal _ (((List.Perm.refl a).append hm.symm).append (List.Perm.refl b))

theorem hostFirstFeedback (arc : V → V → Bool) (a l b : List V) (v : V)
    (orient : ∀ x ∈ l, arc x v = !(arc v x))
    (optimal : ∀ u, (a ++ (v :: l) ++ b).Perm u →
      score arc u ≤ score arc (a ++ (v :: l) ++ b)) :
    l.length ≤ 2 * vs arc v l := by
  have hm : (v :: l).Perm (l ++ [v]) := by simpa only [List.singleton_append] using (List.perm_append_comm : ([v] ++ l).Perm (l ++ [v]))
  apply firstFeedback arc l v orient
  apply (scoreContext arc a b hm.symm).mp
  exact optimal _ (((List.Perm.refl a).append hm).append (List.Perm.refl b))

#print axioms hostLastFeedback
#print axioms hostFirstFeedback
#print axioms scoreContext
#print axioms lastFeedback
#print axioms firstFeedback
end SumnerMedian
