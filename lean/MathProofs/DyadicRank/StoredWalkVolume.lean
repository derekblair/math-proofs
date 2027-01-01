import MathProofs.DyadicRank.StoredWalkBins

/-! The active keys cost one visit per nonempty list. The sum of all
list lengths is exactly the number of nonreturning two-edge walks. -/
namespace DyadicRank.StoredWalk
variable {n : Nat}

def volume (f : Fin n → List (Fin n)) (ks : List (Fin n)) :=
  (ks.map fun y => (f y).length).sum

theorem volume_step (f : Fin n → List (Fin n)) (ks : List (Fin n))
    (hk : ks.Nodup) (z y : Fin n) :
    volume (fun t => if t = y then z :: f t else f t) ks =
      volume f ks + if y ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp [volume]
  | cons a ks ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hk
    unfold volume at ih ⊢
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih ht]
    by_cases he : a = y
    · subst a
      simp [ha, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    · simp [he, Ne.symm he, Nat.add_assoc]

theorem volume_bins (as : List (Hit n)) :
    volume (bins as).mids (bins as).keys = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have h := volume_step (bins as).mids _ (keys_nodup as) a.1 a.2
    simp only [mem_keys, ih] at h
    simp only [bins, push, List.length_cons]
    by_cases he : (bins as).mids a.2 = []
    · rw [ite_eq_left he]
      unfold volume at h ⊢
      rw [List.map_cons, List.sum_cons, h]
      simp [he, Nat.add_comm]
    · rw [ite_eq_right he, h, ite_eq_left he]

theorem keys_le (as : List (Hit n)) : (bins as).keys.length ≤ as.length := by
  induction as with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [bins, push, List.length_cons]
    split
    · exact Nat.succ_le_succ ih
    · omega

def totalOn {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

theorem total_mono {α : Type} (xs : List α) {f g : α → Nat} (h : ∀ x, f x ≤ g x) :
    totalOn xs f ≤ totalOn xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => exact Nat.add_le_add (h x) ih

def active (N : Graph n) := totalOn (List.finRange n) fun x => (group N x).keys.length
def useful (N : Graph n) := totalOn (List.finRange n) fun x => (hits N x).length
def walks (N : Graph n) := totalOn (List.finRange n) fun x => (scan N x).length

theorem survey (N : Graph n) : active N ≤ useful N ∧ useful N ≤ walks N :=
  ⟨total_mono _ (fun x => keys_le (hits N x)), total_mono _ (hits_le N)⟩

end DyadicRank.StoredWalk
