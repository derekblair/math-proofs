import MathProofs.DyadicRank.StoredWalkRows

/-! Bucket nonreturning walks by last vertex. Register the last vertex
only on its first insertion, so subsequent loops need no dense sweep. -/
namespace DyadicRank.StoredWalk
variable {n : Nat}

theorem hits_nodup (N : Graph n) (x : Fin n) : (hits N x).Nodup := by
  apply List.Pairwise.filter
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro z _
    exact List.pairwise_map.mpr ((unique_nodup (N z)).imp
      (fun h he => h (congrArg Prod.snd he)))
  · refine (unique_nodup (N x)).imp ?_
    intro a b h u hu v hv
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact fun he => h (congrArg Prod.fst he)

structure Bins (n : Nat) where
  keys : List (Fin n)
  mids : Fin n → List (Fin n)

def push (a : Hit n) (b : Bins n) : Bins n :=
  ⟨if b.mids a.2 = [] then a.2 :: b.keys else b.keys,
   fun y => if y = a.2 then a.1 :: b.mids y else b.mids y⟩

def bins : List (Hit n) → Bins n
  | [] => ⟨[], fun _ => []⟩
  | a :: as => push a (bins as)

theorem mem_mids (as : List (Hit n)) (z y : Fin n) :
    z ∈ (bins as).mids y ↔ (z, y) ∈ as := by
  induction as with
  | nil => simp [bins]
  | cons a as ih =>
    obtain ⟨u,v⟩ := a
    by_cases h : y = v
    · subst y
      simp [bins, push, ih]
    · simp [bins, push, h, ih]

theorem mids_nodup {as : List (Hit n)} (h : as.Nodup) (y : Fin n) :
    ((bins as).mids y).Nodup := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨u,v⟩ := a
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp h
    by_cases e : y = v
    · subst y
      simp only [bins, push, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun h' => hn ((mem_mids as u v).mp h'), ih ht⟩
    · simpa [bins, push, e] using ih ht

theorem mem_keys (as : List (Hit n)) (y : Fin n) :
    y ∈ (bins as).keys ↔ (bins as).mids y ≠ [] := by
  induction as with
  | nil => simp [bins]
  | cons a as ih =>
    by_cases e : y = a.2
    · subst y
      by_cases h : (bins as).mids a.2 = [] <;> simp [bins, push, h, ih]
    · by_cases h : (bins as).mids a.2 = [] <;> simp [bins, push, h, ih, e]

theorem keys_nodup (as : List (Hit n)) : (bins as).keys.Nodup := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    simp only [bins, push]
    split
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun he => (mem_keys as _).mp he h, ih⟩
    · exact ih

def group (N : Graph n) (x : Fin n) := bins (hits N x)

theorem middle_spec (N : Graph n) (x y z : Fin n) :
    z ∈ (group N x).mids y ↔ z ∈ N x ∧ y ∈ N z ∧ y ≠ x :=
  (mem_mids _ _ _).trans (mem_hits N x z y)

theorem key_spec (N : Graph n) (x y : Fin n) :
    y ∈ (group N x).keys ↔ ∃ z, z ∈ N x ∧ y ∈ N z ∧ y ≠ x := by
  rw [show y ∈ (group N x).keys ↔ (group N x).mids y ≠ [] from mem_keys _ _]
  constructor
  · intro h
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨z, (middle_spec N x y z).mp hz⟩
  · rintro ⟨z,hz⟩ he
    have h := (middle_spec N x y z).mpr hz
    rw [he] at h
    exact List.not_mem_nil h

end DyadicRank.StoredWalk
