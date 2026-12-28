import MathProofs.DyadicRank.WalkRows

/-! Create a bucket on the first surviving visit to its endpoint.
Only the touched list needs to be traversed after the last update. -/
namespace DyadicRank.Sieve.Pinned.Discovery
open Route (Trie Input fetch write)
variable {n : ℕ}

structure Buckets (n : ℕ) where
  table : Trie (List (Fin n))
  touched : List (Fin n)

def images (u : Buckets n) (y : Fin n) := (fetch u.table y).1.getD []

def record (a y : Fin n) (u : Buckets n) : Buckets n :=
  let l := images u y
  ⟨(write u.table y (a::l)).1,if l = [] then y::u.touched else u.touched⟩

theorem read_record (a y z : Fin n) (u : Buckets n) :
    images (record a y u) z = if z = y then a::images u y else images u z := by
  by_cases h : z = y <;> simp [images,record,h]

def Indexed (u : Buckets n) : Prop :=
  u.touched.Nodup ∧ ∀ y, y ∈ u.touched ↔ images u y ≠ []

theorem record_indexed (a y : Fin n) (u : Buckets n) (hu : Indexed u) :
    Indexed (record a y u) := by
  have ht : (record a y u).touched =
      if images u y = [] then y::u.touched else u.touched := rfl
  constructor
  · rw [ht]
    split
    next h => exact List.nodup_cons.mpr ⟨fun hy => (hu.2 y).mp hy h,hu.1⟩
    next => exact hu.1
  · intro z
    rw [ht,read_record]
    by_cases h : z = y
    · subst z
      by_cases he : images u y = []
      · simp [he]
      · have hy := (hu.2 y).mpr he
        simp [he,hy]
    · split <;> simp [h,hu.2 z]

def group (x : Fin n) : List (Key n) → Buckets n
  | [] => ⟨.nil,[]⟩
  | (a,y)::es =>
    if a ≠ x ∧ a ≠ y then record a y (group x es) else group x es

theorem group_indexed (x : Fin n) (es : List (Key n)) :
    Indexed (group x es) ∧ (group x es).touched.length ≤ es.length := by
  induction es with
  | nil => simp [Indexed,group,images]
  | cons t es ih =>
    obtain ⟨a,y⟩ := t
    rw [group,List.length_cons]
    split
    · refine ⟨record_indexed a y _ ih.1,?_⟩
      simp only [record]
      split
      · exact Nat.succ_le_succ ih.2
      · exact ih.2.trans (Nat.le_succ _)
    · exact ⟨ih.1,ih.2.trans (Nat.le_succ _)⟩

theorem mem_group (x : Fin n) (es : List (Key n)) (a y : Fin n) :
    a ∈ images (group x es) y ↔ a ≠ x ∧ a ≠ y ∧ (a,y) ∈ es := by
  induction es with
  | nil => simp [group,images]
  | cons t es ih =>
    obtain ⟨b,z⟩ := t
    by_cases h : b ≠ x ∧ b ≠ z
    · by_cases hy : y = z
      · subst z
        by_cases ha : a = b
        · subst b
          simp [group,h.1,h.2,read_record]
        · simp [group,h,read_record,ha,ih]
      · simp [group,h,read_record,hy,ih]
    · by_cases ht : (a,y) = (b,z)
      · cases ht
        rw [group,ite_eq_right h,ih]
        exact ⟨fun hu => False.elim (h ⟨hu.1,hu.2.1⟩),
          fun hu => False.elim (h ⟨hu.1,hu.2.1⟩)⟩
      · simp only [group,ite_eq_right h,ih,List.mem_cons,ht,false_or]

theorem group_nodup (x : Fin n) (es : List (Key n)) (hd : es.Nodup) (y : Fin n) :
    (images (group x es) y).Nodup := by
  induction es with
  | nil => simp [group,images]
  | cons t es ih =>
    obtain ⟨a,z⟩ := t
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hd
    by_cases h : a ≠ x ∧ a ≠ z
    · rw [group,ite_eq_left h,read_record]
      split
      next hy =>
        subst z
        exact List.nodup_cons.mpr ⟨fun he => ha ((mem_group x es a y).mp he).2.2,ih ht⟩
      next => exact ih ht
    · simpa only [group,ite_eq_right h] using ih ht

theorem bucket_spec (N : Input n) (x y : Fin n) :
    let l := images (group x (events (prepare N).1 x)) y
    l.Nodup ∧ l.toFinset = allowed N x y := by
  obtain ⟨hd,he⟩ := events_spec N x
  refine ⟨group_nodup x _ hd y,?_⟩
  ext a
  rw [List.mem_toFinset,mem_group,he,mem_allowed]

end DyadicRank.Sieve.Pinned.Discovery
