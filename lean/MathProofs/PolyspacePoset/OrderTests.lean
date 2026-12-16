import MathProofs.PolyspacePoset.Deadlines

/-! Interpret each deadline in a full permutation. A lower endpoint
asks for some later witness and an upper endpoint for all of them. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] {H S : Finset α} {v w u r : List α}
  {x z : α} {ps : List (α × Endpoint α)}

def Ordered (v w : List α) := w.Pairwise fun x y => v.idxOf x < v.idxOf y

theorem race_order (hn : w.Nodup) (h : race (active ps) v ∅ w) : Ordered v w := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton u x ih =>
    rw [race_snoc,empty_union] at h
    refine List.pairwise_append.mpr ⟨ih (List.nodup_append.mp hn).1 h.2,by simp,?_⟩
    intro y hy z hz
    obtain rfl := List.mem_singleton.mp hz
    exact h.1 _ (mem_union_left _ (mem_insert_of_mem (List.mem_toFinset.mpr hy)))
      ((List.nodup_append.mp hn).2.2 y hy _ (List.mem_singleton_self _))

theorem preceding (o : Ordered v (u ++ z :: r)) {y : α} (m : y ∈ u ++ z :: r) :
    y ∈ u ↔ v.idxOf y < v.idxOf z := by
  obtain ⟨_,g,t⟩ := List.pairwise_append.mp o
  refine ⟨fun h => t _ h _ (List.mem_cons_self ..),fun h => ?_⟩
  rcases List.mem_append.mp m with a|a
  · exact a
  rcases List.mem_cons.mp a with rfl|a
  · exact False.elim (lt_irrefl _ h)
  · exact False.elim (h.not_ge ((List.pairwise_cons.mp g).1 _ a).le)

theorem through (o : Ordered v (u ++ z :: r)) :
    insert z u.toFinset = (u ++ z :: r).toFinset.filter (fun y => v.idxOf y ≤ v.idxOf z) := by
  ext y
  simp only [mem_insert,List.mem_toFinset,mem_filter]
  constructor
  · rintro (rfl|a)
    · exact ⟨by simp,le_rfl⟩
    · have m := List.mem_append_left (z::r) a
      exact ⟨m,((preceding o m).mp a).le⟩
  · rintro ⟨m,k⟩
    rcases k.eq_or_lt with eq|lt
    · rcases List.mem_append.mp m with a|a
      · exact .inr a
      rcases List.mem_cons.mp a with rfl|a
      · exact .inl rfl
      · exact False.elim (((List.pairwise_cons.mp (List.pairwise_append.mp o).2.1).1 _ a).ne eq.symm)
    exact .inr ((preceding o m).mpr lt)

theorem race_iff (A : Finset α → Finset α) (v : List α) (S : Finset α) (w : List α) :
    race A v S w ↔ ∀ u z r, w = u ++ z :: r → peak (A (insert z (S ∪ u.toFinset))) z v := by
  induction w generalizing S with
  | nil => simp [race]
  | cons x w ih =>
    rw [race,ih]
    constructor
    · rintro ⟨a,b⟩ u z r e
      cases u with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        simpa using a
      | cons y u =>
        obtain ⟨rfl,h⟩ := List.cons.inj e
        simpa only [List.toFinset_cons,union_insert,insert_union] using b u z r h
    · intro h
      refine ⟨by simpa using h [] x w rfl,?_⟩
      intro u z r e
      simpa only [List.toFinset_cons,union_insert,insert_union] using
        h (x::u) z r (by rw [e]; rfl)

def below (v : List α) (a : α) : Endpoint α → Prop
  | .lo L => ∃ y ∈ L, v.idxOf a < v.idxOf y
  | .hi U => ∀ y ∈ U, v.idxOf a < v.idxOf y

def obeys (v : List α) (H : Finset α) (a : α) (e : Endpoint α) :=
  ∀ z ∈ H, reached (H.filter (fun y => v.idxOf y ≤ v.idxOf z)) e = true → v.idxOf a < v.idxOf z

theorem below_iff {a : α} {e : Endpoint α}
    (s : (match e with | .lo L => L | .hi U => U) ⊆ H) :
    below v a e ↔ nonzero e = true ∧ obeys v H a e := by
  cases e with
  | lo L =>
    simp only [below,nonzero,decide_eq_true_eq,obeys,reached]
    constructor
    · rintro ⟨y,hy,k⟩
      exact ⟨nonempty_iff_ne_empty.mp ⟨y,hy⟩,fun z _ sub => k.trans_le (mem_filter.mp (sub hy)).2⟩
    · rintro ⟨ne,h⟩
      obtain ⟨z,hz,m⟩ := exists_max_image L (fun y => v.idxOf y) (nonempty_iff_ne_empty.mpr ne)
      exact ⟨z,hz,h _ (s hz) fun y hy => mem_filter.mpr ⟨s hy,m y hy⟩⟩
  | hi U =>
    simp only [below,nonzero,true_and,obeys,reached,decide_eq_true_eq,not_disjoint_iff]
    exact ⟨fun h _ _ ⟨y,hy,k⟩ => (h y hy).trans_le (mem_filter.mp k).2,
      fun h z hz => h _ (s hz) ⟨z,hz,mem_filter.mpr ⟨s hz,le_rfl⟩⟩⟩

end PolyspacePoset.Volume
