import MathProofs.PolyspacePoset.TraceFlight

/-! Pop the two unary fields and push the reversed word.
Before the final bank switch, each transfer only decreases
the occupied size. The bank switch uses the recovery bound. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division
namespace Weighted

variable {c : Hardware} {w : ℕ} {dim : Strip}

theorem tick {x y : Stage c} (h : storage x ≤ w) (g : storage y ≤ w) (e : move x = y) :
    Flight (system c) w 1 x y := Flight.one h trivial e g

def loaded (c : Hardware) (dim h k v : Strip) : Stage c :=
  .post (pack c.recovery 0 (desk v h k [] [] [] dim))

theorem move_word (u h k v : Strip)
    (start : storage (Stage.getV (c := c) dim (u.map Mark.bit) h k v) ≤ w)
    (stop : storage (loaded c dim h k (u.reverse++v)) ≤ w) :
    Flight (system c) w (u.length+1) (.getV dim (u.map Mark.bit) h k v)
      (loaded c dim h k (u.reverse++v)) := by
  induction u generalizing v with
  | nil => exact Flight.one start trivial rfl stop
  | cons a u ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at stop ⊢
    have next : storage (Stage.getV (c := c) dim (u.map Mark.bit) h k (a::v)) ≤ w := by
      simp only [storage,List.length_map,List.length_cons] at start ⊢
      omega
    have m := tick start next rfl
    exact (m.trans (ih (a::v) next stop)).more (by rw [List.length_cons]; omega)

theorem move_k (u h k : Strip) (i : ℕ)
    (start : storage (Stage.getK (c := c) dim ((putNat i++u).map Mark.bit) h k) ≤ w) :
    Flight (system c) w (i+1) (.getK dim ((putNat i++u).map Mark.bit) h k)
      (.getV dim (u.map Mark.bit) h (dimension i++k) []) := by
  induction i generalizing k with
  | zero =>
    refine Flight.one start trivial rfl ?_
    simp only [system,storage,List.length_map,List.length_append,nat_len,dimension,
      List.length_replicate,List.length_nil] at start ⊢
    omega
  | succ i ih =>
    have next : storage (Stage.getK (c := c) dim ((putNat i++u).map Mark.bit) h (true::k)) ≤ w := by
      simp only [storage,List.length_map,List.length_append,nat_len,List.length_cons] at start ⊢
      omega
    have m := tick start next rfl
    rw [show dimension (i+1)++k = dimension i++(true::k) by
      simp only [dimension,List.replicate_succ',List.append_assoc,List.singleton_append]]
    exact (m.trans (ih (true::k) next)).more (by omega)

theorem move_h (u h : Strip) (i : ℕ)
    (start : storage (Stage.getH (c := c) dim ((putNat i++u).map Mark.bit) h) ≤ w) :
    Flight (system c) w (i+1) (.getH dim ((putNat i++u).map Mark.bit) h)
      (.getK dim (u.map Mark.bit) (dimension i++h) []) := by
  induction i generalizing h with
  | zero =>
    refine Flight.one start trivial rfl ?_
    simp only [system,storage,List.length_map,List.length_append,nat_len,dimension,
      List.length_replicate,List.length_nil] at start ⊢
    omega
  | succ i ih =>
    have next : storage (Stage.getH (c := c) dim ((putNat i++u).map Mark.bit) (true::h)) ≤ w := by
      simp only [storage,List.length_map,List.length_append,nat_len,List.length_cons] at start ⊢
      omega
    have m := tick start next rfl
    rw [show dimension (i+1)++h = dimension i++(true::h) by
      simp only [dimension,List.replicate_succ',List.append_assoc,List.singleton_append]]
    exact (m.trans (ih (true::h) next)).more (by omega)

end Weighted

end PolyspacePoset.Store.Physical.Builder
