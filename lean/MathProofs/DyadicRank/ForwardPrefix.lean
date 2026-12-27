import MathProofs.DyadicRank.ForwardCounts

/-! During a forward row the mark array stays fixed in size and
the data array grows monotonically, even for long runs of duplicates. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Neighbor (Buffer Writer Pending)
variable {n : ℕ} {N : Input n} {x : Fin n} {xs : List (Fin n)} {w : Writer n}

theorem pending_next (h : Pending (mirror N) (x::xs) w) (hx : x ∉ xs) :
    Pending (mirror N) xs (place N w x) := by
  have hr := Neighbor.fits_total (mirror N)
  rw [place_eq N hr]
  exact h.next hx hr

theorem pending_rows (N : Input n) (ys zs : List (Fin n))
    (he : List.finRange n = ys ++ zs) :
    Pending (mirror N) zs (ys.foldl (place N) (Neighbor.initial n)) := by
  have h := Neighbor.initial_pending (mirror N)
  have hd := List.nodup_finRange n
  rw [he] at h hd
  suffices ∀ v : Writer n, Pending (mirror N) (ys ++ zs) v →
      Pending (mirror N) zs (ys.foldl (place N) v) from this _ h
  clear he h
  induction ys with
  | nil => exact fun _ hv => hv
  | cons y ys ih =>
    rw [List.cons_append,List.nodup_cons] at hd
    intro v hv
    rw [List.foldl_cons]
    exact ih hd.2 _ (pending_next hv hd.1)

theorem growth (x : Fin n) (ys : List (Fin n)) (a : Buffer n × ℕ) :
    let b := ys.foldl (accept x) a
    b.1.marks.size = a.1.marks.size ∧ a.1.data.size ≤ b.1.data.size := by
  induction ys generalizing a with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons y ys ih =>
    have he : (accept x a y).1.marks.size = a.1.marks.size ∧
        a.1.data.size ≤ (accept x a y).1.data.size := by
      unfold accept Neighbor.takeKey
      split <;> simp
    rw [List.foldl_cons]
    obtain ⟨hm,hd⟩ := ih (accept x a y)
    exact ⟨hm.trans he.1,he.2.trans hd⟩

theorem prefix_sizes (h : Pending (mirror N) (x::xs) w) (hx : x ∉ xs)
    (ys zs : List (Fin n)) (he : N x = ys ++ zs) :
    let b := ys.foldl (accept x) (w.buf,w.raw)
    b.1.marks.size = n ∧ b.1.data.size ≤ Linked.arcs N := by
  let b := ys.foldl (accept x) (w.buf,w.raw)
  have ht := pending_next h hx
  have hd : (place N w x).buf.data.size ≤ Linked.arcs N := by
    rw [← ht.cursor,← arcs_eq N]
    exact (Nat.le_add_right _ _).trans_eq ht.room
  rw [place,he,List.foldl_append] at hd
  exact ⟨(growth x ys (w.buf,w.raw)).1.trans h.marks,(growth x zs b).2.trans hd⟩

end DyadicRank.Sieve.Pinned.Discovery.Forward
