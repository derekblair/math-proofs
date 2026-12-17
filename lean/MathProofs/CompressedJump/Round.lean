import MathProofs.CompressedJump.Power

/-! # Comparing rounds at a fixed level

Only the first symbol of a round can be blocked by the previous round.
For any three complete rounds on the same set the latter two agree.
This even works with an antisymmetric pair table that need not define
a total order outside the levels where it is used.
-/
namespace CompressedJump.Scheduler
variable {α : Type*}

def stop (ban : Bool) (w : List α) : Option α :=
  if ban then last none w else none

def Block (R : α → α → Prop) (p : Option α) : List α → Prop
  | [] => True
  | a :: w => p ≠ some a ∧ (∀ b ∈ w, p ≠ some b → R b a) ∧
      w.Pairwise (fun x y => R y x)

variable {R : α → α → Prop} {ban : Bool} {a b : α} {u v w : List α} {p : Option α}

theorem last_eq (x : α) (u : List α) (p : Option α) :
    last p (x :: u) = some ((x :: u).getLast (by simp)) := by
  induction u generalizing p x with
  | nil => rfl
  | cons y u ih => exact ih y (some x)


theorem ordered_unique (anti : ∀ a b, R a b → R b a → a = b) (e : u.Perm v)
    (x : u.Pairwise (fun a b => R b a)) (y : v.Pairwise (fun a b => R b a)) : u = v := by
  induction u generalizing v with
  | nil => exact e.symm.eq_nil.symm
  | cons a u ih =>
    cases v with
    | nil => simp at e
    | cons b v =>
      have eq : a = b := by
        by_contra ne
        have m := (List.mem_cons.mp (e.subset (List.mem_cons_self ..))).resolve_left ne
        have n := (List.mem_cons.mp (e.symm.subset (List.mem_cons_self ..))).resolve_left (Ne.symm ne)
        exact ne (anti a b ((List.pairwise_cons.mp y).1 _ m) ((List.pairwise_cons.mp x).1 _ n))
      subst b
      rw [ih e.cons_inv (List.pairwise_cons.mp x).2 (List.pairwise_cons.mp y).2]

/-- A noninitial letter dominates the last letter if distinct. -/
theorem beats_last (ord : u.Pairwise (fun x y => R y x))
    (m : a ∈ u) (e : last p u = some b) (ne : a ≠ b) : R b a := by
  induction u generalizing p with
  | nil => simp at m
  | cons x u ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp m with rfl | m
    · cases u with
      | nil => exact (ne (Option.some.inj e)).elim
      | cons y u =>
        change last (some a) (y :: u) = some b at e
        rw [last_eq] at e
        rw [← Option.some.inj e]
        exact head _ (List.getLast_mem _)
    · exact ih tail m e

/-- If the last letter beats everyone, at most two letters occurred. -/
theorem short_of_best_last (anti : ∀ a b, R a b → R b a → a = b)
    (e : stop ban u = some b) (bu : Block R p u) (nd : u.Nodup)
    (best : ∀ a ∈ u, a ≠ b → R a b) : u.length ≤ 2 := by
  cases ban with
  | false => contradiction
  | true =>
    cases u with
    | nil => simp
    | cons x u =>
      cases u with
      | nil => simp
      | cons y u =>
        cases u with
        | nil => simp
        | cons z u =>
          rw [Block] at bu
          change last (some y) (z :: u) = some b at e
          have mem : b ∈ z :: u := by
            rw [last_eq] at e
            rw [← Option.some.inj e]
            exact List.getLast_mem _
          have ne : y ≠ b := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1
            (h.symm ▸ mem)
          exact (ne (anti _ _ (best y (by simp) ne) ((List.pairwise_cons.mp bu.2.2).1 b mem))).elim

theorem stable (anti : ∀ a b, R a b → R b a → a = b)
    (nd : u.Nodup) (e : u.Perm v) (f : v.Perm w)
    (bu : Block R p u) (bv : Block R (stop ban u) v) (bw : Block R (stop ban v) w) :
    v = w := by
  cases v with
  | nil => exact f.symm.eq_nil.symm
  | cons x v =>
    cases w with
    | nil => simp at f
    | cons y w =>
      rw [Block] at bv bw
      have eq : x = y := by
        by_contra ne
        have my := (List.mem_cons.mp (f.symm.subset (List.mem_cons_self ..))).resolve_left (Ne.symm ne)
        have stopx : stop ban (x :: v) ≠ some x := by
          cases ban with
          | false => simp [stop]
          | true =>
            have nv := (List.nodup_cons.mp (e.nodup_iff.mp nd)).1
            cases v with
            | nil => simp at my
            | cons a v =>
              intro h
              change last (some x) (a :: v) = some x at h
              rw [last_eq] at h
              exact nv (Option.some.inj h ▸ List.getLast_mem _)
        have mx := (List.mem_cons.mp (f.subset (List.mem_cons_self ..))).resolve_left ne
        have blocked : stop ban u = some y := by
          by_contra no
          exact ne (anti _ _ (bw.2.1 x mx stopx) (bv.2.1 y my no))
        have best (a) (ma : a ∈ u) (ay : a ≠ y) : R a y := by
          by_cases lasta : stop ban (x :: v) = some a
          · cases ban with
            | false => contradiction
            | true => exact beats_last bv.2.2 my (p := some x) lasta ay.symm
          exact bw.2.1 a ((List.mem_cons.mp ((e.trans f).subset ma)).resolve_left ay) lasta
        have len := short_of_best_last anti blocked bu nd best
        rw [e.length_eq,List.length_cons] at len
        cases ban with
        | false => contradiction
        | true =>
          cases v with
          | nil => simp at my
          | cons z v =>
            have empty : v = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at len; omega)
            subst v
            simp at my
            subst z
            exact bw.1 rfl
      subst y
      rw [ordered_unique anti f.cons_inv bv.2.2 bw.2.2]

end CompressedJump.Scheduler
