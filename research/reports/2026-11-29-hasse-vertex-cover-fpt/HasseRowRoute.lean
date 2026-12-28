import HasseCopyRoute

/-! Splitting a rank by the row length gives the outer loop test
or the position in its body. Exactly one more test exits the loop.
The body can itself contain loops. -/
namespace HasseCounting.Stack.Packed
variable {K : Type} [DecidableEq K] {p : Flow K} {c : Code K Bool}
set_option maxHeartbeats 1500000

def rowRoute (c : Code K Bool) (n w : ℕ) (head : ℕ → Memory K)
    (body : ℕ → Route p) : Route (.loop c p) where
  ticks := n*(w+1)+1
  finish := head n
  point j :=
    let i := j / (w+1)
    let k := j % (w+1)
    if k = 0 then (Sum.inl (), head i)
    else
      let v := (body i).point (k-1)
      (Sum.inr v.1, v.2)

theorem row_valid {n w : ℕ} {head enter : ℕ → Memory K} {body : ℕ → Route p} {s : Memory K}
    (zero : unpack (head 0) = unpack s)
    (go : ∀ i < n, execute c (unpack (head i)) = (some true, unpack (enter i)))
    (each : ∀ i < n, (body i).Valid (enter i) ∧ (body i).ticks = w ∧
      unpack (body i).finish = unpack (head (i+1)))
    (stop : execute c (unpack (head n)) = (some false, unpack (head n))) :
    (rowRoute c n w head body).Valid s := by
  intro L P site
  have reach (i : ℕ) (le : i ≤ n) : Trace P (some site.beginAt) (unpack s)
      (some site.beginAt) (unpack (head i)) (i*(w+1)) := by
    induction i with
    | zero => rw [Nat.zero_mul, zero]; exact .refl
    | succ i ih =>
      obtain ⟨valid, ticks, done⟩ := each i le
      have tr := (valid site.loopBody).1
      rw [ticks, done] at tr
      rw [Nat.succ_mul, Nat.add_comm (i * _)]
      exact (ih (by omega)).append ((site.repeatStep (go i le)).append tr)
  constructor
  · have tr := (reach n le_rfl).append ((Runs.exit (p := p) stop).trace site.placed)
    rw [Nat.add_comm 1] at tr
    exact tr
  · intro j lt
    change j < n*(w+1)+1 at lt
    let i := j / (w+1)
    let k := j % (w+1)
    have div : k + i*(w+1) = j := by
      rw [Nat.mul_comm i]
      exact Nat.mod_add_div j (w+1)
    have rem : k < w+1 := Nat.mod_lt _ (Nat.succ_pos _)
    have le : i ≤ n := by
      by_contra! bad
      have big := Nat.mul_le_mul_right (w+1) (show n+1 ≤ i from bad)
      rw [Nat.succ_mul] at big
      omega
    have front := reach i le
    dsimp only [rowRoute]
    by_cases test : k = 0
    · rw [ite_eq_left test]
      rw [test, Nat.zero_add] at div
      rw [div] at front
      exact front
    · rw [ite_eq_right test]
      have more : i < n := by
        by_contra! bad
        have big := Nat.mul_le_mul_right (w+1) bad
        omega
      obtain ⟨valid, ticks, _⟩ := each i more
      have sub := (valid site.loopBody).2 (k-1) (by omega)
      have tr := front.append ((site.repeatStep (go i more)).append sub)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k), div] at tr
      exact tr

end HasseCounting.Stack.Packed
