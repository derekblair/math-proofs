import HassePackedStep
import HasseFlowHistory

/-! An index for every instruction of a placed flow. A route gives
packed states and local source labels, not just the final store.
Composition relocates both branches using the compiler's own sums. -/
namespace HasseCounting.Stack.Packed

structure Route {K : Type} (p : Flow K) where
  ticks : ℕ
  finish : Memory K
  point : ℕ → p.Lbl × Memory K

variable {K : Type} [DecidableEq K] {p q : Flow K}

def Route.Valid (r : Route p) (s : Memory K) : Prop :=
  ∀ {L : Type} {P : Program K L} (site : Site P p),
    Trace P (some site.beginAt) (unpack s) (some site.next) (unpack r.finish) r.ticks ∧
    ∀ j < r.ticks, Trace P (some site.beginAt) (unpack s)
      (some (site.addr (r.point j).1)) (unpack (r.point j).2) j

def Route.join (u : Route p) (v : Route q) : Route (.seq p q) where
  ticks := u.ticks + v.ticks
  finish := v.finish
  point j :=
    if j < u.ticks then
      let x := u.point j
      (Sum.inl x.1, x.2)
    else
      let x := v.point (j-u.ticks)
      (Sum.inr x.1, x.2)

theorem Route.Valid.join {u : Route p} {v : Route q} {s : Memory K}
    (left : u.Valid s) (right : v.Valid u.finish) : (u.join v).Valid s := by
  intro L P site
  obtain ⟨front, first⟩ := left site.left
  obtain ⟨back, last⟩ := right site.right
  constructor
  · have both := front.append back
    rw [Nat.add_comm] at both
    exact both
  · intro j lt
    change j < u.ticks + v.ticks at lt
    dsimp only [Route.join]
    split
    · exact first j (by assumption)
    · have tr := front.append (last (j-u.ticks) (by omega))
      rw [Nat.sub_add_cancel (by omega : u.ticks ≤ j)] at tr
      exact tr

/-- The last source is the failed test. The jump to the next flow
is counted once even when the initial stack was empty. -/
def flat (c : Code K Bool) (n : ℕ) (state : ℕ → Memory K) : Route (.loop c .nop) where
  ticks := n+1
  finish := state n
  point j := (Sum.inl (), state j)

theorem flat_valid {c : Code K Bool} {n : ℕ} {state : ℕ → Memory K} {s : Memory K}
    (start : unpack (state 0) = unpack s)
    (go : ∀ j < n, execute c (unpack (state j)) = (some true, unpack (state (j+1))))
    (stop : execute c (unpack (state n)) = (some false, unpack (state n))) :
    (flat c n state).Valid s := by
  intro L P site
  have reach (i : ℕ) (le : i ≤ n) : Trace P (some site.beginAt) (unpack s)
      (some site.beginAt) (unpack (state i)) i := by
    induction i with
    | zero => rw [start]; exact .refl
    | succ i ih =>
      have tr := (ih (by omega)).append (site.repeatStep (go i le))
      rw [Nat.add_comm 1 i] at tr
      exact tr
  constructor
  · have tr := (reach n le_rfl).append ((Runs.exit (p := .nop) stop).trace site.placed)
    rw [Nat.add_comm] at tr
    exact tr
  · exact fun j lt => reach j (Nat.le_of_lt_succ lt)

def marks (s : Memory K) (k : K) (n : ℕ) : Memory K :=
  Function.update s k (block true n)

theorem unpack_marks (s : Memory K) (k : K) (n : ℕ) :
    unpack (marks s k n) = Function.update (unpack s) k (unary n) := by
  rw [marks, unpack_write, expand_block] <;> rfl

end HasseCounting.Stack.Packed
