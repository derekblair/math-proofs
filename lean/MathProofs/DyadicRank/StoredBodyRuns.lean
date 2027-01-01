import MathProofs.DyadicRank.StoredBodyCount

/-! Fold adjacent equal middle lists into a common product. A group
stores its endpoint expression, so no search through earlier groups
is needed. List equality includes the order of the middles. -/
namespace DyadicRank.StoredBody.Runs
open StoredWalk
variable {n : Nat}

structure Group (n : Nat) where
  mids : List (Fin n)
  coeff : Expr

def start (t : Pair n) : Group n := ⟨t.2.2,endpoints t⟩

def push (t : Pair n) : List (Group n) → List (Group n)
  | [] => [start t]
  | b :: bs =>
    if t.2.2 = b.mids then ⟨b.mids,.join false (endpoints t) b.coeff⟩ :: bs
    else start t :: b :: bs

def group : List (Pair n) → List (Group n)
  | [] => []
  | t :: ts => push t (group ts)

def block (p : Nat) (a : Fin n) (b : Group n) :=
  chain true (factor a b.mids) b.coeff (List.finRange p)

def assemble (p : Nat) (a : Fin n) (bs : List (Group n)) :=
  chain false (block p a) (.port (loc n 0 (n+a.val))) bs

def expr (p : Nat) (N : Graph n) (a : Fin n) := assemble p a (group (work N))

def emitBody (p : Nat) (N : Graph n) (a : Fin n) :=
  emit (first p n) (expr p N a) []

theorem group_fit (p : Nat) (ts : List (Pair n)) :
    ∀ b ∈ group ts, fits (first p n) b.coeff := by
  have h (t : Pair n) : fits (first p n) (endpoints t) :=
    ⟨loc_fit (by omega) (by omega),loc_fit (by omega) (by omega)⟩
  induction ts with
  | nil => simp [group]
  | cons t ts ih =>
    rw [group]
    generalize group ts = bs at ih ⊢
    cases bs with
    | nil => exact fun g hg => by obtain rfl := List.mem_singleton.mp hg; exact h t
    | cons b bs =>
      rw [push]
      split
      · exact List.forall_mem_cons.mpr ⟨⟨h t,ih _ List.mem_cons_self⟩,
          fun g hg => ih g (List.mem_cons_of_mem _ hg)⟩
      · exact List.forall_mem_cons.mpr ⟨h t,ih⟩

theorem expr_fits (p : Nat) (N : Graph n) (a : Fin n) :
    fits (first p n) (expr p N a) := by
  have aux (bs : List (Group n)) (h : ∀ b ∈ bs, fits (first p n) b.coeff) :
      fits (first p n) (assemble p a bs) := by
    induction bs with
    | nil => exact loc_fit (by omega) (by omega)
    | cons b bs ih =>
      refine ⟨chain_fits _ (h _ List.mem_cons_self) ?_,
        ih (fun g hg => h g (List.mem_cons_of_mem _ hg))⟩
      intro i
      unfold factor
      exact chain_fits _ (loc_fit (by omega) (by omega)) fun z => loc_fit (by omega) (by omega)
  exact aux _ (group_fit p _)

end DyadicRank.StoredBody.Runs
