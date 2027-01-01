import MathProofs.DyadicRank.StoredBodyStream

/-! Products are the only gates that fetch parent values a second
time during the return sweep. Count them in the installed records. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredWalk StoredBit
variable {n p : ℕ}

def multiplies : Expr → ℕ
  | .port _ => 0
  | .join c x y => multiplies x + multiplies y + (if c then 1 else 0)

theorem emit_products (q r : ℕ) (e : Expr) (t : Code) :
    products (Stream.records (lower q (emit r e t).1)) =
      products (Stream.records (lower q t)) + multiplies e := by
  induction e generalizing t with
  | port => rfl
  | join c x y hx hy =>
    have step (g : Gate) (s : Code) :
        products (Stream.records (lower q (g :: s))) =
          (if g.mul then 1 else 0) + products (Stream.records (lower q s)) := by
      cases g with
      | mk m _ _ => cases m <;> rfl
    simp only [emit,step,hy,hx,multiplies]
    omega

theorem factor_products (a : Fin n) (zs : List (Fin n)) (i : Fin p) :
    multiplies (factor a zs i) = 0 := by
  unfold factor
  induction zs with
  | nil => rfl
  | cons z zs ih => simp only [chain,multiplies,ih,Bool.false_eq_true,ite_false,Nat.add_zero]

theorem piece_products (p : ℕ) (a : Fin n) (t : Pair n) :
    multiplies (piece p a t) = p+1 := by
  have aux (is : List (Fin p)) :
      multiplies (chain true (factor a t.2.2) (endpoints t) is) = is.length+1 := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [chain,multiplies,ih,factor_products]
  simpa only [piece,List.length_finRange] using aux (List.finRange p)

theorem formula_products (p : ℕ) (N : Graph n) (a : Fin n) :
    multiplies (formula p N a) = (p+1)*active N := by
  have aux (ts : List (Pair n)) :
      multiplies (chain false (piece p a) (.port (loc n 0 (n+a.val))) ts) =
        (p+1)*ts.length := by
    induction ts with
    | nil => simp [chain,multiplies]
    | cons t ts ih =>
      simp only [chain,multiplies,piece_products,ih,List.length_cons,Nat.mul_succ,
        Bool.false_eq_true,ite_false,Nat.add_zero]
      omega
  rw [formula,aux]
  simp [work,List.length_flatMap,jobs,active,totalOn]

theorem program_counts (q p : ℕ) (N : Graph n) (a : Fin n) :
    let t := (program q p N a).body
    t.length = size p N ∧ (Stream.records t).length = size p N ∧
      products (Stream.records t) = (p+1)*active N := by
  have hl (t : Code) : (Stream.records (lower q t)).length = t.length := by
    induction t with
    | nil => rfl
    | cons g t ih => exact congrArg Nat.succ ih
  change (lower q (generate p N a).1).length = _ ∧ (Stream.records (lower q
    (generate p N a).1)).length = _ ∧ _
  refine ⟨by rw [lower,List.length_map,generate_count],(hl _).trans (generate_count ..),?_⟩
  change products (Stream.records (lower q (emit (first p n) (formula p N a) []).1)) = _
  rw [emit_products,formula_products]
  exact Nat.zero_add _

end DyadicRank.StoredBody
