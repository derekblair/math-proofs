import MathProofs.HasseJump.AnnotationOperationBounds
import MathProofs.HasseJump.AnnotationProgram
import MathProofs.HasseJump.AnnotationSparseFork

/-! # At most six ledger operations per expression node

The largest temporary key is a pair of child rows and a pair of
panels. Bound each of the four domains before forming their product.
-/

namespace HasseJump.Clique.Verifier.Sparse.Circuit

def scale (k n : ℕ) := 4 + reportSize k * (n+1) + 2^(k*k)

def capacity (k n : ℕ) :=
  let z := scale k n
  z*z*(z*z)

variable {V K : Type} [DecidableEq K] [Fintype K] [DecidableEq V] [Fintype V]
  {ks : List K} {t : Term V K}

theorem row_bound (all : ∀ i, i ∈ ks) (valid : t.Valid) :
    (table ks t).layout.length ≤ scale (Fintype.card K) (Fintype.card V) := by
  rw [Ledger.layout_length]
  have rows := (keys_bound all valid []).trans (Nat.mul_le_mul_left _
    (Nat.succ_le_succ (Finset.card_le_univ t.verts)))
  exact rows.trans ((Nat.le_add_left _ 4).trans (Nat.le_add_right _ _))

theorem compile_limits (all : ∀ i, i ∈ ks) (valid : t.Valid) :
    Limits (table ks t) (compile ks t) (capacity (Fintype.card K) (Fintype.card V))
      (6*t.nodes) := by
  let k := Fintype.card K
  let z := scale k (Fintype.card V)
  let m := z*z*(z*z)
  have four : 4 ≤ z := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have pos : 1 ≤ z := (show 1 ≤ 4 by decide).trans four
  have sq : z ≤ z*z := Nat.le_mul_of_pos_right _ pos
  have big : z*z ≤ m := Nat.le_mul_of_pos_right _ (pos.trans sq)
  have large := sq.trans big
  have one := pos.trans large
  have rows (u : Term V K) (hu : u.Valid) : (table ks u).layout.length ≤ m :=
    (row_bound all hu).trans large
  induction t with
  | empty i =>
    have small : Fintype.card Unit ≤ m := by simpa using one
    exact (literal_limits (n := 0) one small (fun _ : Unit => [])
      (fun _ => ((blank K,0) : Row K)) (fun _ => rfl)).weaken (show 1 ≤ 6 by decide)
  | leaf v i =>
    have small : Fintype.card (Bool × Bool) ≤ m := by
      rw [Fintype.card_prod,Fintype.card_bool]
      exact four.trans large
    exact (literal_limits (n := 2) one small Counter.leafBits (leaf i)
      (fun _ => rfl)).weaken (show 1 ≤ 6 by decide)
  | paint i j t ih =>
    have h := (ih valid).transfer one (advance (Term.recode i j) (fun _ _ => false))
      (rows t valid) (rows (.paint i j t) valid)
    exact h.weaken (by rw [Term.nodes]; omega)
  | link i j t ih =>
    have h := (ih valid.1).transfer one (advance id (fun a b => decide (a = i ∧ b = j)))
      (rows t valid.1) (rows (.link i j t) valid)
    exact h.weaken (by rw [Term.nodes]; omega)
  | fork l r il ir =>
    have pc : Fintype.card (Panel K) ≤ z := by
      simp only [Panel,Fintype.card_fun,Fintype.card_bool,← pow_mul]
      exact Nat.le_add_left _ _
    have panelRows : (panel ks).layout.length ≤ z := by
      rw [Ledger.layout_length]
      exact (panel_bound ks []).trans (Nat.le_add_left _ _)
    have cellsOk : Limits (panel ks) (matrix ks) m 1 :=
      literal_limits (n := ks.length * ks.length) one (pc.trans large)
        (cells ks) id (fun _ => by simp [cells,List.length_product])
    have lr := pair_rows _ _ (row_bound all valid.1) (row_bound all valid.2.1)
    have pp := pair_rows _ _ panelRows panelRows
    have children := (il valid.1).cross (ir valid.2.1) one (lr.trans big)
    have panels := cellsOk.cross cellsOk one (pp.trans big)
    have pairs := pair_rows _ _ lr pp
    letI : DecidableEq (Row K × Row K) := inferInstance
    letI : DecidableEq (Panel K × Panel K) := inferInstance
    have h := (children.cross panels one pairs).transfer one joinRows pairs (rows (.fork l r) valid)
    exact h.weaken (by rw [Term.nodes]; omega)

end HasseJump.Clique.Verifier.Sparse.Circuit
