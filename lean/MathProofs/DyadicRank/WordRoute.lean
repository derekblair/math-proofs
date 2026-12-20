import MathProofs.DyadicRank.WordPlan
import MathProofs.DyadicRank.RouteBudget

/-! Feed the dictionaries built from the raw lists to the word-level
eliminations. Sum the arithmetic charges across both directions of every
cut. Dictionary access and allocation are counted separately. -/
noncomputable section
namespace DyadicRank.Route
open Bits Finset Sparse
variable {n : ℕ}

theorem rate_le (a b W : ℕ) (h : a ≤ b) : gramRate a W ≤ gramRate b W := by
  have hl : logs a W ≤ logs b W :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.clog_mono_right _ h) _) _
  have hw : wordWidth a W ≤ wordWidth b W := by
    have ht := Nat.succ_le_succ (Nat.mul_le_mul (Nat.succ_le_succ h) hl)
    exact Nat.clog_mono_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 8 ht)
      (Nat.succ_le_succ (Nat.clog_mono_right _ ht)))
  unfold gramRate perCube cellCost productCost
  gcongr

def selectPanel (xs : List (Fin n)) (b : Panel n) :=
  let o := listing xs.toFinset
  wordTree (limit (Fin n)) (fun i j : xs.toFinset => (dot b i.val j.val).1)
    (depth o) o.vertices

theorem selectPanel_spec (N : Input n) (xs ys : List (Fin n)) :
    let a := selectPanel xs (panel N xs ys).1
    let R := support N xs.toFinset ys.toFinset
    a.1 = (plan R (listing xs.toFinset)).ids ∧
      (a.2 : ℝ) ≤ cutPrice N 3 xs.toFinset ys.toFinset * gramRate n (limit (Fin n)) := by
  let R := support N xs.toFinset ys.toFinset
  let o := listing xs.toFinset
  have he : (fun i j : xs.toFinset => (dot (panel N xs ys).1 i.val j.val).1) =
      overlap R := funext fun i => funext fun j => (dot_spec N xs ys i j).1
  dsimp only [selectPanel]
  rw [he]
  obtain ⟨hi,hc⟩ := tree_price R (depth o) o.vertices
  refine ⟨hi, hc.trans ?_⟩
  have ha : Fintype.card xs.toFinset ≤ n := by
    rw [Fintype.card_coe]
    simpa using card_le_univ xs.toFinset
  have hb : bill R 3 (plan R o) ≤ cutPrice N 3 xs.toFinset ys.toFinset := by
    unfold cutPrice factorPrice
    dsimp only
    refine (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right ?_).trans ((le_add_of_nonneg_right (adjugatePrice_nonneg _ _)).trans
        (le_add_of_nonneg_right (crtPrice_nonneg _ _ _))))
    unfold projectionPrice tiled
    split <;> positivity
  have hh : 0 ≤ cutPrice N 3 xs.toFinset ys.toFinset := by
    apply le_trans _ hb
    unfold bill Sparse.charge
    apply List.sum_nonneg
    intro a h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
    positivity
  exact mul_le_mul hb (Nat.cast_le.mpr (rate_le _ _ _ ha)) (by positivity) hh

def selection : (d : ℕ) → List (Fin n) → Tables n d → ℕ
  | 0, _, _ => 0
  | d+1, vs, t =>
    let l := left vs
    let r := right vs
    selection d l t.ll + selection d r t.rr +
      (selectPanel l t.lr).2 + (selectPanel r t.rl).2

theorem selection_le (N : Input n) (d : ℕ) (vs : List (Fin n)) :
    (selection d vs (route N d vs).1 : ℝ) ≤ prices N 3 d vs * gramRate n (limit (Fin n)) := by
  induction d generalizing vs with
  | zero => simp [selection, prices]
  | succ d ih =>
    simp only [selection, route, prices, Nat.cast_add, add_mul]
    exact add_le_add (add_le_add (add_le_add (ih _) (ih _))
      (selectPanel_spec N _ _).2) (selectPanel_spec N _ _).2

theorem order_selection (N : Input n) (o : Order (Fin n)) (r : ℕ)
    (hr : 1 ≤ r) (h : bounded (host N) r (depth o) o.vertices) :
    (selection (depth o) o.vertices (route N (depth o) o.vertices).1 : ℝ) ≤
      (probeRate n r * ((∑ i, (N i).length : ℕ) : ℝ) +
        rowRate (Fin n) n r 3 * n * depth o) * gramRate n (limit (Fin n)) := by
  have he := totalPrice N o r 3 (by norm_num) hr h
  rw [Fintype.card_fin] at he
  exact (selection_le _ _ _).trans (mul_le_mul_of_nonneg_right he (by positivity))

end DyadicRank.Route
