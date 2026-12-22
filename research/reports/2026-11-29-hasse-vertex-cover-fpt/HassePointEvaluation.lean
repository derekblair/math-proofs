import HassePointReader

/-! The last active coordinate. With no inactive coordinates the CE equations
already give the new array. Use one denominator for the whole level. -/
namespace HasseCounting.Stack.PointEval

open CoMoMActualStep CoMoMActualLoop CoMoMSquareSystem CoMoMIndexAdapter
open CoMoMRecursiveEvaluator VertexCoverMoments Arith Routines

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The numerator before division by the level number. -/
def dot (m : K → ℕ) (z x : K → ℤ) : ℤ := ∑ k, (m k : ℤ) * z k * x k

def nextNum (m : K → ℕ) (z x : K → ℤ) (s : ℕ) (k : K) : ℤ :=
  dot m z x + x k * z k * (s + 1 : ℤ)

abbrev J := Alphabet 0

def origin : OffsetLE J (Fintype.card K) := ⟨0, by simp [CoMoMContraction.deg]⟩

variable (D : K → Alphabet 1 → ℚ) (m : K → ℕ) (N : J → ℤ)
  (z x : K → ℤ) (d : ℤ) (s : ℕ) (old : Exec.Table (Unknown J K))

theorem base_eq (hz : ∀ k, D k (active J) = z k)
    (hx : ∀ k, Exec.read old (k, origin) = (x k : ℚ) / d) :
    Exec.base (J := J) D m s (Exec.read old) origin =
      (dot m z x : ℚ) / ((d : ℚ) * (s + 1)) := by
  simp only [Exec.base, dot, hz, hx, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
    ← mul_div_assoc, ← Finset.sum_div, div_div]

theorem advance_eq (hm : ∀ k, m k ≠ 0) (k : K) :
    Exec.read (Exec.advance (J := J) D m N s old) (k, origin) =
      Exec.base (J := J) D m s (Exec.read old) origin +
        D k (active J) * Exec.read old (k, origin) := by
  letI : Nonempty K := ⟨k⟩
  letI : IsEmpty J := inferInstanceAs (IsEmpty Empty)
  let a : OffsetBelow J (Fintype.card K) := ⟨0, by
    simpa [CoMoMContraction.deg] using Fintype.card_pos (α := K)⟩
  have hp : ∀ i, (m i : ℚ) ≠ 0 := fun i => by exact_mod_cast hm i
  have hmin : ∀ T : Finset J, T.Nonempty → T.card ≤ Fintype.card K →
      LocalMinors (inactiveD (I := J) D) T := by
    rintro T ⟨i, _⟩
    exact isEmptyElim i
  simp only [Exec.advance, Exec.read_freeze, Exec.stepSolve_eq _ _ _ hp hmin]
  have e := congrFun (exactArraySolve_correct _ _ hp hmin
    (Exec.rhs (J := J) D m N s (Exec.read old))) (Sum.inl (k,a))
  rw [systemOp_ce, Fintype.sum_empty, sub_zero] at e
  exact e



/-- The array at level s has the common denominator s factorial. -/
def nums (m : K → ℕ) (z : K → ℤ) : ℕ → K → ℤ
  | 0 => fun _ => 1
  | s+1 => nextNum m z (nums m z s) s

theorem advance_pair (hm : ∀ k, m k ≠ 0) (hz : ∀ k, D k (active J) = z k)
    (hx : ∀ k, Exec.read old (k, origin) = (x k : ℚ) / d) (k : K) :
    Exec.read (Exec.advance (J := J) D m N s old) (k, origin) =
      (nextNum m z x s k : ℚ) / ((d : ℚ) * (s + 1)) := by
  rw [advance_eq D m N s old hm, base_eq D m z x d s old hz hx, hz, hx]
  unfold nextNum
  push_cast
  have hl : (s : ℚ) + 1 ≠ 0 := by positivity
  rw [add_div]
  congr 1
  rw [mul_comm (d : ℚ), ← div_div, mul_div_cancel_right₀ _ hl]
  ring

theorem run_pair (hm : ∀ k, m k ≠ 0) (hz : ∀ k, D k (active J) = z k) (k : K) :
    Exec.read (Exec.run (J := J) D m N (Exec.point 0 (inactiveD (I := J) D)) s)
      (k, origin) = (nums m z s k : ℚ) / s.factorial := by
  induction s generalizing k with
  | zero => simp [Exec.run, Exec.initial, Exec.point, nums]
  | succ s ih =>
    rw [Exec.run, nums, Nat.factorial_succ, mul_comm]
    push_cast
    simpa only [Int.cast_natCast] using advance_pair D m N z (nums m z s)
      (s.factorial : ℤ) s (Exec.run (J := J) D m N (Exec.point 0 (inactiveD (I := J) D)) s)
      hm hz (fun i => by simpa only [Int.cast_natCast] using ih i) k

/-- A point at a positive target uses the last dot product, with no final solve. -/
theorem point_pair (hm : ∀ k, m k ≠ 0) (hz : ∀ k, D k (active J) = z k)
    (p : Alphabet 1 → ℤ) (hp : p (active J) = (s : ℤ) + 1) :
    Exec.point 1 D m p = (dot m z (nums m z s) : ℚ) / (s+1).factorial := by
  let n : J → ℤ := fun i => p (Sum.inl i)
  have ht : (p (active J)).toNat = s+1 := by omega
  have hn : 0 ≤ p (active J) := by omega
  rw [Exec.point]
  simp only [J] at hn ht
  simp only [if_pos hn, ht]
  have e := base_eq D m z (nums m z s) (s.factorial : ℤ) s
    (Exec.run (J := J) D m n (Exec.point 0 (inactiveD (I := J) D)) s)
    hz (fun i => by simpa only [Int.cast_natCast] using run_pair D m n z s hm hz i)
  rw [Nat.factorial_succ, mul_comm]
  push_cast
  simpa only [Int.cast_natCast] using e
section Cell

variable {R : Type} [DecidableEq R]
local notation:max a "[" k " ↦ " v "]" => Function.update a k v

/-- X and B hold the old numerator and dot product, Z the active entry,
L the successor level. Scale the shared denominator C on the same pass.
The output numerator is pushed onto O, which may already hold records. -/
def cell (u : Wiring R) (X B Z L C O T U : R) : Flow R :=
  .seq (mulByFlow u Z X T U) <| .seq (mulByFlow u L X T U) <|
    .seq (mulByFlow u L C T U) (addInto u B X O T)

def cellCost (w : ℕ) := 3 * (7*w+7+mulCost w) + (8*w+8)

theorem cell_runs (u : Wiring R) (X B Z L C O T U : R)
    (h : (X :: B :: Z :: L :: C :: O :: T :: U :: u.list).Nodup)
    (w : ℕ) (a b z l c : ℤ) {v : Store R}
    (hx : v X = enc w a) (hb : v B = enc w b) (hz : v Z = enc w z)
    (hl : v L = enc w l) (hc : v C = enc w c)
    (hu : u.Clear v) (ht : v T = []) (ht' : v U = []) :
    Runs (cell u X B Z L C O T U) v
      (v[C ↦ enc w (c*l)][B ↦ []][X ↦ []][O ↦ enc w (b+a*z*l) ++ v O])
      (cellCost w) := by
  have nx := nodup_head h
  have nx' : X ∉ u.list := by simp only [List.mem_cons, not_or] at nx; tauto
  have nc : C ∉ u.list := by
    have e := nodup_head (nodup_tail (nodup_tail (nodup_tail (nodup_tail h))))
    simp only [List.mem_cons, not_or] at e
    tauto
  simp only [Wiring.list] at h
  nodup_ne h
  have r1 := mulByFlow_runs u (X := Z) (Acc := X) (T := T) (T' := U)
    (by simp only [Wiring.list]; nodup_intro) w a z hz hx hu ht ht'
  have r2 := mulByFlow_runs u (X := L) (Acc := X) (T := T) (T' := U)
    (by simp only [Wiring.list]; nodup_intro) w (a*z) l (s := v[X ↦ enc w (a*z)])
    (by simp [*]) (by simp) (hu.upd nx') (by simp [*]) (by simp [*])
  have r3 := mulByFlow_runs u (X := L) (Acc := C) (T := T) (T' := U)
    (by simp only [Wiring.list]; nodup_intro) w c l (s := v[X ↦ enc w (a*z*l)])
    (by simp [*]) (by simp [*]) (hu.upd nx') (by simp [*]) (by simp [*])
  have r4 := addInto_runs u (A := B) (B := X) (C := O) (T := T)
    (by simp only [Wiring.list]; nodup_intro) w b (a*z*l)
    (s := v[X ↦ enc w (a*z*l)][C ↦ enc w (c*l)])
    (by simp [*]) (by simp [*]) ((hu.upd nx').upd nc) (by simp [*])
  rw [Function.update_idem] at r2
  exact (r1.seq (r2.seq (r3.seq r4))).congr
    (by funext i; chain_at i [X,B,C,O]) (by unfold cellCost; ring)

end Cell
end HasseCounting.Stack.PointEval

namespace HasseCounting.Stack.Reader
open HasseVertexCoverFPT

theorem kept_of_bits {f g : ℕ → Bool} {G : ℕ} (h : bits f G = bits g G) :
    kept f G = kept g G := by
  induction G with
  | zero => rfl
  | succ G ih =>
    rw [bits_succ, bits_succ, List.cons.injEq] at h
    rw [kept_succ, kept_succ, h.1, ih h.2]

/-- Even the order of the retained points depends only on the two lengths. -/
theorem kept_length_eq {V : Type} [Fintype V] [DecidableEq V] (c e : List V)
    (h : c.length = e.length) :
    kept (gridBit c (Fintype.card V)) (Layout.points c.length (Fintype.card V)) =
    kept (gridBit e (Fintype.card V)) (Layout.points e.length (Fintype.card V)) := by
  have mask (a : List V) :
      Grid.maskBits (Layout.width a.length (Fintype.card V)) (Grid.acceptZ a.length)
        Grid.powerZ (types a.length - 1) (2*a.length+2) (Layout.points a.length (Fintype.card V)) =
      bits (gridBit a (Fintype.card V)) (Layout.points a.length (Fintype.card V)) :=
    Grid.fixed_grid a (Layout.width_ok _ _)
  have hm := (mask c).symm
  rw [h, mask e] at hm
  rw [h]
  exact kept_of_bits hm

noncomputable def retained (I : Input) :=
  kept (gridBit (Exec.core I) (Fintype.card (Vertex I)))
    (Layout.points (Exec.core I).length (Fintype.card (Vertex I)))

theorem retained_round (I : Input) (j : ℕ) :
    kept (gridBit (Points.order I j) (Fintype.card (Vertex I)))
      (Layout.points (Points.order I j).length (Fintype.card (Vertex I))) = retained I :=
  kept_length_eq _ _ (Points.pick_length I j)

theorem retained_grid (I : Input) (j : ℕ) :
    Exec.grid (Points.roundD I j) (Points.roundB I j) (Fintype.card (Vertex I)) =
      (Finset.range (retained I).length).image (fun i => ((retained I).getD i 0 : ℚ)) := by
  rw [← retained_round I j]
  exact (kept_grid (Points.order I j) _).symm

end HasseCounting.Stack.Reader
