import HasseIndexedSolver
import HasseSparseEntry

/-! The tag is the only branch input. A convolution branch receives a
slot, a population branch receives the coordinate with the bias removed.
Both see the original slot count, even when the coordinate exceeds it. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s u : Store Reg} {M r w n : ℕ} {ce pc : Flow Reg}

theorem subtractU_exact {X Y T : Reg} (h : [X,Y,T].Nodup) {x y : ℕ}
    (hx : s X = unary x) (hy : s Y = unary y) (ht : s T = []) :
    Runs (times X T (drop Y)) s (s[Y ↦ unary (y-x)]) (x*(1+1)+x+2) := by
  have h' := h
  nodup_ne h'
  let S := fun i => s[Y ↦ unary (y-i)]
  have body (i : ℕ) (_ : i < x) : Runs (drop Y) (S i) (S (i+1)) 1 := by
    refine (drop_runs Y (S i)).congr ?_ rfl
    simp only [S,Function.update_self,Layout.tail_unary,Function.update_idem,Nat.sub_sub]
  have run := times_runs (I := X) (I' := T) (p := drop Y) (by assumption)
    (by simp [drop,Flow.Avoids,Code.avoids, *]) (by simp [drop,Flow.Avoids,Code.avoids, *])
    x S (fun _ => 1) body
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul,
    show x*(1+1)+1+(x+1) = x*(1+1)+x+2 by omega] at run
  refine Layout.changeEnds run ?_ ?_
  · funext i
    simp only [S,Nat.sub_zero]
    chain_at i [X,Y,T]
  · funext i
    simp only [S]
    chain_at i [X,Y,T]

theorem subtractU_runs {X Y T : Reg} (h : [X,Y,T].Nodup) {x y : ℕ}
    (hx : s X = unary x) (hy : s Y = unary y) (ht : s T = []) :
    RunsLE (times X T (drop Y)) s (s[Y ↦ unary (y-x)]) (x*(1+1)+x+2) :=
  (subtractU_exact h hx hy ht).le le_rfl

def rowCase (ce pc : Flow Reg) : Flow Reg :=
  .seq (cmpFlow (work 55) (work 10) (work 50) (work 51) (work 52) (· == .lt))
    (.test (popCode (work 52)) ce (.seq (times (work 10) (work 50) (drop (work 55))) pc))

def branchCost (M : ℕ) := 3*M+3 + (M*(1+1)+M+2) + 1

def branchTicks (M tag : ℕ) :=
  3*min tag M+3 + (if tag < M then 0 else M*(1+1)+M+2) + 1

theorem branchTicks_le (M tag : ℕ) : branchTicks M tag ≤ branchCost M := by
  unfold branchTicks branchCost
  split <;> omega

theorem rowCase_ce_exact (slots : s (work 10) = unary M) (t : s (work 50) = [])
    (v : s (work 51) = []) (k : Fin M) (tag : s (work 55) = unary k.val)
    (run : Runs ce s u n) : Runs (rowCase ce pc) s u (branchTicks M k.val + n) := by
  have cmp := cmpFlow_runs (X := work 55) (Y := work 10) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .lt) tag slots t v
  rw [Det.compare_lt,decide_eq_true k.isLt] at cmp
  have test : execute (popCode (work 52)) (s[work 52 ↦ true :: s (work 52)]) =
      (some true,s) := by simp [popCode,execute]
  unfold rowCase
  refine (cmp.seq (Runs.yes
    (q := .seq (times (work 10) (work 50) (drop (work 55))) pc) test run)).congr rfl ?_
  rw [branchTicks,ite_eq_left k.isLt]
  omega

theorem rowCase_pc_exact (slots : s (work 10) = unary M) (t : s (work 50) = [])
    (v : s (work 51) = []) (j : ℕ) (tag : s (work 55) = unary (M+j))
    (run : Runs pc (s[work 55 ↦ unary j]) u n) :
    Runs (rowCase ce pc) s u (branchTicks M (M+j) + n) := by
  have cmp := cmpFlow_runs (X := work 55) (Y := work 10) (X' := work 50)
    (Y' := work 51) (R := work 52) (by constructor <;> decide) (· == .lt) tag slots t v
  rw [Det.compare_lt,decide_eq_false (by omega : ¬ M+j < M)] at cmp
  have test : execute (popCode (work 52)) (s[work 52 ↦ false :: s (work 52)]) =
      (some false,s) := by simp [popCode,execute]
  have sub := subtractU_exact (X := work 10) (T := work 50) (Y := work 55)
    (by decide) slots tag t
  rw [Nat.add_sub_cancel_left] at sub
  unfold rowCase
  refine (cmp.seq (Runs.no (p := ce) test (sub.seq run))).congr rfl ?_
  rw [branchTicks,ite_eq_right (by omega : ¬ M+j < M)]
  omega

theorem rowCase_ce (slots : s (work 10) = unary M) (t : s (work 50) = [])
    (v : s (work 51) = []) (k : Fin M) (tag : s (work 55) = unary k.val)
    (run : RunsLE ce s u n) : RunsLE (rowCase ce pc) s u (branchCost M + n) := by
  obtain ⟨c,le,step⟩ := run
  exact (rowCase_ce_exact slots t v k tag step).le (Nat.add_le_add (branchTicks_le _ _) le)

theorem rowCase_pc (slots : s (work 10) = unary M) (t : s (work 50) = [])
    (v : s (work 51) = []) (j : ℕ) (tag : s (work 55) = unary (M+j))
    (run : RunsLE pc (s[work 55 ↦ unary j]) u n) :
    RunsLE (rowCase ce pc) s u (branchCost M + n) := by
  obtain ⟨c,le,step⟩ := run
  exact (rowCase_pc_exact slots t v j tag step).le (Nat.add_le_add (branchTicks_le _ _) le)

theorem decoded_ce (s : Store Reg) (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (k : Fin M) : decodedRow s (.inl (k,x)) = decoded s x.val k.val := rfl

theorem decoded_pc (s : Store Reg) (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (j : Alphabet r) :
    decodedRow s (.inr (j,x)) = decoded s x.val (M+(Exec.number r j).val) := rfl

theorem erase_exact {X : Reg} (empty : s X = []) (xs : List Bool) :
    Runs (dropAll X) (s[X ↦ xs]) s (xs.length+1) := by
  refine (dropAll_eq (A := X) xs (s := s[X ↦ xs]) (by simp)).congr ?_ rfl
  rw [Function.update_idem,← empty,Function.update_eq_self]

theorem erase_runs {X : Reg} (empty : s X = []) (xs : List Bool) :
    RunsLE (dropAll X) (s[X ↦ xs]) s (xs.length+1) :=
  (erase_exact empty xs).le le_rfl

theorem transfer_exact {X Y : Reg} (ne : [X,Y,tmp].Nodup)
    (hx : s X = []) (hy : s Y = []) (ht : s tmp = []) (W : ℕ) (z : ℤ) :
    Runs (moveWord X Y tmp) (s[X ↦ enc W z]) (s[Y ↦ enc W z]) (2*W+2) := by
  have h := ne
  nodup_ne h
  have tr := moveWord_runs ne (enc W z) (s := s[X ↦ enc W z]) (by simp) (by simp [*])
  rw [enc_length,Function.update_idem,Function.update_of_ne (show Y ≠ X by assumption),
    hy,List.append_nil,← hx,Function.update_eq_self] at tr
  exact tr

theorem transfer_runs {X Y : Reg} (ne : [X,Y,tmp].Nodup)
    (hx : s X = []) (hy : s Y = []) (ht : s tmp = []) (W : ℕ) (z : ℤ) :
    RunsLE (moveWord X Y tmp) (s[X ↦ enc W z]) (s[Y ↦ enc W z]) (2*W+2) :=
  (transfer_exact ne hx hy ht W z).le le_rfl

end HasseCounting.Stack.SampleSweep.SystemTables
