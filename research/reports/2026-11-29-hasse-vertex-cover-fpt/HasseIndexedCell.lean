import HasseIndexTime
import HasseScalarSolver

/-! Park the cell while reading a row. Pass the two decoded indices to
the matrix routine, or a decoded row and its population sum to the
right-side routine. Restore the suspended tuple around each call. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w h t l c₁ c₂ : ℕ} {entry rhs : Flow Reg} {s : Store Reg}
  {D : Fin M → Alphabet (r+1) → ℚ} {m : Fin M → ℕ} {P : Alphabet (r+1) → ℤ}
  {d : Fin M → Alphabet r → ℤ} {zeta : Fin M → ℤ}

def withIndices (read body : Flow Reg) : Flow Reg :=
  .seq park (.seq read (.seq body recallTuple))

def suspendTicks (M r j : ℕ) :=
  let xs := tuple M r j
  2*(xs.sum+r)+2 + 2*seekTicks xs r

theorem suspendTicks_le (M r j : ℕ) : suspendTicks M r j ≤ suspendCost M r := by
  have length := sum_tuple_le M r j
  have restore : seekTicks (tuple M r j) r ≤ r*(2*(r*M)+4)+r+2 := by
    refine (seekTicks_le (tuple M r j) r).trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left r ?_) r) 2)
    omega
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right length r)) 2)
    (Nat.mul_le_mul_left 2 restore)

theorem withIndices_exact (h : SweepReady M r (s[work 3 ↦ []]))
    (j : ℕ) (top : s (work 3) = ulist (tuple M r j)) (W : ℕ) (x : ℤ)
    {read body : Flow Reg} {u : Store Reg}
    (load : Runs read (parked (s[work 3 ↦ []]) (tuple M r j)) u c₁)
    (run : Runs body u ((parked (s[work 3 ↦ []]) (tuple M r j))[a ↦ enc W x]) c₂) :
    Runs (withIndices read body) s (s[a ↦ enc W x]) (suspendTicks M r j + c₁ + c₂) := by
  let v := s[work 3 ↦ []]
  let xs := tuple M r j
  let z := v[a ↦ enc W x]
  have len : xs.length = r := length_unrank _ _ _
  have first : visiting v xs = s := by
    unfold v xs
    rw [visiting,Function.update_idem,← top,Function.update_eq_self]
  have ready : SweepReady M r z := by
    refine ⟨rfl,h.bound,h.count,?_⟩
    intro i lo hi
    exact h.scratch i lo hi
  have before : parked z xs = (parked v xs)[a ↦ enc W x] := by
    funext q
    by_cases hq : q = a
    · subst q; rfl
    by_cases ht : q = work 19
    · subst q; rfl
    simp [z,parked,Function.update_apply,hq,ht]
  have after : visiting z xs = (visiting v xs)[a ↦ enc W x] := by
    funext q
    by_cases hq : q = a
    · subst q; rfl
    simp [z,visiting,Function.update_apply,hq]
  have recall := recall_exact ready xs len
  rw [before,after,first] at recall
  have save := park_runs h xs
  rw [first,len] at save
  refine (save.seq (load.seq (run.seq recall))).congr rfl ?_
  simp only [suspendTicks,xs]
  omega

theorem withIndices_runs (h : SweepReady M r (s[work 3 ↦ []]))
    (j : ℕ) (top : s (work 3) = ulist (tuple M r j)) (W : ℕ) (x : ℤ)
    {read body : Flow Reg} {u : Store Reg} {cost : ℕ}
    (load : RunsLE read (parked (s[work 3 ↦ []]) (tuple M r j)) u c₁)
    (run : RunsLE body u ((parked (s[work 3 ↦ []]) (tuple M r j))[a ↦ enc W x]) c₂)
    (le : suspendCost M r + c₁ + c₂ ≤ cost) :
    scalar (withIndices read body) cost W s x := by
  obtain ⟨b,bound,readTrace⟩ := load
  obtain ⟨c,duration,bodyTrace⟩ := run
  exact (withIndices_exact h j top W x readTrace bodyTrace).le
    ((Nat.add_le_add (Nat.add_le_add (suspendTicks_le M r j) bound) duration).trans le)

def IndexedAtCell (entry rhs : Flow Reg) (c₁ c₂ w l : ℕ) (D : Fin M → Alphabet (r+1) → ℚ)
    (m : Fin M → ℕ) (P : Alphabet (r+1) → ℤ) (s : Store Reg)
    (d : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ) : Prop :=
  let N := subTarget P
  let F := levelCell D m N
  let v := scalarStore s m D P w
  ∀ i left, i+left+1 = l → ∀ j < (M+1)^r, deg (roundOffset M r j) ≤ M → ∀ k : Fin M,
    let x := fun q : Unknown (Alphabet r) (Fin M) => F i q.2.val q.1
    let cell := visitCell (atLevel v (w+1) F i left) (w+1) (F (i+1)) j k
    ∀ p q : Fin (order M r), ∀ c e xs ys : List Bool,
      let col := (columnIndex M r).symm p
      let row := (rowIndex M r ((Nat.zero_le k.val).trans_lt k.isLt)).symm q
      let u := liftBelow (splitRow M r row).1
      let z := place cell p q c e xs ys
      let base := parked (z[work 3 ↦ []]) (tuple M r j)
      RunsLE entry (decodedRow (savedColumn base col) row)
        (base[a ↦ enc (w+1) (FrameSolve.entry d m col row)]) c₁ ∧
      RunsLE rhs ((decodedRow base row)[a ↦ enc (w+1) (FrameSolve.dot m zeta x u)])
        (base[a ↦ enc (w+1) (FrameSolve.scaled m zeta N i x row)]) c₂

theorem IndexedAtCell.scalars (steps : IndexedAtCell entry rhs c₁ c₂ w l D m P s d zeta)
    (frame : BankFrame w m P s) (data : SampleData h t w D s) (hi : High s 40)
    (free : s (work 31) = []) (hm : M ≤ 2*h+2) (hr : r ≤ types (2*h))
    (hs : (List.ofFn m).sum ≤ Dot.sizeCap h)
    (hz : ∀ k, D k (active (Alphabet r)) = zeta k) :
    ScalarsAtCell (withIndices readBoth entry) (withIndices readRight rhs)
      (indexFactor h + c₁) (indexFactor h + Dot.rowFactor h*(w+2)^2 + c₂) w l D m P s d zeta := by
  unfold ScalarsAtCell
  dsimp only
  intro i left hit j hj ok k p q c e xs ys
  let F := levelCell D m (subTarget P)
  let x := fun b : Unknown (Alphabet r) (Fin M) => F i b.2.val b.1
  let cell := visitCell (atLevel (scalarStore s m D P w) (w+1) F i left) (w+1) (F (i+1)) j k
  let z := place cell p q c e xs ys
  let v := parked (z[work 3 ↦ []]) (tuple M r j)
  have pos : 0 < M := (Nat.zero_le k.val).trans_lt k.isLt
  let col := (columnIndex M r).symm p
  let row := (rowIndex M r pos).symm q
  let y := splitRow M r row
  let u := liftBelow y.1
  let sum := FrameSolve.dot m zeta x u
  have scratch := visit_scratch D frame hi F i left j k
  have sweep := visit_ready (frame.afterScalar D).sweep (w+1) F i left j k
  have ready : SweepReady M r (z[work 3 ↦ []]) := by
    refine ⟨rfl,sweep.bound,sweep.count,?_⟩
    intro b lo up
    have cases' : b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact sweep.scratch _ lo up
  have dec : DecodeReady M r v := by
    refine ⟨⟨ready.empty,ready.bound,ready.count,?_⟩,free,
      scratch.high 50 (by decide),scratch.high 51 (by decide),scratch.high 53 (by decide),
      scratch.high 54 (by decide),scratch.high 55 (by decide),scratch.high 56 (by decide)⟩
    intro b lo up
    have cases' : b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ready.scratch _ lo up
  have read := readBoth_runs dec (scratch.high 57 (by decide)) (scratch.high 58 (by decide))
    pos p q rfl rfl
  have dot := rowDotFramed_runs frame data hi free hm zeta hz i left j k p q c e xs ys
    (unary (rowTag M r y.2).val) (ulist (digitsOf u.val)) u
  let dc := Dot.offsetCost w h M r (List.ofFn m).sum
  have right := readRight_runs dec pos q rfl (w+1) dc sum dot
  obtain ⟨ordinary,scaled⟩ := steps i left hit j hj ok k p q c e xs ys
  obtain ⟨l₁,l₂⟩ := index_bound (show M ≤ 4*h+2 by omega) hr dc
  have ld : dc ≤ Dot.rowFactor h*(w+2)^2 :=
    Dot.offsetCost_le (M := M) (r := r) w (by unfold Dot.sizeCap; omega)
      (by unfold Dot.sizeCap; omega) hs
  exact ⟨withIndices_runs ready j rfl (w+1) (FrameSolve.entry d m col row) read ordinary
    (Nat.add_le_add_right l₁ _),
    withIndices_runs ready j rfl (w+1) (FrameSolve.scaled m zeta (subTarget P) i x row)
      right scaled (by omega)⟩

end HasseCounting.Stack.SampleSweep.SystemTables
