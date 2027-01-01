import HasseConvolutionWord
import HassePopulationWord

/-! Complete the scaled right side. The shared dot product is parked
outside the arithmetic unit on 60 until the last addition or product. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M r w h t i : ℕ} {s : Store Reg}

def scaledCE := Flow.seq convolutionTerm (addInto alu (work 60) source total tmp)
def scaledPC := Flow.seq targetDiff (mulInto alu (work 60) save total tmp)

def scaledBody := rowCase scaledCE scaledPC

def scaledWord : Flow Reg :=
  .seq (moveWord a (work 60) tmp) (.seq scaledBody (moveWord total a tmp))

def scaledCost (w h M r : ℕ) :=
  2*(w+1)+2 + (branchCost M + (termCost w h M r + (8*(w+1)+8) +
    (diffCost M r w + Dot.productCost (w+1))) + (2*(w+1)+2))

theorem scaledCE_exact (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (k : Fin M) (sum : ℤ) :
    Runs scaledCE (decoded (s[work 60 ↦ enc (w+1) sum]) x k.val)
      (s[total ↦ enc (w+1) (sum + (i+1 : ℤ)*sampleEntry h t k.val r*f x k)])
      (termTicks w h i x k + (8*(w+1)+8)) := by
  let y := (i+1 : ℤ)*sampleEntry h t k.val r*f x k
  let u := s[work 60 ↦ enc (w+1) sum][source ↦ enc (w+1) y]
  have clear : alu.Clear u :=
    (p.ports.clear.upd (A := work 60) (by decide)).upd (A := source) (by decide)
  have add := addInto_runs alu (A := work 60) (B := source) (C := total) (T := tmp)
    (by decide) (w+1) sum y (s := u) rfl rfl clear p.ports.temp
  rw [show u total = [] from p.dest,List.append_nil] at add
  have run := convolutionTerm_exact p f old bank hm x ok k (enc (w+1) sum)
  refine (run.seq add).congr ?_ rfl
  funext reg
  by_cases he : reg = work 60
  · subst reg; exact (p.high 60 (by decide)).symm
  by_cases hs : reg = source
  · subst reg; exact p.src.symm
  simp [u,y,Function.update_apply,he,hs]

theorem scaledCE_runs (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (hi : i ≤ w) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (k : Fin M) (sum : ℤ) :
    RunsLE scaledCE (decoded (s[work 60 ↦ enc (w+1) sum]) x k.val)
      (s[total ↦ enc (w+1) (sum + (i+1 : ℤ)*sampleEntry h t k.val r*f x k)])
      (termCost w h M r + (8*(w+1)+8)) :=
  (scaledCE_exact p f old bank hm x ok k sum).le (Nat.add_le_add (termTicks_le h hi x ok k) le_rfl)

theorem scaledPC_exact (p : EquationFrame s M r w h t i) (N : Alphabet r → ℤ)
    (target : s (work 0) = Child.packed (w+1) r N)
    (x : Alphabet r → ℕ) (j : Alphabet r) (sum : ℤ) :
    Runs scaledPC (decoded (s[work 60 ↦ enc (w+1) sum]) x (Exec.number r j).val)
      (s[total ↦ enc (w+1) (sum * (N j - x j))]) (diffTicks w x j + Dot.productCost (w+1)) := by
  let v := s[work 60 ↦ enc (w+1) sum]
  have b := p.ports
  have pv : Dot.Workspace v w := ⟨b.width,b.clear.upd (by decide),b.wide,b.unit,b.temp,
    b.spare,b.six,b.seven,b.eight,b.x,b.divisor,b.quotient,b.parity,b.count,b.half⟩
  have diff := targetDiff_exact pv N j x target p.sweep.count (p.high 50 (by decide))
    (p.high 54 (by decide)) (p.high 55 (by decide)) (p.high 56 (by decide)) p.divisor p.src p.saved
  exact diff.seq (product_exact (X := work 60) (Y := save) (Z := total) (by decide)
    p.ports (p.high 60 (by decide)) p.saved p.dest sum (N j - x j))

theorem scaledPC_runs (p : EquationFrame s M r w h t i) (N : Alphabet r → ℤ)
    (target : s (work 0) = Child.packed (w+1) r N)
    (x : Alphabet r → ℕ) (ok : deg x ≤ M) (j : Alphabet r) (sum : ℤ) :
    RunsLE scaledPC (decoded (s[work 60 ↦ enc (w+1) sum]) x (Exec.number r j).val)
      (s[total ↦ enc (w+1) (sum * (N j - x j))]) (diffCost M r w + Dot.productCost (w+1)) :=
  (scaledPC_exact p N target x j sum).le (Nat.add_le_add (diffTicks_le w x ok j) le_rfl)

theorem unbias (s : Store Reg) (x : Alphabet r → ℕ) (M j : ℕ) :
    (decoded s x (M+j))[work 55 ↦ unary j] = decoded s x j := by
  funext reg
  by_cases he : reg = work 55
  · subst reg; rfl
  simp [decoded,Function.update_apply,he]

/-- Once the dot product has been computed, the row tag fixes which
arithmetic and addressing costs remain. No sample or bank values enter. -/
def scaledBodyTicks (w h i : ℕ) : Row (Alphabet r) (Fin M) → ℕ
  | .inl (k,u) => branchTicks M k.val + (termTicks w h i u.val k + (8*(w+1)+8))
  | .inr (j,u) => branchTicks M (M+(Exec.number r j).val) +
      (diffTicks w u.val j + Dot.productCost (w+1))

def scaledTicks (w h i : ℕ) (row : Row (Alphabet r) (Fin M)) :=
  2*(w+1)+2 + (scaledBodyTicks w h i row + (2*(w+1)+2))

/-- Only the convolution equation converts a unary level to a word.
Passing to the next level adds one conversion round per such row. -/
def scaledIncrement (w : ℕ) : Row (Alphabet r) (Fin M) → ℕ
  | .inl _ => 9*(w+1)+11
  | .inr _ => 0

theorem scaledTicks_succ (w h i : ℕ) (row : Row (Alphabet r) (Fin M)) :
    scaledTicks w h (i+1) row = scaledTicks w h i row + scaledIncrement w row := by
  rcases row with ⟨k,u⟩|⟨j,u⟩
  · simp only [scaledTicks,scaledBodyTicks,scaledIncrement,termTicks,levelProductTicks,levelWordCost]
    ring
  · rfl

theorem scaledTicks_le (h : ℕ) (hi : i ≤ w) (row : Row (Alphabet r) (Fin M)) :
    scaledTicks w h i row ≤ scaledCost w h M r := by
  unfold scaledTicks scaledCost
  refine Nat.add_le_add le_rfl (Nat.add_le_add ?_ le_rfl)
  rcases row with ⟨k,u⟩|⟨j,u⟩
  · rw [scaledBodyTicks]
    have ok : deg u.val ≤ M := by simpa using u.property.le
    exact Nat.add_le_add (branchTicks_le _ _)
      ((Nat.add_le_add (termTicks_le h hi u.val ok k) le_rfl).trans (Nat.le_add_right _ _))
  · rw [scaledBodyTicks]
    have ok : deg u.val ≤ M := by simpa using u.property.le
    exact Nat.add_le_add (branchTicks_le _ _)
      ((Nat.add_le_add (diffTicks_le w u.val ok j) le_rfl).trans (Nat.le_add_left _ _))

theorem scaledWord_exact (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (_hi : i ≤ w) (N : Alphabet r → ℤ)
    (target : s (work 0) = Child.packed (w+1) r N)
    (m : Fin M → ℕ) (zeta : Fin M → ℤ) (hz : ∀ k, zeta k = sampleEntry h t k.val r)
    (row : Row (Alphabet r) (Fin M)) :
    let x := fun q : Unknown (Alphabet r) (Fin M) => f q.2.val q.1
    let sum := FrameSolve.dot m zeta x (liftBelow (splitRow M r row).1)
    Runs scaledWord ((decodedRow s row)[a ↦ enc (w+1) sum])
      (s[a ↦ enc (w+1) (FrameSolve.scaled m zeta N i x row)]) (scaledTicks w h i row) := by
  intro x sum
  let v := s[work 60 ↦ enc (w+1) sum]
  let y := FrameSolve.scaled m zeta N i x row
  have ha : s a = [] := p.ports.clear a (by decide)
  have move := transfer_exact (X := a) (Y := work 60) (s := decodedRow s row)
    (by decide) ha (p.high 60 (by decide)) p.ports.temp (w+1) sum
  have start : (decodedRow s row)[work 60 ↦ enc (w+1) sum] = decodedRow v row := by
    funext q
    by_cases he : q = work 60
    · subst q; rfl
    simp [v,decodedRow,decoded,Function.update_apply,he]
  have back := transfer_exact (X := total) (Y := a) (by decide) p.dest ha p.ports.temp (w+1) y
  refine (move.congr start rfl).seq (Runs.seq (p := scaledBody)
    (a := scaledBodyTicks w h i row) ?_ back)
  unfold scaledBody
  rcases row with ⟨k,u⟩|⟨j,u⟩
  · rw [decoded_ce,scaledBodyTicks]
    apply rowCase_ce_exact (s := decoded v u.val k.val) (M := M) p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide)) k rfl
    have eq : y = sum + (i+1 : ℤ)*sampleEntry h t k.val r*f u.val k := by
      change sum + (i+1 : ℤ)*zeta k*f u.val k = _
      rw [hz]
    rw [eq]
    exact scaledCE_exact p f old bank hm u.val (by simpa using u.property.le) k sum
  · rw [decoded_pc,scaledBodyTicks]
    apply rowCase_pc_exact (s := decoded v u.val (M+(Exec.number r j).val)) (M := M) p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide))
      (Exec.number r j).val rfl
    rw [unbias]
    exact scaledPC_exact p N target u.val j sum

theorem scaledWord_runs (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (hi : i ≤ w) (N : Alphabet r → ℤ)
    (target : s (work 0) = Child.packed (w+1) r N)
    (m : Fin M → ℕ) (zeta : Fin M → ℤ) (hz : ∀ k, zeta k = sampleEntry h t k.val r)
    (row : Row (Alphabet r) (Fin M)) :
    let x := fun q : Unknown (Alphabet r) (Fin M) => f q.2.val q.1
    let sum := FrameSolve.dot m zeta x (liftBelow (splitRow M r row).1)
    RunsLE scaledWord ((decodedRow s row)[a ↦ enc (w+1) sum])
      (s[a ↦ enc (w+1) (FrameSolve.scaled m zeta N i x row)]) (scaledCost w h M r) :=
  (scaledWord_exact p f old bank hm hi N target m zeta hz row).le (scaledTicks_le h hi row)

end HasseCounting.Stack.SampleSweep.SystemTables
