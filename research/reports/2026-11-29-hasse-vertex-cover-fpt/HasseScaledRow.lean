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

theorem scaledCE_runs (p : EquationFrame s M r w h t i)
    (f : (Alphabet r → ℕ) → Fin M → ℤ) (old : List ℤ)
    (bank : s (work 25) = levelBits (w+1) f ++ cellWords (w+1) old)
    (hm : M ≤ 2*h+2) (hi : i ≤ w) (x : Alphabet r → ℕ) (ok : deg x ≤ M)
    (k : Fin M) (sum : ℤ) :
    RunsLE scaledCE (decoded (s[work 60 ↦ enc (w+1) sum]) x k.val)
      (s[total ↦ enc (w+1) (sum + (i+1 : ℤ)*sampleEntry h t k.val r*f x k)])
      (termCost w h M r + (8*(w+1)+8)) := by
  let y := (i+1 : ℤ)*sampleEntry h t k.val r*f x k
  let u := s[work 60 ↦ enc (w+1) sum][source ↦ enc (w+1) y]
  have clear : alu.Clear u :=
    (p.ports.clear.upd (A := work 60) (by decide)).upd (A := source) (by decide)
  have add := addInto_runs alu (A := work 60) (B := source) (C := total) (T := tmp)
    (by decide) (w+1) sum y (s := u) rfl rfl clear p.ports.temp
  rw [show u total = [] from p.dest,List.append_nil] at add
  have run := convolutionTerm_runs p f old bank hm hi x ok k (enc (w+1) sum)
  refine (run.seq (add.le le_rfl)).congr rfl ?_ le_rfl
  funext b
  by_cases he : b = work 60
  · subst b; exact (p.high 60 (by decide)).symm
  by_cases hs : b = source
  · subst b; exact p.src.symm
  simp [u,y,Function.update_apply,he,hs]

theorem scaledPC_runs (p : EquationFrame s M r w h t i) (N : Alphabet r → ℤ)
    (target : s (work 0) = Child.packed (w+1) r N)
    (x : Alphabet r → ℕ) (ok : deg x ≤ M) (j : Alphabet r) (sum : ℤ) :
    RunsLE scaledPC (decoded (s[work 60 ↦ enc (w+1) sum]) x (Exec.number r j).val)
      (s[total ↦ enc (w+1) (sum * (N j - x j))]) (diffCost M r w + Dot.productCost (w+1)) := by
  let v := s[work 60 ↦ enc (w+1) sum]
  have b := p.ports
  have pv : Dot.Workspace v w := ⟨b.width,b.clear.upd (by decide),b.wide,b.unit,b.temp,
    b.spare,b.six,b.seven,b.eight,b.x,b.divisor,b.quotient,b.parity,b.count,b.half⟩
  have diff := targetDiff_runs pv N j x ok target p.sweep.count (p.high 50 (by decide))
    (p.high 54 (by decide)) (p.high 55 (by decide)) (p.high 56 (by decide)) p.divisor p.src p.saved
  exact diff.seq (product_runs (X := work 60) (Y := save) (Z := total) (by decide)
    p.ports (p.high 60 (by decide)) p.saved p.dest sum (N j - x j))

theorem unbias (s : Store Reg) (x : Alphabet r → ℕ) (M j : ℕ) :
    (decoded s x (M+j))[work 55 ↦ unary j] = decoded s x j := by
  funext b
  by_cases he : b = work 55
  · subst b; rfl
  simp [decoded,Function.update_apply,he]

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
      (s[a ↦ enc (w+1) (FrameSolve.scaled m zeta N i x row)]) (scaledCost w h M r) := by
  intro x sum
  let v := s[work 60 ↦ enc (w+1) sum]
  let y := FrameSolve.scaled m zeta N i x row
  have ha : s a = [] := p.ports.clear a (by decide)
  have move := transfer_runs (X := a) (Y := work 60) (s := decodedRow s row)
    (by decide) ha (p.high 60 (by decide)) p.ports.temp (w+1) sum
  have start : (decodedRow s row)[work 60 ↦ enc (w+1) sum] = decodedRow v row := by
    funext q
    by_cases he : q = work 60
    · subst q; rfl
    simp [v,decodedRow,decoded,Function.update_apply,he]
  have back := transfer_runs (X := total) (Y := a) (by decide) p.dest ha p.ports.temp (w+1) y
  refine (move.congr rfl start le_rfl).seq (RunsLE.seq (p := scaledBody)
    (a := branchCost M + (termCost w h M r + (8*(w+1)+8) +
      (diffCost M r w + Dot.productCost (w+1)))) ?_ back)
  unfold scaledBody
  rcases row with ⟨k,u⟩|⟨j,u⟩
  · rw [decoded_ce]
    apply rowCase_ce (s := decoded v u.val k.val) (M := M) p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide)) k rfl
    have eq : y = sum + (i+1 : ℤ)*sampleEntry h t k.val r*f u.val k := by
      change sum + (i+1 : ℤ)*zeta k*f u.val k = _
      rw [hz]
    rw [eq]
    exact (scaledCE_runs p f old bank hm hi u.val (by simpa using u.property.le) k sum).mono
      (Nat.le_add_right _ _)
  · rw [decoded_pc]
    apply rowCase_pc (s := decoded v u.val (M+(Exec.number r j).val)) (M := M) p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide))
      (Exec.number r j).val rfl
    rw [unbias]
    exact (scaledPC_runs p N target u.val (by simpa using u.property.le) j sum).mono
      (Nat.le_add_left _ _)

end HasseCounting.Stack.SampleSweep.SystemTables
