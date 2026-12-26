import HasseConvolutionScan
import HasseScaledRow

/-! Run the ordinary entry from the two decoded indices. Select the
equation before reusing the slot count as an argument to Dot.entry. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {M r w h t : ℕ} {k : Fin M} {m : Fin M → ℕ}
  {x : OffsetBelow (Alphabet r) (Fintype.card (Fin M))}
  {y : OffsetLE (Alphabet r) (Fintype.card (Fin M))}
  {d : Fin M → Alphabet r → ℤ}

variable {i : ℕ}

def atDigits (s : Store Reg) (x y : Alphabet r → ℕ) :=
  s[work 57 ↦ ulist (digitsOf y)][work 54 ↦ ulist (digitsOf x)]

def atSlot (s : Store Reg) (k : Fin M) (x y : Alphabet r → ℕ) :=
  borrowed (atDigits s x y) (work 10) (work 9) M k.val

theorem EquationFrame.coeff (p : EquationFrame s M r w h t i)
    (slots : s (work 4) = ulist (List.ofFn m)) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) :
    CoeffFrame (atSlot s k x.val y.val) w h t m k x y := by
  have b := p.ports
  have clear : alu.Clear (atSlot s k x.val y.val) :=
    (((b.clear.upd (A := work 57) (by decide)).upd (A := work 54) (by decide)).upd
      (A := work 9) (by decide)).upd (A := work 10) (by decide)
  exact ⟨⟨b.width,clear,b.wide,b.unit,b.temp,b.spare,b.six,b.seven,b.eight,
    b.x,b.divisor,b.quotient,b.parity,b.count,b.half⟩,
    ⟨rfl,rfl,p.high 50 (by decide),p.high 51 (by decide),p.high 56 (by decide),
      p.high 59 (by decide),p.high 61 (by decide),p.high 62 (by decide)⟩,
    p.size,p.point,slots,rfl,p.src,p.saved,p.divisor,p.dest⟩

def releaseDigits : Flow Reg := .seq (dropAll (work 54)) (dropAll (work 57))

theorem releaseDigits_runs (x y : Alphabet r → ℕ) (hx : deg x ≤ M) (hy : deg y ≤ M)
    (a0 : s (work 54) = []) (b0 : s (work 57) = []) :
    RunsLE releaseDigits (atDigits s x y) s (M+r+1 + (M+r+1)) := by
  have first := erase_runs (X := work 54) (s := s[work 57 ↦ ulist (digitsOf y)])
    a0 (ulist (digitsOf x))
  have second := erase_runs b0 (ulist (digitsOf y))
  have lx := digitsSize x hx
  have ly := digitsSize y hy
  exact (first.seq second).mono (by omega)

def useSlot (body : Flow Reg) : Flow Reg :=
  .seq (borrow (work 10) (work 58) (work 9)) <|
  .seq body <|
  .seq (repay (work 10) (work 9)) <|
  .seq releaseDigits (moveWord total a tmp)

def slotCost (w M r c : ℕ) :=
  M+1+(M+1) + (c + (M+1+(M+1) + (M+r+1+(M+r+1) + (2*(w+1)+2))))

theorem useSlot_runs (p : EquationFrame s M r w h t i)
    (k : Fin M) (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (tag : ℕ) (value : ℤ)
    {body : Flow Reg} {cost : ℕ}
    (run : RunsLE body ((atSlot s k x.val y.val)[work 55 ↦ unary tag])
      ((atSlot s k x.val y.val)[total ↦ enc (w+1) value]) cost) :
    RunsLE (useSlot body) (decoded (savedColumn s (k,y)) x.val tag)
      (s[a ↦ enc (w+1) value]) (slotCost w M r cost) := by
  let v := atDigits s x.val y.val
  let word := enc (w+1) value
  have load := borrow_runs (X := work 10) (Y := work 58) (T := work 9)
    (s := v[work 55 ↦ unary tag]) (x := M) (by decide) p.sweep.bound
    (p.high 58 (by decide)) p.spare k.val
  have before : (v[work 55 ↦ unary tag])[work 58 ↦ unary k.val] =
      decoded (savedColumn s (k,y)) x.val tag := by
    funext b
    by_cases e : b = work 58
    · subst b; rfl
    by_cases g : b = work 55
    · subst b; rfl
    simp [v,atDigits,decoded,savedColumn,Function.update_apply,e,g]
  have after : borrowed (v[work 55 ↦ unary tag]) (work 10) (work 9) M k.val =
      (atSlot s k x.val y.val)[work 55 ↦ unary tag] := by
    funext b
    by_cases e : b = work 55
    · subst b; rfl
    simp [atSlot,v,borrowed,Function.update_apply,e]
  have unload := repay_runs (X := work 10) (T := work 9) (s := v[total ↦ word])
    (x := M) (by decide) p.sweep.bound p.spare k.val
  have back : borrowed (v[total ↦ word]) (work 10) (work 9) M k.val =
      (atSlot s k x.val y.val)[total ↦ word] := by
    funext b
    cases b <;> first | rfl | simp [atSlot,v,borrowed,Function.update_apply]
  have clean := releaseDigits_runs (M := M) (s := s[total ↦ word]) x.val y.val
    (by simpa using x.property.le) (by simpa using y.property)
    (p.high 54 (by decide)) (p.high 57 (by decide))
  have result : v[total ↦ word] = atDigits (s[total ↦ word]) x.val y.val := by
    funext b
    cases b <;> first | rfl | simp [v,atDigits,Function.update_apply]
  have mv := transfer_runs (X := total) (Y := a) (by decide)
    p.dest (p.ports.clear a (by decide)) p.ports.temp (w+1) value
  exact ((load.congr before after le_rfl).seq
    (run.seq ((unload.congr back result le_rfl).seq (clean.seq mv)))).mono
    (by unfold slotCost; omega)

def ordinaryWord := rowCase (useSlot ordinaryCE) (useSlot ordinaryPC)

def ordinaryCost (w h M r S : ℕ) :=
  branchCost M + slotCost w M r (ceCost w h M r + pcCost w h M r S)

theorem ordinaryWord_runs (p : EquationFrame s M r w h t i)
    (slots : s (work 4) = ulist (List.ofFn m)) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (col : Unknown (Alphabet r) (Fin M)) (row : Row (Alphabet r) (Fin M)) :
    RunsLE ordinaryWord (decodedRow (savedColumn s col) row)
      (s[a ↦ enc (w+1) (FrameSolve.entry d m col row)]) (ordinaryCost w h M r (List.ofFn m).sum) := by
  obtain ⟨k,y⟩ := col
  unfold ordinaryWord ordinaryCost
  rcases row with ⟨l,x⟩|⟨j,x⟩
  · rw [decoded_ce]
    have run := ordinaryCE_runs (p.coeff slots k x y) hm hd p.sweep.count
      (p.high 55 (by decide)) (p.high 63 (by decide)) l
    apply rowCase_ce (s := decoded (savedColumn s (k,y)) x.val l.val) (M := M)
      p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide)) l rfl
    exact useSlot_runs p k x y l.val _ (run.mono (Nat.le_add_right _ _))
  · rw [decoded_pc]
    have run := ordinaryPC_runs (p.coeff slots k x y) hm hd p.sweep.count
      (p.high 55 (by decide)) (p.high 63 (by decide)) j
    apply rowCase_pc (s := decoded (savedColumn s (k,y)) x.val (M+(Exec.number r j).val)) (M := M)
      p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide)) (Exec.number r j).val rfl
    rw [unbias]
    exact useSlot_runs p k x y (Exec.number r j).val _ (run.mono (Nat.le_add_left _ _))

end HasseCounting.Stack.SampleSweep.SystemTables
