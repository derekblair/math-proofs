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

def releaseDigitsTicks (x y : Alphabet r → ℕ) :=
  (ulist (digitsOf x)).length+1 + ((ulist (digitsOf y)).length+1)

theorem releaseDigits_exact (x y : Alphabet r → ℕ)
    (a0 : s (work 54) = []) (b0 : s (work 57) = []) :
    Runs releaseDigits (atDigits s x y) s (releaseDigitsTicks x y) := by
  have first := erase_exact (X := work 54) (s := s[work 57 ↦ ulist (digitsOf y)])
    a0 (ulist (digitsOf x))
  have second := erase_exact b0 (ulist (digitsOf y))
  exact first.seq second

theorem releaseDigits_runs (x y : Alphabet r → ℕ) (hx : deg x ≤ M) (hy : deg y ≤ M)
    (a0 : s (work 54) = []) (b0 : s (work 57) = []) :
    RunsLE releaseDigits (atDigits s x y) s (M+r+1 + (M+r+1)) :=
  (releaseDigits_exact x y a0 b0).le (Nat.add_le_add
    (Nat.add_le_add_right (digitsSize x hx) 1) (Nat.add_le_add_right (digitsSize y hy) 1))

def useSlot (body : Flow Reg) : Flow Reg :=
  .seq (borrow (work 10) (work 58) (work 9)) <|
  .seq body <|
  .seq (repay (work 10) (work 9)) <|
  .seq releaseDigits (moveWord total a tmp)

def slotCost (w M r c : ℕ) :=
  M+1+(M+1) + (c + (M+1+(M+1) + (M+r+1+(M+r+1) + (2*(w+1)+2))))

def useSlotTicks (w : ℕ) (k : Fin M) (x y : Alphabet r → ℕ) (c : ℕ) :=
  M+1+(k.val+1) + (c + (k.val+1+(M+1) + (releaseDigitsTicks x y + (2*(w+1)+2))))

theorem useSlotTicks_le (w : ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) {c cap : ℕ} (le : c ≤ cap) :
    useSlotTicks w k x.val y.val c ≤ slotCost w M r cap := by
  have lx := digitsSize (M := M) x.val (by simpa using x.property.le)
  have ly := digitsSize (M := M) y.val (by simpa using y.property)
  have lt := k.isLt
  unfold useSlotTicks releaseDigitsTicks slotCost
  omega

theorem useSlot_exact (p : EquationFrame s M r w h t i)
    (k : Fin M) (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (tag : ℕ) (value : ℤ)
    {body : Flow Reg} {cost : ℕ}
    (run : Runs body ((atSlot s k x.val y.val)[work 55 ↦ unary tag])
      ((atSlot s k x.val y.val)[total ↦ enc (w+1) value]) cost) :
    Runs (useSlot body) (decoded (savedColumn s (k,y)) x.val tag)
      (s[a ↦ enc (w+1) value]) (useSlotTicks w k x.val y.val cost) := by
  let v := atDigits s x.val y.val
  let word := enc (w+1) value
  have load := borrow_exact (X := work 10) (Y := work 58) (T := work 9)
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
  have unload := repay_exact (X := work 10) (T := work 9) (s := v[total ↦ word])
    (x := M) (by decide) p.sweep.bound p.spare k.val
  have back : borrowed (v[total ↦ word]) (work 10) (work 9) M k.val =
      (atSlot s k x.val y.val)[total ↦ word] := by
    funext b
    cases b <;> first | rfl | simp [atSlot,v,borrowed,Function.update_apply]
  have clean := releaseDigits_exact (s := s[total ↦ word]) x.val y.val
    (p.high 54 (by decide)) (p.high 57 (by decide))
  have result : v[total ↦ word] = atDigits (s[total ↦ word]) x.val y.val := by
    funext b
    cases b <;> first | rfl | simp [v,atDigits,Function.update_apply]
  have mv := transfer_exact (X := total) (Y := a) (by decide)
    p.dest (p.ports.clear a (by decide)) p.ports.temp (w+1) value
  rw [before,after] at load
  rw [back,result] at unload
  exact load.seq (run.seq (unload.seq (clean.seq mv)))

theorem useSlot_runs (p : EquationFrame s M r w h t i)
    (k : Fin M) (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (tag : ℕ) (value : ℤ)
    {body : Flow Reg} {cost : ℕ}
    (run : RunsLE body ((atSlot s k x.val y.val)[work 55 ↦ unary tag])
      ((atSlot s k x.val y.val)[total ↦ enc (w+1) value]) cost) :
    RunsLE (useSlot body) (decoded (savedColumn s (k,y)) x.val tag)
      (s[a ↦ enc (w+1) value]) (slotCost w M r cost) := by
  obtain ⟨c,le,step⟩ := run
  exact (useSlot_exact p k x y tag value step).le (useSlotTicks_le w k x y le)

def ordinaryWord := rowCase (useSlot ordinaryCE) (useSlot ordinaryPC)

def ordinaryCost (w h M r S : ℕ) :=
  branchCost M + slotCost w M r (ceCost w h M r + pcCost w h M r S)

/-- A coefficient depends on the column slot and both offsets. Only
the population branch reads the multiplicities. -/
def ordinaryTicks (w h : ℕ) (m : Fin M → ℕ) (col : Unknown (Alphabet r) (Fin M)) :
    Row (Alphabet r) (Fin M) → ℕ
  | .inl (l,x) => branchTicks M l.val +
      useSlotTicks w col.1 x.val col.2.val (ceTicks w h col.1 x col.2 l)
  | .inr (j,x) => branchTicks M (M+(Exec.number r j).val) +
      useSlotTicks w col.1 x.val col.2.val (pcTicks w h m col.1 x col.2 j)

theorem ordinaryTicks_le (w h : ℕ) (m : Fin M → ℕ) (col : Unknown (Alphabet r) (Fin M))
    (row : Row (Alphabet r) (Fin M)) :
    ordinaryTicks w h m col row ≤ ordinaryCost w h M r (List.ofFn m).sum := by
  obtain ⟨k,y⟩ := col
  unfold ordinaryCost
  rcases row with ⟨l,x⟩|⟨j,x⟩
  · rw [ordinaryTicks]
    exact Nat.add_le_add (branchTicks_le _ _) (useSlotTicks_le w k x y
      ((ceTicks_le w h k x y l).trans (Nat.le_add_right _ _)))
  · rw [ordinaryTicks]
    exact Nat.add_le_add (branchTicks_le _ _) (useSlotTicks_le w k x y
      ((pcTicks_le w h m k x y j).trans (Nat.le_add_left _ _)))

theorem ordinaryWord_exact (p : EquationFrame s M r w h t i)
    (slots : s (work 4) = ulist (List.ofFn m)) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (col : Unknown (Alphabet r) (Fin M)) (row : Row (Alphabet r) (Fin M)) :
    Runs ordinaryWord (decodedRow (savedColumn s col) row)
      (s[a ↦ enc (w+1) (FrameSolve.entry d m col row)]) (ordinaryTicks w h m col row) := by
  obtain ⟨k,y⟩ := col
  unfold ordinaryWord
  rcases row with ⟨l,x⟩|⟨j,x⟩
  · rw [decoded_ce,ordinaryTicks]
    have run := ordinaryCE_exact (p.coeff slots k x y) hm hd p.sweep.count
      (p.high 55 (by decide)) (p.high 63 (by decide)) l
    apply rowCase_ce_exact (s := decoded (savedColumn s (k,y)) x.val l.val) (M := M)
      p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide)) l rfl
    exact useSlot_exact p k x y l.val _ run
  · rw [decoded_pc,ordinaryTicks]
    have run := ordinaryPC_exact (p.coeff slots k x y) hm hd p.sweep.count
      (p.high 55 (by decide)) (p.high 63 (by decide)) j
    apply rowCase_pc_exact (s := decoded (savedColumn s (k,y)) x.val (M+(Exec.number r j).val)) (M := M)
      p.sweep.bound (p.high 50 (by decide)) (p.high 51 (by decide)) (Exec.number r j).val rfl
    rw [unbias]
    exact useSlot_exact p k x y (Exec.number r j).val _ run

theorem ordinaryWord_runs (p : EquationFrame s M r w h t i)
    (slots : s (work 4) = ulist (List.ofFn m)) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (col : Unknown (Alphabet r) (Fin M)) (row : Row (Alphabet r) (Fin M)) :
    RunsLE ordinaryWord (decodedRow (savedColumn s col) row)
      (s[a ↦ enc (w+1) (FrameSolve.entry d m col row)]) (ordinaryCost w h M r (List.ofFn m).sum) :=
  (ordinaryWord_exact p slots hm hd col row).le (ordinaryTicks_le w h m col row)

end HasseCounting.Stack.SampleSweep.SystemTables
