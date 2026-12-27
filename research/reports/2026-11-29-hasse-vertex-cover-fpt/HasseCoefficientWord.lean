import HasseOffsetMatch
import HasseConvolutionWord

/-! The column slot is on 10. In either shifted case, the coordinate
on 11 is the exponent index of the inactive sampled entry. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer Routines Records CoMoMRecursiveEvaluator CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

structure CoeffFrame (s : Store Reg) (w h t : ℕ) {M r : ℕ} (m : Fin M → ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) : Prop where
  ports : Dot.Workspace s w
  digits : MatchPorts s x y
  size : s core = unary h
  sample : s z = enc (w+1) t
  slots : s (work 4) = ulist (List.ofFn m)
  slot : s (work 10) = unary k.val
  src : s source = []
  saved : s save = []
  divisor : s den = []
  dest : s total = []

variable {s : Store Reg} {M r w h t : ℕ} {k : Fin M} {m : Fin M → ℕ}
  {x : OffsetBelow (Alphabet r) (Fintype.card (Fin M))}
  {y : OffsetLE (Alphabet r) (Fintype.card (Fin M))}
  {d : Fin M → Alphabet r → ℤ}

theorem CoeffFrame.indexed (p : CoeffFrame s w h t m k x y) (n i : ℕ) :
    CoeffFrame (borrowed s (work 11) (work 63) n i) w h t m k x y := by
  have b := p.ports
  have a0 := p.digits
  have clear : alu.Clear (borrowed s (work 11) (work 63) n i) :=
    (b.clear.upd (A := work 63) (by decide)).upd (A := work 11) (by decide)
  exact ⟨⟨b.width,clear,b.wide,b.unit,b.temp,b.spare,b.six,b.seven,b.eight,b.x,b.divisor,
    b.quotient,b.parity,b.count,b.half⟩,⟨a0.row,a0.col,a0.t,a0.u,a0.v,a0.index,a0.first,a0.second⟩,
    p.size,p.sample,p.slots,p.slot,p.src,p.saved,p.divisor,p.dest⟩

def writeZero := zeroWord pw tmp total
def writeOne := oneWord pw tmp total
def writeNeg := Flow.seq Dot.entry (negInto alu save total tmp)
def writeWeight := Flow.seq Dot.weight (moveWord den total tmp)

theorem writeZero_exact (p : CoeffFrame s w h t m k x y) :
    Runs writeZero s (s[total ↦ enc (w+1) 0]) (3*(w+1)+2) := by
  have run := zeroWord_runs (W := pw) (W' := tmp) (A := total)
    (by decide) (w+1) p.ports.width p.ports.temp
  rw [p.dest,List.append_nil,← enc_zero] at run
  exact run

theorem writeZero_runs (p : CoeffFrame s w h t m k x y) :
    RunsLE writeZero s (s[total ↦ enc (w+1) 0]) (3*w+7) :=
  (writeZero_exact p).le (by omega)

theorem writeOne_exact (p : CoeffFrame s w h t m k x y) :
    Runs writeOne s (s[total ↦ enc (w+1) 1]) (3*w+7) :=
  oneWord_runs (W := pw) (W' := tmp) (A := total)
    (by decide) w p.ports.width p.ports.temp p.dest

theorem writeOne_runs (p : CoeffFrame s w h t m k x y) :
    RunsLE writeOne s (s[total ↦ enc (w+1) 1]) (3*w+7) :=
  (writeOne_exact p).le le_rfl

def negCost (w h M r : ℕ) := Dot.entryCost w h M r + (6*(w+1)+6)

def negTicks (w h : ℕ) (k : Fin M) (j : Alphabet r) :=
  Dot.entryTicks w h k.val (Exec.number r j).val + (6*(w+1)+6)

theorem negTicks_le (w h : ℕ) (k : Fin M) (j : Alphabet r) : negTicks w h k j ≤ negCost w h M r := by
  have ha := Layout.acceptCost_mono w h k.isLt.le (Exec.number r j).isLt.le
  have hb := Layout.powCost_mono w k.isLt.le (Exec.number r j).isLt.le
  unfold negTicks negCost
  refine Nat.add_le_add ((Dot.entryTicks_le w h k.val (Exec.number r j).val).trans ?_) le_rfl
  exact Nat.add_le_add ha (Nat.add_le_add hb le_rfl)

theorem writeNeg_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    Runs writeNeg s (s[total ↦ enc (w+1) (-sampleEntry h t k.val (Exec.number r j).val)])
      (negTicks w h k j) := by
  have run := Dot.entry_exact p.ports tag p.slot p.size p.sample (k.isLt.trans_le hm)
    p.src p.divisor p.saved
  let val := sampleEntry h t k.val (Exec.number r j).val
  let v := s[save ↦ enc (w+1) val]
  have neg := negInto_runs alu (A := save) (C := total) (T := tmp) (by decide)
    (w+1) val (s := v) rfl (p.ports.clear.upd (A := save) (by decide)) p.ports.temp
  rw [show v total = [] from p.dest,List.append_nil] at neg
  have back : v[save ↦ []] = s := by
    unfold v
    rw [Function.update_idem,← p.saved,Function.update_eq_self]
  rw [back] at neg
  exact run.seq neg

theorem writeNeg_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE writeNeg s (s[total ↦ enc (w+1) (-sampleEntry h t k.val (Exec.number r j).val)])
      (negCost w h M r) :=
  (writeNeg_exact p hm j tag).le (negTicks_le w h k j)

def weightWordCost (w h M r S : ℕ) := Dot.weightCost w h M r S + (2*(w+1)+2)

def weightWordTicks (w h : ℕ) (m : Fin M → ℕ) (k : Fin M) (j : Alphabet r) :=
  Dot.weightTicks w h (Exec.number r j).val m k + (2*(w+1)+2)

theorem weightWordTicks_le (w h : ℕ) (m : Fin M → ℕ) (k : Fin M) (j : Alphabet r) :
    weightWordTicks w h m k j ≤ weightWordCost w h M r (List.ofFn m).sum := by
  have ha := Layout.acceptCost_mono w h k.isLt.le (Exec.number r j).isLt.le
  have hb := Layout.powCost_mono w k.isLt.le (Exec.number r j).isLt.le
  have hk := k.isLt.le
  unfold weightWordTicks weightWordCost
  refine Nat.add_le_add ((Dot.weightTicks_le w h (Exec.number r j).val m k).trans ?_) le_rfl
  unfold Dot.weightCost Dot.entryCost Dot.multiplicityCost
  gcongr

theorem writeWeight_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    Runs writeWeight s
      (s[total ↦ enc (w+1) ((m k : ℤ)*sampleEntry h t k.val (Exec.number r j).val)])
      (weightWordTicks w h m k j) := by
  have run := Dot.weightAt_exact p.ports tag p.size p.sample p.slots p.src p.divisor p.saved
    k (k.isLt.trans_le hm) p.slot
  have mv := transfer_exact (X := den) (Y := total) (by decide) p.divisor p.dest p.ports.temp
    (w+1) ((m k : ℤ)*sampleEntry h t k.val (Exec.number r j).val)
  exact run.seq mv

theorem writeWeight_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE writeWeight s
      (s[total ↦ enc (w+1) ((m k : ℤ)*sampleEntry h t k.val (Exec.number r j).val)])
      (weightWordCost w h M r (List.ofFn m).sum) :=
  (writeWeight_exact p hm j tag).le (weightWordTicks_le w h m k j)

def pcTest := Flow.seq shiftMatch (.test (popCode (work 52)) writeWeight writeZero)
def pcTestCost (w h M r S : ℕ) :=
  shiftMatchCost M r + (weightWordCost w h M r S + (3*w+7) + 1)

def pcTestTicks (w h : ℕ) (m : Fin M → ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :=
  shiftMatchTicks x y j + ((if shiftedMatch x y j then weightWordTicks w h m k j else 3*(w+1)+2) + 1)

theorem pcTestTicks_le (w h : ℕ) (m : Fin M → ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :
    pcTestTicks w h m k x y j ≤ pcTestCost w h M r (List.ofFn m).sum := by
  unfold pcTestTicks pcTestCost
  refine Nat.add_le_add (shiftMatchTicks_le x y j) ?_
  have := weightWordTicks_le w h m k j
  split <;> omega

theorem pcTest_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    Runs pcTest s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))])
      (pcTestTicks w h m k x y j) := by
  unfold pcTest pcTestTicks
  refine (shiftMatch_exact p.digits j tag).seq (selectFlag_exact ?_)
  rw [pc_value,hd]
  simp only [shiftedMatch,decide_eq_true_eq]
  split
  · exact writeWeight_exact p hm j tag
  · exact writeZero_exact p

theorem pcTest_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE pcTest s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))])
      (pcTestCost w h M r (List.ofFn m).sum) :=
  (pcTest_exact p hm hd j tag).le (pcTestTicks_le w h m k x y j)

def ordinaryPC : Flow Reg :=
  .seq (borrow (work 11) (work 55) (work 63)) (.seq pcTest (repay (work 11) (work 63)))

def pcCost (w h M r S : ℕ) := r+1+(r+1) + (pcTestCost w h M r S + (r+1+(r+1)))

def pcTicks (w h : ℕ) (m : Fin M → ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :=
  let i := (Exec.number r j).val
  r+1+(i+1) + (pcTestTicks w h m k x y j + (i+1+(r+1)))

theorem pcTicks_le (w h : ℕ) (m : Fin M → ℕ) (k : Fin M)
    (x : OffsetBelow (Alphabet r) (Fintype.card (Fin M)))
    (y : OffsetLE (Alphabet r) (Fintype.card (Fin M))) (j : Alphabet r) :
    pcTicks w h m k x y j ≤ pcCost w h M r (List.ofFn m).sum := by
  have := pcTestTicks_le w h m k x y j
  have bound := (Exec.number r j).isLt
  simp only [pcTicks,pcCost]
  omega

theorem ordinaryPC_exact (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (tag : s (work 55) = []) (spare : s (work 63) = [])
    (j : Alphabet r) :
    Runs ordinaryPC (s[work 55 ↦ unary (Exec.number r j).val])
      (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))])
      (pcTicks w h m k x y j) := by
  let i := (Exec.number r j).val
  let word := enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))
  have take := borrow_exact (X := work 11) (Y := work 55) (T := work 63)
    (by decide) count tag spare i
  have run := pcTest_exact (p.indexed r i) hm hd j rfl
  have back := repay_exact (X := work 11) (T := work 63) (s := s[total ↦ word])
    (x := r) (by decide) count spare i
  have eq : (borrowed s (work 11) (work 63) r i)[total ↦ word] =
      borrowed (s[total ↦ word]) (work 11) (work 63) r i := by
    funext q
    cases q <;> first | rfl | simp [borrowed,Function.update_apply]
  exact take.seq ((run.congr eq rfl).seq back)

theorem ordinaryPC_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (tag : s (work 55) = []) (spare : s (work 63) = [])
    (j : Alphabet r) :
    RunsLE ordinaryPC (s[work 55 ↦ unary (Exec.number r j).val])
      (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))])
      (pcCost w h M r (List.ofFn m).sum) :=
  (ordinaryPC_exact p hm hd count tag spare j).le (pcTicks_le w h m k x y j)

end HasseCounting.Stack.SampleSweep.SystemTables
