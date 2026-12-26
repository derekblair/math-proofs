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

theorem writeZero_runs (p : CoeffFrame s w h t m k x y) :
    RunsLE writeZero s (s[total ↦ enc (w+1) 0]) (3*w+7) := by
  have run := zeroWord_runs (W := pw) (W' := tmp) (A := total)
    (by decide) (w+1) p.ports.width p.ports.temp
  rw [p.dest,List.append_nil,← enc_zero] at run
  exact run.le (by omega)

theorem writeOne_runs (p : CoeffFrame s w h t m k x y) :
    RunsLE writeOne s (s[total ↦ enc (w+1) 1]) (3*w+7) :=
  (oneWord_runs (W := pw) (W' := tmp) (A := total)
    (by decide) w p.ports.width p.ports.temp p.dest).le le_rfl

def negCost (w h M r : ℕ) := Dot.entryCost w h M r + (6*(w+1)+6)

theorem writeNeg_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE writeNeg s (s[total ↦ enc (w+1) (-sampleEntry h t k.val (Exec.number r j).val)])
      (negCost w h M r) := by
  have run := Dot.entry_runs p.ports tag p.slot p.size p.sample (k.isLt.trans_le hm)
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
  have ha := Layout.acceptCost_mono w h k.isLt.le (Exec.number r j).isLt.le
  have hb := Layout.powCost_mono w k.isLt.le (Exec.number r j).isLt.le
  exact (run.seq (neg.le le_rfl)).mono (by unfold negCost Dot.entryCost; gcongr)

def weightWordCost (w h M r S : ℕ) := Dot.weightCost w h M r S + (2*(w+1)+2)

theorem writeWeight_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE writeWeight s
      (s[total ↦ enc (w+1) ((m k : ℤ)*sampleEntry h t k.val (Exec.number r j).val)])
      (weightWordCost w h M r (List.ofFn m).sum) := by
  have run := Dot.weightAt_runs p.ports tag p.size p.sample p.slots p.src p.divisor p.saved
    k (k.isLt.trans_le hm) p.slot
  have mv := transfer_runs (X := den) (Y := total) (by decide) p.divisor p.dest p.ports.temp
    (w+1) ((m k : ℤ)*sampleEntry h t k.val (Exec.number r j).val)
  have ha := Layout.acceptCost_mono w h k.isLt.le (Exec.number r j).isLt.le
  have hb := Layout.powCost_mono w k.isLt.le (Exec.number r j).isLt.le
  have hk := k.isLt.le
  exact (run.seq mv).mono (by
    unfold weightWordCost Dot.weightCost Dot.entryCost Dot.multiplicityCost
    gcongr)

def pcTest := Flow.seq shiftMatch (.test (popCode (work 52)) writeWeight writeZero)
def pcTestCost (w h M r S : ℕ) :=
  shiftMatchCost M r + (weightWordCost w h M r S + (3*w+7) + 1)

theorem pcTest_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (j : Alphabet r) (tag : s (work 11) = unary (Exec.number r j).val) :
    RunsLE pcTest s (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))])
      (pcTestCost w h M r (List.ofFn m).sum) := by
  unfold pcTest pcTestCost
  refine (shiftMatch_runs p.digits j tag).seq (selectFlag ?_)
  rw [pc_value,hd]
  simp only [shiftedMatch,decide_eq_true_eq]
  split
  · exact (writeWeight_runs p hm j tag).mono (Nat.le_add_right _ _)
  · exact (writeZero_runs p).mono (Nat.le_add_left _ _)

def ordinaryPC : Flow Reg :=
  .seq (borrow (work 11) (work 55) (work 63)) (.seq pcTest (repay (work 11) (work 63)))

def pcCost (w h M r S : ℕ) := r+1+(r+1) + (pcTestCost w h M r S + (r+1+(r+1)))

theorem ordinaryPC_runs (p : CoeffFrame s w h t m k x y) (hm : M ≤ 2*h+2)
    (hd : ∀ k j, d k j = sampleEntry h t k.val (Exec.number r j).val)
    (count : s (work 11) = unary r) (tag : s (work 55) = []) (spare : s (work 63) = [])
    (j : Alphabet r) :
    RunsLE ordinaryPC (s[work 55 ↦ unary (Exec.number r j).val])
      (s[total ↦ enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))])
      (pcCost w h M r (List.ofFn m).sum) := by
  let i := (Exec.number r j).val
  let word := enc (w+1) (FrameSolve.entry d m (k,y) (.inr (j,x)))
  have take := borrow_runs (X := work 11) (Y := work 55) (T := work 63)
    (by decide) count tag spare i
  have run := pcTest_runs (p.indexed r i) hm hd j rfl
  have back := repay_runs (X := work 11) (T := work 63) (s := s[total ↦ word])
    (x := r) (by decide) count spare i
  have eq : (borrowed s (work 11) (work 63) r i)[total ↦ word] =
      borrowed (s[total ↦ word]) (work 11) (work 63) r i := by
    funext q
    cases q <;> first | rfl | simp [borrowed,Function.update_apply]
  have le : i ≤ r := (Exec.number r j).isLt.le
  exact (take.seq ((run.congr rfl eq le_rfl).seq back)).mono (by unfold pcCost; omega)

end HasseCounting.Stack.SampleSweep.SystemTables
