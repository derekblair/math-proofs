import HasseUnitTargets
import HasseFlowReplay
import HasseTableClock

/-! A positive frame, from the filled initial bank to the answer word.
At each visited cell observe only the table producer. Use the written
records to price both determinants and the division. The dot product uses the
slot vector, column index, core size and width. No local runs remain
on a frame whose active target is one. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith HasseVertexCoverFPT CoMoMRecursiveEvaluator CoMoMActualStep
  CoMoMSquareSystem CoMoMContraction
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

namespace FinishClock

/-- Include every suspended stack. No assumption about the assembler's
support or the contents of the older banks enters the clock. -/
def registers : List Reg :=
  [.a,.b,.c,.d,.e,.f,.g,.pw,.base,.point,.save,.one,.z,.tmp,.aux,.total,
   .source,.idx,.den,.tab,.samples,.mask,.grid,.size,.core,.counts] ++
  (List.finRange 512).map Reg.work

def snapshot (s : Store Reg) : Replay.Cells Reg := registers.map fun i => (i,s i)

theorem snapshot_eq (s : Store Reg) : Replay.store (snapshot s) = s := by
  funext i
  have read (xs : List Reg) (hi : i ∈ xs) :
      Replay.store (xs.map fun j => (j,s j)) i = s i := by
    induction xs with
    | nil => simp at hi
    | cons j xs ih =>
      by_cases e : i = j
      · subst j
        simp [Replay.store]
      · rw [List.map_cons,Replay.store,ite_eq_right e]
        exact ih ((List.mem_cons.mp hi).resolve_left e)
  apply read registers
  unfold registers
  cases i with
  | work j => exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
  | _ => apply List.mem_append_left; decide

/-- The private halt is excluded. On success also charge a function
of the output, used for the following signed quotient. -/
def observe (flow : Flow Reg) (limit : ℕ) (after : Store Reg → ℕ) (s : Store Reg) :=
  match Replay.flowTrial flow (snapshot s) limit with
  | none => limit+1
  | some (n,u) => n + after u

theorem observe_eq {flow : Flow Reg} {limit n : ℕ} {s t : Store Reg}
    (run : Runs flow s t n) (le : n ≤ limit) (after : Store Reg → ℕ) :
    observe flow limit after s = n + after t := by
  have eq := Replay.flowTrial_cutoff run (snapshot_eq s) limit
  rw [ite_eq_left le] at eq
  simp only [observe,eq]

variable {M r w R B n u : ℕ} {D : Fin M → Alphabet (r+1) → ℚ}
  {m : Fin M → ℕ} {p : Alphabet (r+1) →₀ ℤ} {s : Store Reg}

/-- The partial output bank and both loop counters come from the
actual position within the sweep. -/
def cellTimes (assemble : Flow Reg) (limit w : ℕ) (v : Store Reg)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) : CellTicks M :=
  fun i t j k => observe assemble limit (SystemTables.afterTables w i)
    (visitCell (atLevel v (w+1) F i t) (w+1) (F (i+1)) j k)

def ticks (assemble : Flow Reg) (d limit w l : ℕ) (v : Store Reg)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) :=
  prepareLevelTicks w l +
    (levelTicks r (w+1) (cellTimes assemble limit w v F) 0 l +
      (d + (7*w+13) +
        (finishCellTicks w false false + releaseTicks M r (w+1) l)))

theorem ticks_zero (assemble : Flow Reg) (d limit w : ℕ) (v : Store Reg)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) :
    ticks assemble d limit w 0 v F =
      d + (32*w+66 + finishCellTicks w false false + releaseTicks M r (w+1) 0) := by
  unfold ticks prepareLevelTicks countLevelTicks
  rw [levelTicks]
  omega

theorem exact_run (h : Ready R B n (r+1) D m p) (hk : Fintype.card (Fin M) ≤ B)
    (room : SampleWidth R B n w u) (layout : BankFrame w m (⇑p) s) (free : LevelFree s)
    (l : ℕ) (hp : p (active (Alphabet r)) = ↑(l+1 : ℕ))
    (coeff : Fin M → Alphabet r → ℤ) (zeta : Fin M → ℤ)
    (hd : ∀ k j, D k (.inl j) = coeff k j) (hz : ∀ k, D k (active (Alphabet r)) = zeta k)
    {assemble dot : Flow Reg} {d limit : ℕ}
    (hi : SystemTables.High s 40)
    (cells : SystemTables.Assembly assemble limit w l D m p s coeff zeta)
    (last : ExactDot dot d w l D m p s zeta) :
    let v := scalarStore s m D p w
    let F := levelCell D m (subTarget (⇑p))
    Runs (finishLevels prepareLevels (.seq (.seq assemble SystemTables.finish) finishCell)
        (closeLevel (.seq dot (copyActive b))))
      (filled v m (inactiveD D) (subTarget (⇑p)) w ((M+1)^r))
      (answerWord (down s w p) w (Exec.point (r+1) D m p).num)
      (ticks assemble d limit w l v F) := by
  intro v F
  have shape : BankFrame w m (subTarget (⇑p)) v := layout.afterScalar D
  obtain ⟨empty,counter,spare,left,done⟩ := free
  have emit : EmitReady v M (w+1) :=
    ⟨shape.sweep.bound,counter,spare,shape.call.width,shape.call.temp,
      shape.call.scratch,shape.call.result⟩
  have hl := h.limit (active (Alphabet r))
  rw [hp,Int.toNat_natCast] at hl
  have hw : bitBudget R B n + n ≤ w := (Nat.le_add_right _ _).trans room.room
  let start := filled v m (inactiveD D) (subTarget (⇑p)) w ((M+1)^r)
  have top : start (work 20) = enc (w+1) (↑(l+1:ℕ)) ++ s (work 20) := by
    rw [← hp] <;> rfl
  have small : (l:ℤ) < 2^w := by
    have e := (layout.range (active (Alphabet r))).2
    omega
  have pre := prepareLevels_exact (s := start) l _ top small shape.call.width
    (shape.fill (inactiveD D) ((M+1)^r)).cellScratch shape.call.scratch
    (congrFun shape.clean one).symm left done
  have init : atLevel v (w+1) F 0 l = start[work 36 ↦ unary l][work 37 ↦ []] := by
    unfold F start
    rw [atLevel,levelBits_zero,filled,unary_zero]
  rw [← init] at pre
  have levels := levelLoop_exact (ticks := cellTimes assemble limit w v F)
    (kernel := .seq (.seq assemble SystemTables.finish) finishCell) F shape.sweep emit empty 0 l (by
      intro i t _ hit j hj ok k
      rw [Nat.zero_add] at hit
      let idx : Unknown (Alphabet r) (Fin M) := (k,⟨roundOffset M r j,by simpa using ok⟩)
      let z := visitCell (atLevel v (w+1) F i t) (w+1) (F (i+1)) j k
      obtain ⟨N,rows,cols,A,B',valid,c,le,run⟩ := cells i t hit j hj ok k
      have pos : 0 < N := (Nat.zero_le _).trans_lt (cols.symm idx).isLt
      have scratch : SystemTables.Scratch z w i := SystemTables.visit_scratch D layout hi F i t j k
      have operands := valid.operands z (w+1)
      have done := (SystemTables.finish_exact scratch pos A B').congr operands rfl
      obtain ⟨div,_⟩ := orderedDivide_exact (cols.symm.trans rows) room h hk i (by omega)
        idx coeff zeta hd hz z (shape.cellScratch.visit _ F i t j k)
      refine ((run.seq done).seq div).congr rfl ?_
      rw [cellTimes,observe_eq run le,SystemTables.afterTables_prepared scratch pos,operands,
        Nat.add_assoc])
  rw [Nat.zero_add] at levels
  let x := fun q : Unknown (Alphabet r) (Fin M) => F l q.2.val q.1
  let num := FrameSolve.dot m zeta x ⟨0,by simp [deg]⟩
  let z := (atLevel v (w+1) F l 0)[a ↦ enc (w+1) num]
  have activeTop : z (work 20) = enc (w+1) (l+1 : ℤ) ++ s (work 20) := by
    change enc (w+1) (p (active (Alphabet r))) ++ s (work 20) = _
    rw [hp,Nat.cast_add,Nat.cast_one]
  have load := copyActive_runs (s := z) (X := b) (.inr rfl) (l+1) _ activeTop
    layout.call.width layout.call.temp layout.call.scratch layout.cellScratch.right
  unfold ExactDot at last
  have post := closeLevel_exact h l hp zeta hz hw layout left done
    (.seq dot (copyActive b)) (d + (7*w+13)) (Runs.seq last load)
  exact pre.seq (levels.seq post)

end FinishClock

/-- Only table production uses the simulation limit. The final dot product
has the same duration for all point and bank values. -/
def pairedFinishTicks {M r : ℕ} (limit w l h : ℕ) (m : Fin M → ℕ) (v : Store Reg)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) :=
  FinishClock.ticks (SystemTables.produce SystemTables.pairedFlow)
    (Dot.ticks w h r m) limit w l v F

theorem pairedFinish_exact (I : Input) (j : ℕ) (hj : j < Loop.rounds I)
    (hv : Loop.valid I j = true) (ho : Points.order I j ≠ List.nil)
    (t : ℕ) (ht : t ∈ Reader.retained I) (rest : List ℕ) (out : List Bool)
    {r D m P s}
    (reach : BankReach (BankSeed I j t rest out) (width I - 1) (r+1) D m P s)
    (pos : 0 < P (active (Alphabet r))) :
    let w := width I - 1
    let l := (P (active (Alphabet r))).toNat - 1
    let v := scalarStore s m D P w
    let limit := pairedRecords.tables.budget.time I
    Runs SystemTables.pairedFinish
      (filled v m (inactiveD D) (subTarget P) w
        ((HasseFixedCoreCount.bound (Points.order I j)+1)^r))
      (answerWord (down s w P) w (Exec.point (r+1) D m P).num)
      (pairedFinishTicks limit w l (s core).length m v (levelCell D m (subTarget P))) := by
  let h := (Exec.core I).length
  have hk : Fintype.card (Slot (Points.order I j)) ≤ 4*h+2 := by
    rw [Fintype.card_fin]
    unfold HasseFixedCoreCount.bound
    rw [show (Points.order I j).length = h from Points.pick_length I j]
    omega
  have layout := reach.layout (by
    intro d A k q v start
    cases start
    exact rootBankFrame I j t rest out)
  have free := reach.free (by
    intro d A k q v start
    cases start
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩)
  have data := sampleData_of_reach I j t rest out reach
  obtain ⟨p,rfl,ready⟩ := sampleFrameReady I j t ht rest out reach
  let l := (p (active (Alphabet r))).toNat - 1
  have hp : p (active (Alphabet r)) = ↑(l+1 : ℕ) := by unfold l; omega
  let d := fun (k : Slot (Points.order I j)) (i : Alphabet r) =>
    sampleEntry h t k.val (Exec.number r i).val
  let z := fun (k : Slot (Points.order I j)) => sampleEntry h t k.val r
  have hd : ∀ k i, D k (.inl i) = d k i := fun k i => data.columns k (.inl i)
  have hz : ∀ k, D k (active (Alphabet r)) = z k := fun k => data.columns k (active (Alphabet r))
  have cells := pairedRecords.tables.run I j hj hv ho t ht rest out
    r D m _ s reach l hp d z hd hz
  have hm : HasseFixedCoreCount.bound (Points.order I j) ≤ 2*h+2 := by
    unfold HasseFixedCoreCount.bound
    exact le_of_eq (by rw [show (Points.order I j).length = h from Points.pick_length I j])
  have last := dotNumerator_exact layout data hm l z hz
  rw [data.coreSize,length_unary]
  exact FinishClock.exact_run ready hk (sampleWidth_ok h I.n) layout free l hp d z hd hz
    (SystemTables.high_of_reach I j t rest out reach) cells last

end HasseCounting.Stack.SampleSweep
