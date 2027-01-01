import HasseDispatchSweep

/-! A placed mask reader, reversal, and sweep supply the caller of
the signed routine. The initial condition is the state *before*
reading the mask. No intermediate sample files or clocks are given. -/
namespace HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
open Arith Reg Odometer
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def stage (q : Flow Reg) := fromMask (branch q)

def localSite (q : Flow Reg) : Site (asRoutine (stage q)).prog (stage q) where
  addr := Sum.inl
  next := .inr ()
  read
    | .inl x => some x
    | .inr _ => none
  read_eq := by intro i x; cases i <;> simp
  placed := fun _ => rfl

def loopSite (q : Flow Reg) : Site (asRoutine (stage q)).prog (sweep (branch q)) :=
  (localSite q).right.right.left

def maskInput (xs : List ℕ) (w : ℕ) := masked (context xs) (w+1) 49 (fun _ => true)

theorem reader (q : Flow Reg) (xs : List ℕ) (w : ℕ) :
    Trace (asRoutine (stage q)).prog (some (localSite q).beginAt) (maskInput xs w)
      (some (loopSite q).beginAt) (before xs w 0) 5441 := by
  let ts := Reader.kept (fun _ => true) 49
  let v := maskInput xs w
  have scan := Reader.reader_exact (Mask := mask) (G := grid) (F := save) (P := source)
    (C := idx) (T := aux) (by decide) (fun _ => true) 49 v rfl rfl rfl rfl
  rw [show v source = [] from rfl,show v idx = [] from rfl,List.append_nil,List.append_nil] at scan
  let r := SampleSweep.input (context xs) (w+1) ts
  have read : Runs (Reader.reader mask grid save source idx aux) v r 2794 := by
    refine scan.congr ?_ (by decide +kernel)
    funext x
    cases x <;> rfl
  have move := transferAll_runs (A := source) (B := samples) (T := tmp)
    (by decide) (by decide) (by decide) ts (s := r) rfl rfl
  have rev : Runs (transferAll source samples tmp) r (before xs w 0) 2647 := by
    refine move.congr ?_ (by dsimp only [ts]; decide +kernel)
    rw [show r samples = [] from rfl,List.append_nil]
    funext x
    cases x <;> rfl
  exact (read.trace (localSite q).left.placed).append (rev.trace (localSite q).right.left.placed)

variable {K L : Type} {P : Program K L} {q : Flow Reg}
  {σ : Rename Reg K} {ι : (stage q).Lbl → L} {ε : Unit → L}

/-- Composition with the caller's register placement. -/
def routing (σ : Rename Reg K) : Rename Routines.Alu K where
  map x := σ.map (wires.map x)
  inv x := (σ.inv x).bind wires.inv
  inv_map x := by rw [σ.inv_map,Option.bind_some,wires.inv_map]
  map_inv := by
    intro y x h
    cases e : σ.inv y with
    | none => simp [e] at h
    | some reg =>
      rw [e,Option.bind_some] at h
      rw [wires.map_inv h,σ.map_inv e]

theorem embed (σ : Rename Reg K) (B : Store K) (r : Store Reg) (v : Store Routines.Alu) :
    σ.embed B (wires.embed r v) = (routing σ).embed (σ.embed B r) v := by
  funext x
  simp only [Rename.embed,routing]
  cases σ.inv x <;> rfl

private theorem combine {S T J : Type} (c : Code Routines.Alu S) (f : S → T) (g : T → J)
    (σ : Rename Reg K) :
    ((c.mount wires.map id).mount (fun x => x) f).mount σ.map g =
      c.mount (routing σ).map (g ∘ f) := by
  induction c with
  | jump | halt => rfl
  | put k b c ih => exact congrArg (Code.put (σ.map (wires.map k)) b) ih
  | take k h ih => exact congrArg (Code.take (σ.map (wires.map k))) (funext ih)

def addressOf (ι : (stage q).Lbl → L) (ε : Unit → L) (x : Routines.DivPhase) :=
  Sum.elim ι ε ((division (loopSite q)).addr (.inl x))

def exitOf (ι : (stage q).Lbl → L) (ε : Unit → L) (_ : Unit) :=
  Sum.elim ι ε (division (loopSite q)).next

theorem mounted (site : Mounted P σ (asRoutine (stage q)) ι ε) :
    Mounted P (routing σ) Routines.divPass (addressOf (q := q) ι ε) (exitOf (q := q) ι ε) := by
  intro x
  let d := division (loopSite q)
  let f := Sum.elim (fun y => d.addr (.inl y)) (fun _ : Unit => d.next)
  have equal : (Sum.elim ι ε) ∘ f = Sum.elim (addressOf (q := q) ι ε) (exitOf (q := q) ι ε) := by
    funext a
    cases a <;> rfl
  refine Eq.trans ?_ ((combine (Routines.divPass x) f (Sum.elim ι ε) σ).trans
    (congrArg (fun g => (Routines.divPass x).mount (routing σ).map g) equal))
  exact site (.inr (.inr (.inl (.inr (.inr (.inr (.inl (.inr (.inl (.inr (.inl (.inl x))))))))))))

variable [DecidableEq K]

def caller (site : Mounted P σ (asRoutine (stage q)) ι ε)
    (xs : List ℕ) (w : ℕ) (B : Store K) {initial : Option L} {s : Store K}
    (arrivalTrace : Trace P initial s (some (Sum.elim ι ε (localSite q).beginAt))
      (σ.embed B (maskInput xs w)) 10774805354764982) :
    Caller P w initial s where
  wire := routing σ
  label := addressOf (q := q) ι ε
  next := exitOf (q := q) ι ε
  rest k := σ.embed B (saved xs w k)
  site := mounted site
  head := by
    have a := (reader q xs w).append (enter (loopSite q) xs w 0 (by decide))
    have b := trace_mount_aux site B a rfl
    rw [embed] at b
    rw [show sweepStart + preparation (w+1) 49 =
      preparation (w+1) 49+5441+10774805354764982 by unfold sweepStart; omega]
    exact arrivalTrace.append b
  between := by
    intro k h
    have a := (store_record (loopSite q) xs w k).append
      (enter (loopSite q) xs w (k+1) (by omega))
    have b := trace_mount_aux site B a rfl
    rw [embed,embed] at b
    rw [outside,Nat.add_comm (6*((w+1)+1)),show 48-k = 49-(k+1) by omega]
    exact b

end HasseCounting.Stack.SampleSweep.Segment.Witness.DivisionGaps.Dispatch.Sweep
