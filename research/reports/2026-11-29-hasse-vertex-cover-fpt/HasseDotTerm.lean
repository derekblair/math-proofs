import HasseDotRead

/-! One descending slot iteration. The sample and the bank remain
read-only, and the running sum is the only output of the iteration. -/
namespace HasseCounting.Stack.SampleSweep.Dot
open Reg Arith Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {M w h t p : ℕ} {m : Fin M → ℕ} {x : Fin M → ℤ} {s : Store Reg}

structure Inputs (s : Store Reg) (w h t p : ℕ) (m : Fin M → ℕ) (x : Fin M → ℤ) : Prop where
  ports : Workspace s w
  column : s (work 11) = unary p
  coreSize : s core = unary h
  pointWord : s z = enc (w+1) t
  slots : s (work 4) = ulist (List.ofFn m)
  bank : ∃ tail, s (work 25) = cellWords (w+1) (List.ofFn x ++ tail)
  src : s source = []
  divisor : s den = []
  saved : s save = []

def weight : Flow Reg :=
  .seq entry (.seq multiplicity (mulInto alu source save den tmp))

def productCost (W : ℕ) := 6*W+6+mulCost W

def weightCost (w h q p S : ℕ) :=
  entryCost w h q p + (multiplicityCost w q S + productCost (w+1))

def weightTicks (w h p : ℕ) (m : Fin M → ℕ) (k : Fin M) :=
  entryTicks w h k.val p + (multiplicityTicks w m k + productCost (w+1))

theorem weightTicks_le (w h p : ℕ) (m : Fin M → ℕ) (k : Fin M) :
    weightTicks w h p m k ≤ weightCost w h k.val p (List.ofFn m).sum :=
  Nat.add_le_add (entryTicks_le w h k.val p) (Nat.add_le_add (multiplicityTicks_le w m k) le_rfl)

theorem weightAt_exact (ports : Workspace s w) (column : s (work 11) = unary p)
    (coreSize : s core = unary h) (pointWord : s z = enc (w+1) t)
    (slots : s (work 4) = ulist (List.ofFn m)) (src : s source = [])
    (divisor : s den = []) (saved : s save = []) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) :
    Runs weight s (s[den ↦ enc (w+1) ((m k : ℤ) * sampleEntry h t k.val p)])
      (weightTicks w h p m k) := by
  let y := sampleEntry h t k.val p
  have r1 := entry_exact ports column hq coreSize pointWord lt src divisor saved
  let v := s[save ↦ enc (w+1) y]
  have v0 : Workspace v w := ports.update (k := save) (by simp) _
  have r2 := multiplicity_exact m k v0 slots hq divisor src
  let a0 := v[source ↦ enc (w+1) (m k)]
  have a1 : Workspace a0 w := v0.update (k := source) (by simp) _
  have r3 := mulInto_runs alu (A := source) (B := save) (C := den) (T := tmp)
    (by decide) (w+1) (m k) y (s := a0) rfl rfl a1.clear a1.temp
  rw [show a0 den = [] from divisor,List.append_nil] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  funext i
  cases i <;> first | rfl | exact src.symm | exact saved.symm

theorem weightAt_runs (ports : Workspace s w) (column : s (work 11) = unary p)
    (coreSize : s core = unary h) (pointWord : s z = enc (w+1) t)
    (slots : s (work 4) = ulist (List.ofFn m)) (src : s source = [])
    (divisor : s den = []) (saved : s save = []) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) :
    RunsLE weight s (s[den ↦ enc (w+1) ((m k : ℤ) * sampleEntry h t k.val p)])
      (weightCost w h k.val p (List.ofFn m).sum) := by
  exact (weightAt_exact ports column coreSize pointWord slots src divisor saved k lt hq).le
    (weightTicks_le w h p m k)

theorem weight_exact (u : Inputs s w h t p m x) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) :
    Runs weight s (s[den ↦ enc (w+1) ((m k : ℤ) * sampleEntry h t k.val p)])
      (weightTicks w h p m k) := by
  exact weightAt_exact u.ports u.column u.coreSize u.pointWord u.slots u.src u.divisor u.saved k lt hq

theorem weight_runs (u : Inputs s w h t p m x) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) :
    RunsLE weight s (s[den ↦ enc (w+1) ((m k : ℤ) * sampleEntry h t k.val p)])
      (weightCost w h k.val p (List.ofFn m).sum) := by
  exact (weight_exact u k lt hq).le (weightTicks_le w h p m k)

def term : Flow Reg :=
  .seq weight (.seq readOrigin (mulInto alu den source save tmp))

def termCost (w h q p S : ℕ) :=
  weightCost w h q p S + (originCost w q + productCost (w+1))

def termTicks (w h p : ℕ) (m : Fin M → ℕ) (k : Fin M) :=
  weightTicks w h p m k + (originCost w k.val + productCost (w+1))

theorem termTicks_le (w h p : ℕ) (m : Fin M → ℕ) (k : Fin M) :
    termTicks w h p m k ≤ termCost w h k.val p (List.ofFn m).sum :=
  Nat.add_le_add (weightTicks_le w h p m k) le_rfl

theorem term_exact (u : Inputs s w h t p m x) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) :
    Runs term s (s[save ↦ enc (w+1) ((m k : ℤ) * sampleEntry h t k.val p * x k)])
      (termTicks w h p m k) := by
  let y := (m k : ℤ) * sampleEntry h t k.val p
  have r1 := weight_exact u k lt hq
  let v := s[den ↦ enc (w+1) y]
  have v0 : Workspace v w := u.ports.update (k := den) (by simp) _
  obtain ⟨tail,bank⟩ := u.bank
  have r2 := readOrigin_runs x k tail v0 bank hq u.src
  let a0 := v[source ↦ enc (w+1) (x k)]
  have a1 : Workspace a0 w := v0.update (k := source) (by simp) _
  have r3 := mulInto_runs alu (A := den) (B := source) (C := save) (T := tmp)
    (by decide) (w+1) y (x k) (s := a0) rfl rfl a1.clear a1.temp
  rw [show a0 save = [] from u.saved,List.append_nil] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  funext i
  cases i <;> first | rfl | exact u.src.symm | exact u.divisor.symm

theorem term_runs (u : Inputs s w h t p m x) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) :
    RunsLE term s (s[save ↦ enc (w+1) ((m k : ℤ) * sampleEntry h t k.val p * x k)])
      (termCost w h k.val p (List.ofFn m).sum) := by
  exact (term_exact u k lt hq).le (termTicks_le w h p m k)

def step : Flow Reg :=
  .seq term (.seq (addInto alu total save source tmp) (moveWord source total tmp))

def stepCost (w h q p S : ℕ) :=
  termCost w h q p S + (8*(w+1)+8 + (2*(w+1)+2))

def stepTicks (w h p : ℕ) (m : Fin M → ℕ) (k : Fin M) :=
  termTicks w h p m k + (8*(w+1)+8 + (2*(w+1)+2))

theorem stepTicks_le (w h p : ℕ) (m : Fin M → ℕ) (k : Fin M) :
    stepTicks w h p m k ≤ stepCost w h k.val p (List.ofFn m).sum :=
  Nat.add_le_add (termTicks_le w h p m k) le_rfl

theorem step_exact (u : Inputs s w h t p m x) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) (acc : ℤ) (ha : s total = enc (w+1) acc) :
    Runs step s (s[total ↦ enc (w+1) (acc + (m k : ℤ) * sampleEntry h t k.val p * x k)])
      (stepTicks w h p m k) := by
  let y := (m k : ℤ) * sampleEntry h t k.val p * x k
  have r1 := term_exact u k lt hq
  let v := s[save ↦ enc (w+1) y]
  have v0 : Workspace v w := u.ports.update (k := save) (by simp) _
  have r2 := addInto_runs alu (A := total) (B := save) (C := source) (T := tmp)
    (by decide) (w+1) acc y (s := v) ha rfl v0.clear v0.temp
  rw [show v source = [] from u.src,List.append_nil] at r2
  let a0 := v[total ↦ List.nil][save ↦ List.nil][source ↦ enc (w+1) (acc+y)]
  have r3 := moveWord_runs (A := source) (B := total) (T := tmp)
    (by decide) (enc (w+1) (acc+y)) (s := a0) rfl u.ports.temp
  rw [show a0 total = [] from rfl,List.append_nil,enc_length] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  funext i
  cases i <;> first | rfl | exact u.src.symm | exact u.saved.symm

theorem step_runs (u : Inputs s w h t p m x) (k : Fin M) (lt : k.val < 2*h+2)
    (hq : s (work 10) = unary k.val) (acc : ℤ) (ha : s total = enc (w+1) acc) :
    RunsLE step s (s[total ↦ enc (w+1) (acc + (m k : ℤ) * sampleEntry h t k.val p * x k)])
      (stepCost w h k.val p (List.ofFn m).sum) := by
  exact (step_exact u k lt hq acc ha).le (stepTicks_le w h p m k)

theorem stepCost_mono (w h p S : ℕ) {q M : ℕ} (le : q ≤ M) :
    stepCost w h q p S ≤ stepCost w h M p S := by
  have h1 := Layout.acceptCost_mono w h le (le_refl p)
  have h2 := Layout.powCost_mono w le (le_refl p)
  unfold stepCost termCost weightCost entryCost multiplicityCost originCost Records.readCost
  gcongr

end HasseCounting.Stack.SampleSweep.Dot
