import HasseDotFrame
import HassePairs

/-! One entry of a sampled column from the unary row and column numbers.
All intermediate arithmetic is on words at the sample width. -/
namespace HasseCounting.Stack.SampleSweep.Dot
open Reg Arith Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

/-- Scratch shared by the entry, multiplicity and record readers. The
slot counter on 10 may be inside a loop. Its companion on 9 is private
to the loop, as is the running sum on total. -/
structure Workspace (s : Store Reg) (w : ℕ) : Prop where
  width : s pw = unary (w+1)
  clear : alu.Clear s
  wide : s base = []
  unit : s one = []
  temp : s tmp = []
  spare : s aux = []
  six : s (work 6) = []
  seven : s (work 7) = []
  eight : s (work 8) = []
  x : s (work 12) = []
  divisor : s (work 13) = []
  quotient : s (work 14) = []
  parity : s (work 15) = []
  count : s (work 16) = []
  half : s (work 17) = []

variable {s : Store Reg} {w h t p q : ℕ}

theorem Workspace.update (u : Workspace s w) {k : Reg}
    (hk : k = source ∨ k = den ∨ k = save ∨ k = total ∨ k = work 10 ∨ k = work 9)
    (v : List Bool) : Workspace (s[k ↦ v]) w := by
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨u.width,u.clear.upd (by decide),u.wide,u.unit,u.temp,u.spare,u.six,u.seven,
      u.eight,u.x,u.divisor,u.quotient,u.parity,u.count,u.half⟩

def accept : Flow Reg :=
  Layout.acceptEntry (work 11) (work 10) core source pw base (work 12) (work 13)
    (work 14) (work 15) (work 16) (work 17) (work 6) (work 7) (work 8) save one tmp

def powerWord : Flow Reg :=
  Layout.powEntry alu (work 11) (work 10) den pw base (work 12) (work 13) one
    (work 14) (work 15) tmp aux

def entry : Flow Reg :=
  .seq accept (.seq powerWord (.seq (mulByFlow alu z den tmp aux)
    (addInto alu source den save tmp)))

def entryCost (w h q p : ℕ) :=
  Layout.acceptCost w h q p + (Layout.powCost w q p +
    (7*(w+1)+7+mulCost (w+1) + (8*(w+1)+8)))

def entryTicks (w h q p : ℕ) :=
  Layout.acceptTicks w h q p + (Layout.powCost w q p +
    (7*(w+1)+7+mulCost (w+1) + (8*(w+1)+8)))

theorem entryTicks_le (w h q p : ℕ) : entryTicks w h q p ≤ entryCost w h q p :=
  Nat.add_le_add (Layout.acceptTicks_le w h q p) le_rfl

theorem entry_exact (u : Workspace s w) (hp : s (work 11) = unary p)
    (hq : s (work 10) = unary q) (hh : s core = unary h) (ht : s z = enc (w+1) t)
    (lt : q < 2*h+2) (hs : s source = []) (hd : s den = []) (hv : s save = []) :
    Runs entry s (s[save ↦ enc (w+1) (sampleEntry h t q p)]) (entryTicks w h q p) := by
  have r1 := Layout.acceptEntry_exact (Pc := work 11) (Qc := work 10) (H := core)
    (Out := source) (Wd := pw) (Wd' := base) (X := work 12) (D := work 13)
    (A := work 14) (Y := work 15) (N := work 16) (G := work 17) (S1 := work 6)
    (S2 := work 7) (R := work 8) (Bad := save) (Acc := one) (T := tmp)
    (by decide) w h q p lt hp hq hh u.width u.wide u.x u.divisor u.quotient u.parity
    u.count u.half u.six u.seven hv u.unit u.temp
  rw [hs,List.append_nil] at r1
  let a0 := Grid.acceptZ h q p
  let b0 := Grid.powerZ q p
  let v := s[source ↦ enc (w+1) a0]
  have v0 : Workspace v w := u.update (.inl rfl) _
  have r2 := Layout.powEntry_exact alu (Pc := work 11) (Qc := work 10) (Out := den)
    (Wd := pw) (Wd' := base) (N := work 12) (N' := work 13) (One := one)
    (X := work 14) (Acc := work 15) (T := tmp) (T' := aux) (by decide) w q p
    (s := v) hp hq v0.width v0.wide v0.x v0.divisor v0.unit v0.quotient v0.parity
    v0.temp v0.spare v0.clear
  rw [show v den = [] from hd,List.append_nil] at r2
  let y := v[den ↦ enc (w+1) b0]
  have y0 : Workspace y w := v0.update (.inr (.inl rfl)) _
  have r3 := mulByFlow_runs alu (X := z) (Acc := den) (T := tmp) (T' := aux)
    (by decide) (w+1) b0 t (s := y) ht rfl y0.clear y0.temp y0.spare
  let x := y[den ↦ enc (w+1) (b0 * t)]
  have x0 : Workspace x w := y0.update (.inr (.inl rfl)) _
  have r4 := addInto_runs alu (A := source) (B := den) (C := save) (T := tmp)
    (by decide) (w+1) a0 (b0 * t) (s := x) rfl rfl x0.clear x0.temp
  rw [show x save = [] from hv,List.append_nil] at r4
  refine (r1.seq (r2.seq (r3.seq r4))).congr ?_ rfl
  funext i
  cases i <;> first | rfl | exact hs.symm | exact hd.symm

theorem entry_runs (u : Workspace s w) (hp : s (work 11) = unary p)
    (hq : s (work 10) = unary q) (hh : s core = unary h) (ht : s z = enc (w+1) t)
    (lt : q < 2*h+2) (hs : s source = []) (hd : s den = []) (hv : s save = []) :
    RunsLE entry s (s[save ↦ enc (w+1) (sampleEntry h t q p)]) (entryCost w h q p) := by
  exact (entry_exact u hp hq hh ht lt hs hd hv).le (entryTicks_le w h q p)

end HasseCounting.Stack.SampleSweep.Dot
