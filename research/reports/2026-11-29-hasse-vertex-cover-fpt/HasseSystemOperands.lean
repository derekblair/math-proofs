import HasseSystemScratch
import HassePairs

/-! Scale the ordinary determinant by the successor level on the
machine. Only the two determinant tables and their common order are
required of the producer. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Routines
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

variable {s : Store Reg} {w l n : ℕ}

def levelWord : Flow Reg :=
  .seq (put (work 37) true) (.seq (natWordFlow alu pw base (work 37) (work 6) one source tmp aux)
    (drop (work 37)))

def levelWordCost (w l : ℕ) := 1 + ((l+1)*(9*(w+1)+10) + (l+1) + 7*w + 16 + 1)

theorem levelWordAt_runs {v : Store Reg} (level : v (work 37) = unary l)
    (width : v pw = unary (w+1)) (wide : v base = []) (spare : v (work 6) = [])
    (unit : v one = []) (src : v source = []) (clear : alu.Clear v)
    (temp : v tmp = []) (extra : v aux = []) :
    Runs levelWord v (v[source ↦ enc (w+1) (l+1 : ℤ)]) (levelWordCost w l) := by
  have r1 := put_runs (work 37) true v
  rw [show v (work 37) = unary l from level,← unary_succ] at r1
  let t := v[work 37 ↦ unary (l+1)]
  have clean : alu.Clear t :=
    clear.upd
      (A := work 37) (by decide)
  have r2 := natWordFlow_runs alu (W := pw) (W' := base) (N := work 37) (N' := work 6)
    (One := one) (C := source) (T := tmp) (T' := aux) (by decide) w (l+1) (s := t)
    width wide rfl spare unit src clean temp extra
  rw [Nat.cast_add,Nat.cast_one] at r2
  let u := t[source ↦ enc (w+1) (l+1 : ℤ)]
  have r3 := drop_runs (work 37) u
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  rw [show u (work 37) = unary (l+1) from rfl,unary_succ,List.tail_cons]
  funext i
  by_cases hi : i = work 37
  · subst i; exact level.symm
  simp [u,t,Function.update_apply,hi]

theorem levelWord_runs (h : Scratch s w l) (x y : ℤ) :
    let v := s[den ↦ enc (w+1) x][save ↦ enc (w+1) y]
    Runs levelWord v (v[source ↦ enc (w+1) (l+1 : ℤ)]) (levelWordCost w l) := by
  intro v
  exact levelWordAt_runs (v := v) h.level h.width h.wide h.spare h.unit h.src
    ((h.cell.clear.upd (A := den) (by decide)).upd (A := save) (by decide)) h.cell.temp h.temp

def position : Flow Reg :=
  .seq (mulInto alu source den total tmp)
    (.seq (moveWord total b tmp) (moveWord save a tmp))

def positionCost (w : ℕ) := 6*(w+1)+6+mulCost (w+1) + (2*(w+1)+2 + (2*(w+1)+2))

theorem position_runs (h : Scratch s w l) (x y : ℤ) :
    Runs position
      (s[den ↦ enc (w+1) x][save ↦ enc (w+1) y][source ↦ enc (w+1) (l+1 : ℤ)])
      (s[a ↦ enc (w+1) y][b ↦ enc (w+1) ((l+1 : ℤ)*x)]) (positionCost w) := by
  let v := s[den ↦ enc (w+1) x][save ↦ enc (w+1) y][source ↦ enc (w+1) (l+1 : ℤ)]
  have clean : alu.Clear v :=
    ((h.cell.clear.upd (A := den) (by decide)).upd (A := save) (by decide)).upd
      (A := source) (by decide)
  have r1 := mulInto_runs alu (A := source) (B := den) (C := total) (T := tmp)
    (by decide) (w+1) (l+1) x (s := v) rfl rfl clean h.cell.temp
  rw [show v total = [] from h.cell.dest,List.append_nil] at r1
  let p := enc (w+1) ((l+1 : ℤ)*x)
  let u := v[source ↦ List.nil][den ↦ List.nil][total ↦ p]
  have r2 := moveWord_runs (A := total) (B := b) (T := tmp) (by decide) p (s := u) rfl h.cell.temp
  rw [show u b = [] from h.cell.right,List.append_nil,show p.length = w+1 from enc_length _ _] at r2
  let q := u[total ↦ List.nil][b ↦ p]
  have r3 := moveWord_runs (A := save) (B := a) (T := tmp)
    (by decide) (enc (w+1) y) (s := q) rfl h.cell.temp
  rw [show q a = [] from h.cell.left,List.append_nil,enc_length] at r3
  refine (r1.seq (r2.seq r3)).congr ?_ rfl
  funext i
  cases i <;> first
    | rfl
    | exact h.src.symm
    | exact h.divisor.symm
    | exact h.saved.symm
    | exact h.cell.dest.symm

def finish : Flow Reg := .seq both (.seq clearTables (.seq levelWord position))

def finishCost (n w l : ℕ) :=
  Det.detCost n w + Det.detCost n w + (clearCost n w + (levelWordCost w l + positionCost w))

def finishTicks (n w l : ℕ) :=
  Det.detTicks n w + Det.detTicks n w + (clearCost n w + (levelWordCost w l + positionCost w))

theorem finish_exact (h : Scratch s w l) (hn : 0 < n) (A B : Entries) :
    Runs finish (prepared s n w A B)
      (s[a ↦ enc (w+1) (determinant n B)][b ↦ enc (w+1) ((l+1 : ℤ)*determinant n A)])
      (finishTicks n w l) := by
  let x := determinant n A
  let y := determinant n B
  have r1 := both_exact A B hn h.width h.divisor h.saved h.high
  have r2 := clearTables_runs A B n w x y h.high
  exact r1.seq (r2.seq ((levelWord_runs h x y).seq (position_runs h x y)))

theorem finish_runs (h : Scratch s w l) (hn : 0 < n) (A B : Entries) :
    RunsLE finish (prepared s n w A B)
      (s[a ↦ enc (w+1) (determinant n B)][b ↦ enc (w+1) ((l+1 : ℤ)*determinant n A)])
      (finishCost n w l) :=
  (finish_exact h hn A B).le (Nat.add_le_add
    (Nat.add_le_add (Det.detTicks_le w hn) (Det.detTicks_le w hn)) le_rfl)

end HasseCounting.Stack.SampleSweep.SystemTables
