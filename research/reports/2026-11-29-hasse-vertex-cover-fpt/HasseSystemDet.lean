import HasseSystemTables

/-! Run the same determinant code twice, retaining the first answer.
The two tables share only their order, word width and scratch stacks. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def wire (replaced : Bool) : Det.Reg → Reg
  | .size => work 40
  | .tab => if replaced then work 42 else work 41
  | .wid => pw
  | .acc => if replaced then save else den
  | .D => work 43
  | .E => work 44
  | .B => work 45
  | .T => work 46
  | .F => work 47
  | .P => work 48
  | .P' => work 49
  | .X => work 50
  | .Y => work 51
  | .X' => work 52
  | .Y' => work 53
  | .R => work 54
  | .Bad => work 55
  | .X'' => work 56
  | .Y'' => work 57
  | .Bad' => work 58
  | .base => work 59
  | .W' => work 60
  | .prod => work 61
  | .idx => work 62
  | .cnt => work 63
  | .buf => work 64
  | .tmp => work 65
  | .lhs => work 66
  | .rhs => work 67
  | .out => work 68
  | .factor => work 69
  | .saved => work 70
  | .result => work 71
  | .quo => work 72

theorem wire_injective (side : Bool) : Function.Injective (wire side) := by
  let back : Reg → Det.Reg
    | .pw => .wid
    | .save | .den => .acc
    | .work i => match i.val with
      | 40 => .size
      | 41 | 42 => .tab
      | 43 => .D
      | 44 => .E
      | 45 => .B
      | 46 => .T
      | 47 => .F
      | 48 => .P
      | 49 => .P'
      | 50 => .X
      | 51 => .Y
      | 52 => .X'
      | 53 => .Y'
      | 54 => .R
      | 55 => .Bad
      | 56 => .X''
      | 57 => .Y''
      | 58 => .Bad'
      | 59 => .base
      | 60 => .W'
      | 61 => .prod
      | 62 => .idx
      | 63 => .cnt
      | 64 => .buf
      | 65 => .tmp
      | 66 => .lhs
      | 67 => .rhs
      | 68 => .out
      | 69 => .factor
      | 70 => .saved
      | 71 => .result
      | 72 => .quo
      | _ => .D
    | _ => .D
  apply Function.LeftInverse.injective (g := back)
  intro x
  cases x <;> cases side <;> rfl

def High (s : Store Reg) (k : ℕ) : Prop :=
  ∀ i : Fin 512, k ≤ i.val → s (work i) = []

variable {n w : ℕ} {s : Store Reg}

theorem single_exact (side : Bool) (A : Entries) (hn : 0 < n)
    (order : s (work 40) = unary n) (width : s pw = unary (w+1))
    (table : s (wire side .tab) = (Det.records n w A).flatten)
    (acc : s (wire side .acc) = []) (high : High s 43) :
    Runs (Det.detFlow (wire side)) s
      (s[wire side .acc ↦ enc (w+1) (determinant n A)]) (Det.detTicks n w) := by
  have clean : ∀ i, i ∉ [Det.Reg.size,.wid,.tab] → s (wire side i) = [] := by
    intro i hi
    cases i <;> first
      | exact acc
      | exact False.elim (hi (by decide))
      | exact high _ (by decide)
  apply Det.detFlow_exact (wire_injective side) hn (A := A)
  · exact ⟨order,width,table,fun i hi => clean i (by
      intro bad
      apply hi
      simp only [List.mem_cons,List.not_mem_nil] at bad ⊢
      tauto)⟩
  · intro i hi
    apply clean
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem single_runs (side : Bool) (A : Entries) (hn : 0 < n)
    (order : s (work 40) = unary n) (width : s pw = unary (w+1))
    (table : s (wire side .tab) = (Det.records n w A).flatten)
    (acc : s (wire side .acc) = []) (high : High s 43) :
    RunsLE (Det.detFlow (wire side)) s
      (s[wire side .acc ↦ enc (w+1) (determinant n A)]) (Det.detCost n w) :=
  (single_exact side A hn order width table acc high).le
    (Det.detTicks_le w hn)

def both : Flow Reg := .seq (Det.detFlow (wire false)) (Det.detFlow (wire true))

theorem both_exact (A B : Entries) (hn : 0 < n) (width : s pw = unary (w+1))
    (hden : s den = []) (hsave : s save = []) (high : High s 40) :
    Runs both (prepared s n w A B)
      ((prepared s n w A B)[den ↦ enc (w+1) (determinant n A)][save ↦ enc (w+1) (determinant n B)])
      (Det.detTicks n w + Det.detTicks n w) := by
  let v := prepared s n w A B
  have hi : High v 43 := by
    intro i lo
    have a : i ≠ 40 := by omega
    have b : i ≠ 41 := by omega
    have c : i ≠ 42 := by omega
    simp [v,prepared,a,b,c,high i (by omega)]
  have h1 := single_exact (s := v) false A hn rfl width rfl hden hi
  let u := v[den ↦ enc (w+1) (determinant n A)]
  have h2 := single_exact (s := u) true B hn rfl width rfl hsave (fun i lo => hi i lo)
  exact h1.seq h2

theorem both_runs (A B : Entries) (hn : 0 < n) (width : s pw = unary (w+1))
    (hden : s den = []) (hsave : s save = []) (high : High s 40) :
    RunsLE both (prepared s n w A B)
      ((prepared s n w A B)[den ↦ enc (w+1) (determinant n A)][save ↦ enc (w+1) (determinant n B)])
      (Det.detCost n w + Det.detCost n w) :=
  (both_exact A B hn width hden hsave high).le
    (Nat.add_le_add (Det.detTicks_le w hn) (Det.detTicks_le w hn))

def clearTables : Flow Reg :=
  .seq (dropAll (work 42)) (.seq (dropAll (work 41)) (dropAll (work 40)))

def clearCost (n w : ℕ) :=
  n*n*(w+1)+1 + (n*n*(w+1)+1 + (n+1))

theorem clearTables_runs (A B : Entries) (n w : ℕ) (x y : ℤ) (high : High s 40) :
    Runs clearTables ((prepared s n w A B)[den ↦ enc (w+1) x][save ↦ enc (w+1) y])
      (s[den ↦ enc (w+1) x][save ↦ enc (w+1) y]) (clearCost n w) := by
  let v := (prepared s n w A B)[den ↦ enc (w+1) x][save ↦ enc (w+1) y]
  have r1 := dropAll_eq (A := work 42) (Det.records n w B).flatten (s := v) rfl
  have r2 := dropAll_eq (A := work 41) (Det.records n w A).flatten (s := v[work 42 ↦ List.nil]) rfl
  have r3 := dropAll_eq (A := work 40) (unary n)
    (s := v[work 42 ↦ List.nil][work 41 ↦ List.nil]) rfl
  refine (r1.seq (r2.seq r3)).congr ?_ ?_
  · funext i
    by_cases a : i = work 40
    · subst i; exact (high 40 (by decide)).symm
    by_cases b : i = work 41
    · subst i; exact (high 41 (by decide)).symm
    by_cases c : i = work 42
    · subst i; exact (high 42 (by decide)).symm
    simp [v,prepared,Function.update_apply,a,b,c]
  · rw [Minor.length_flatten_records,Minor.length_flatten_records,length_unary]
    rfl

end HasseCounting.Stack.SampleSweep.SystemTables
