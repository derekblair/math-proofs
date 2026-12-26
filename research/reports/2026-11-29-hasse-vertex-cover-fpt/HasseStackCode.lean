import HasseFiniteTarget

/-! A finite-control language of Boolean stack instructions.
Within one label the instruction tree is finite. Its translation
performs exactly one Mathlib TM2 transition per label, including
the final transition to the halted configuration. -/
namespace HasseCounting.Stack
open Turing StateTransition

abbrev Store (K : Type) := K → List Bool

inductive Code (K L : Type)
  | jump (next : L)
  | halt
  | put (k : K) (b : Bool) (next : Code K L)
  | take (k : K) (next : Option Bool → Code K L)

variable {K L : Type} [DecidableEq K]

def execute : Code K L → Store K → Option L × Store K
  | .jump l, s => (some l,s)
  | .halt, s => (none,s)
  | .put k b q, s => execute q (Function.update s k (b :: s k))
  | .take k f, s => execute (f (s k).head?) (Function.update s k (s k).tail)

def compile : Code K L → TM2.Stmt (fun _ : K => Bool) L (Option Bool)
  | .jump l => .load (fun _ => none) (.goto (fun _ => l))
  | .halt => .load (fun _ => none) .halt
  | .put k b q => .push k (fun _ => b) (compile q)
  | .take k f =>
    .pop k (fun _ b => b) (.branch Option.isSome
      (.branch (fun b => b.getD false) (compile (f (some true))) (compile (f (some false))))
      (compile (f none)))

abbrev Config (K L : Type) := TM2.Cfg (fun _ : K => Bool) L (Option Bool)

def cfg (l : Option L) (s : Store K) : Config K L := ⟨l,none,s⟩

theorem compile_exact (c : Code K L) (s : Store K) (v : Option Bool) :
    TM2.stepAux (compile c) v s = cfg (execute c s).1 (execute c s).2 := by
  induction c generalizing v s with
  | jump l => rfl
  | halt => rfl
  | put k b q ih => exact ih _ _
  | take k f ih =>
    simp only [compile,TM2.stepAux,execute]
    cases h : (s k).head? with
    | none => exact ih none _ _
    | some b => cases b <;> exact ih _ _ _

abbrev Program (K L : Type) := L → Code K L

inductive Trace (p : Program K L) :
    Option L → Store K → Option L → Store K → ℕ → Prop
  | refl {l s} : Trace p l s l s 0
  | step {i s j t l u n} (h : execute (p i) s = (j,t))
      (tail : Trace p j t l u n) : Trace p (some i) s l u (n+1)

variable {p : Program K L} {i j l : Option L} {s t u : Store K} {n m : ℕ}

theorem Trace.append (a : Trace p i s j t n) (b : Trace p j t l u m) :
    Trace p i s l u (m+n) := by
  induction a with
  | refl => exact b
  | step h _ ih => exact .step h (ih b)

theorem Trace.steps (a : Trace p i s j t n) :
    (flip bind (TM2.step (fun r => compile (p r))))^[n] (some (cfg i s)) =
      some (cfg j t) := by
  induction a with
  | refl => rfl
  | @step atLabel start next middle last finish k h _ ih =>
    have e : TM2.step (fun r => compile (p r)) (cfg (some atLabel) start) =
        some (cfg next middle) := by
      change some (TM2.stepAux (compile (p atLabel)) none start) = _
      rw [compile_exact,h]
    rw [Function.iterate_succ_apply]
    change (flip bind (TM2.step (fun r => compile (p r))))^[k]
      (TM2.step (fun r => compile (p r)) (cfg (some atLabel) start)) = _
    rw [e]
    exact ih

end HasseCounting.Stack
