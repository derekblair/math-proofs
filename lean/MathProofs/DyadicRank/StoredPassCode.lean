import MathProofs.DyadicRank.StoredFastLoopLayout

/-! Branching word programs for the sorted pass. Read continuations
receive the actual word. The specification keeps the untruncated
values and requires every write to fit. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine

deriving instance DecidableEq for Site

abbrev Store := Site → ℕ

inductive Code (α : Type) where
  | done (x : α)
  | read (s : Site) (next : ℕ → Code α)
  | write (s : Site) (x : ℕ) (next : Code α)

open Code

variable {α β : Type}

def seq (f : α → Code β) : Code α → Code β
  | done x => f x
  | Code.read s k => Code.read s fun x => seq f (k x)
  | write s x k => write s x (seq f k)

inductive Steps (w : ℕ) : Code α → Store → α → Store → List Action → Prop where
  | stop {h x} : Steps w (done x) h x h []
  | get {s : Site} {k : ℕ → Code α} {h : Store} {x g t} : Steps w (k (h s)) h x g t →
      Steps w (read s k) h x g (.rd s :: t)
  | put {s : Site} {v : ℕ} {k : Code α} {h : Store} {x g t} : v < 2^w →
      Steps w k (Function.update h s v) x g t →
      Steps w (write s v k) h x g (.wr s :: t)

variable {w : ℕ} {h g u : Store} {x : α} {y : β} {t l : List Action}
  {c : Code α} {f : α → Code β}

theorem Steps.thenDo (hc : Steps w c h x g t) (hf : Steps w (f x) g y u l) :
    Steps w (seq f c) h y u (t ++ l) := by
  induction hc with
  | stop => exact hf
  | get _ ih => rw [seq,List.cons_append]; refine .get ?_; exact ih hf
  | put hv _ ih => exact .put hv (ih hf)

def loop {ι : Type} (body : ι → Code Unit) : List ι → Code Unit
  | [] => done ()
  | i :: is => seq (fun _ => loop body is) (body i)

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine
