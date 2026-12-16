import MathProofs.PolyspacePoset.SignedStack

/-! A forest invariant for the signed expansion. The
specification job retains the integer coefficient, while
the evaluator uses just the coefficient's low word. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

variable {s : Sample}

def Signed.form (p : Signed s) := p.term.form (coreLabels s).toFinset

def Signed.job (p : Signed s) :=
  timedStream (coreLabels s) (coreLabels s).toFinset s.n p.rest p.form

def Signed.intervalJob (p : Signed s) :=
  timedPaths (coreLabels s) (transition s.n p.form) (coreSize s) ∅ (coreLabels s).toFinset

def Signed.value (p : Signed s) := (p.job.out : Word (precision s.n))

def Signed.deposit (p : Signed s) (a x : Word (precision s.n)) :=
  if enabled p.form then a + (p.term.coeff : Word (precision s.n))*x else a

theorem Signed.collect {p : Signed s} (h : p.rest = []) (a : Word (precision s.n)) :
    p.deposit a p.intervalJob.out = a+p.value ∧ p.job.cost.time = 1+p.intervalJob.cost.time := by
  simp only [deposit,value,job,h,timedStream,together,unit,intervalJob,coreSize]
  split <;> simp [form,TermData.form]

theorem serial_map {α β : Type} (g : α → β) (f : β → Job ℤ) (l : List α) :
    serial f (l.map g) = serial (fun a => f (g a)) l := by
  induction l <;> simp_all [serial]

theorem Signed.expand {p : Signed s} (h : p.rest ≠ []) :
    p.job = serial Signed.job p.children := by
  unfold job children
  cases g : p.rest with
  | nil => exact False.elim (h g)
  | cons a l =>
    rw [timedStream,← terms_for,serial_map,serial_map]
    simp only [form,extend_form]

theorem opening_job (s : Sample) :
    (opening s).job = route s.n (selectedParts s).1 (residual s) := by
  have e : ((selectedParts s).1.flatMap members).dedup = coreLabels s :=
    List.dedup_eq_self.mpr (core_unique s)
  rw [route,e]
  rfl

theorem opening_value (s : Sample) :
    (opening s).value = (wordRoute s.n (selectedParts s).1 (residual s)).out := by
  rw [Signed.value,opening_job,(word_route ..).1]

end PolyspacePoset.Store.Physical.Builder
