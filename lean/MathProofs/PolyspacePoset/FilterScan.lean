import MathProofs.PolyspacePoset.Subsets

/-! Compose the physical cursor with its matrix test. An accumulator
is live entirely below b. Scratch starting at b is reusable even when
the previous ideal caused an arbitrarily deep call. -/
namespace PolyspacePoset.Store
open Machine Finset

variable {n q l b cap d : ℕ} {p : Machine.Matrix n} {Q L : Finset (Point p)}
  {m : Memory} {β : Type} {v : β} {body : Code} {P : β → Memory → Prop}

def filterFee (n : ℕ) := n*(n+2)+(filterSize n+1)+1
def filterSpace (n : ℕ) := max (1+n*n) (1+n+filterSize n)

structure Frame (Q : Finset (Point p)) (q l b cap : ℕ) (P : β → Memory → Prop)
    : Prop extends Cursor Q q l cap P where
  matrix : ∀ {v m}, P v m → Input m p
  prefix_ok : ∀ {v m r}, P v m → Agree b m r → P v r
  limits : n*n ≤ b ∧ q+n ≤ b ∧ l+n ≤ b ∧ b + filterSpace n ≤ cap

def guarded (n q l b d : ℕ) (body : Code) :=
  Code.seq (checkIdeal n q l b d) (.branch b body .done)

def Updates (P : β → Memory → Prop) (Q : Finset (Point p)) (d l cap : ℕ)
    (step : Finset (Point p) → β → β) (cost : Finset (Point p) → ℕ) (body : Code) :=
  ∀ {L v m}, Ideal Q L d → Active m l L → P v m →
    let r := run body m
    Active r.mem l L ∧ P (step L v) r.mem ∧ r.ticks ≤ cost L ∧ r.top ≤ cap

variable {step : Finset (Point p) → β → β} {cost : Finset (Point p) → ℕ}

theorem guarded_ok (f : Frame Q q l b cap P) (h : Updates P Q d l cap step cost body)
    (sub : L ⊆ Q) (a : Active m l L) (z : P v m) :
    let r := run (guarded n q l b d body) m
    Active r.mem l L ∧ P (if test Q d L then step L v else v) r.mem ∧
    r.ticks ≤ filterFee n + (if test Q d L then cost L else 0) ∧ r.top ≤ cap := by
  obtain ⟨db,cq,cl,c⟩ := f.limits
  have g := ideal_ok (f.matrix z) (active_iff.mp (f.core z)) (active_iff.mp a) db cq cl d
  have u := f.prefix_ok z g.pre
  have w := active_iff.mpr ((active_iff.mp a).agree g.pre (by rw [flags_length]; exact cl))
  have ticks := g.steps
  have top := g.extent.trans c
  have bit : b+1 ≤ cap := by unfold filterSpace at c; omega
  have e : (run (checkIdeal n q l b d) m).mem b = true ↔ test Q d L := by
    rw [Holds.bit.mp g.out,decide_eq_true_eq,mem_ideals]
    exact ⟨fun h => ⟨h.size,h.down⟩,fun r => ⟨sub,r.1,r.2⟩⟩
  by_cases good : test Q d L
  · obtain ⟨i,j,k,r⟩ := h ⟨sub,good.1,good.2⟩ w u
    simp only [guarded,run,e.mpr good,ite_true,ite_eq_left good,filterFee]
    exact ⟨i,j,by omega,by omega⟩
  · simp only [guarded,run,ite_eq_right (mt e.mp good),ite_eq_right good,filterFee]
    exact ⟨w,u,by omega,by omega⟩

def guardedCost (Q : Finset (Point p)) (d : ℕ) (cost : Finset (Point p) → ℕ)
    (L : Finset (Point p)) := filterFee n + if test Q d L then cost L else 0

theorem guarded_bill (Q : Finset (Point p)) (d : ℕ) (cost : Finset (Point p) → ℕ) :
    (∑ L ∈ Q.powerset, guardedCost Q d cost L) + 3*n*2^Q.card =
      (filterFee n+3*n)*2^Q.card + ∑ L ∈ ideals Q d, cost L := by
  simp only [guardedCost,sum_add_distrib,sum_const,card_powerset,smul_eq_mul,← sum_filter,
    ideals,powersetCard_eq_filter,filter_filter,test]
  ring

def sweepCode (p : Machine.Matrix n) (q l b d : ℕ) (body : Code) :=
  cursorCode q l (guarded n q l b d body) (numbered p)

theorem sweep_code (f : Frame Q q l b cap P) (h : Updates P Q d l cap step cost body)
    (a : Active m l (∅ : Finset (Point p))) (z : P v m) :
    let r := run (sweepCode p q l b d body) m
    Active r.mem l (∅ : Finset (Point p)) ∧ P (sweep (numbered p) Q d step v) r.mem ∧
    r.ticks ≤ (filterFee n+3*n)*2^Q.card + ∑ L ∈ ideals Q d, cost L ∧ r.top ≤ cap := by
  have u := cursor_ok (leaf := guarded n q l b d body) f.toCursor
    (fun L v => if test Q d L then step L v else v) (guardedCost Q d cost)
    (fun s i j => guarded_ok f h s i j) (numbered p) (numbered_nodup p)
    (by simp) (empty_subset _) a z
  rw [cursor_cost,guarded_bill] at u
  exact u

end PolyspacePoset.Store
