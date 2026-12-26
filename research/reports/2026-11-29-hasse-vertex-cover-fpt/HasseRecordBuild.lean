import HassePairedBuild
import HasseSystemCount

/-! The inner program sees the column on 40 and the row on 44.
It prepends a word to each table. All counters and earlier records
survive each step, including the outer cell's own address. -/
namespace HasseCounting.Stack.SampleSweep.SystemTables
open Reg Arith Odometer CoMoMRecursiveEvaluator CoMoMSquareSystem
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

def place (s : Store Reg) (p q : ℕ) (c d a b : List Bool) :=
  s[work 40 ↦ unary p][work 43 ↦ c][work 44 ↦ unary q][work 45 ↦ d][work 41 ↦ a][work 42 ↦ b]

def RecordStep (entry : Flow Reg) (cost n w : ℕ) (s : Store Reg) (A B : Entries) : Prop :=
  ∀ p < n, ∀ q < n, ∀ c d a b : List Bool,
    RunsLE entry (place s p q c d a b)
      (place s p q c d (enc (w+1) (A q p) ++ a) (enc (w+1) (B q p) ++ b)) cost

def populate (entry : Flow Reg) : Flow Reg :=
  .seq (copyAll (work 40) (work 44) tmp)
    (.seq (Layout.build (work 40) (work 43) (work 44) (work 45) entry) (dropAll (work 44)))

def populateCost (n cost : ℕ) := 2*n+2 + (Layout.buildCost n n cost + (n+1))

variable {M r n w cost : ℕ} {s : Store Reg} {entry : Flow Reg} {A B : Entries}

theorem populate_runs (high : High s 40) (ht : s tmp = [])
    (step : RecordStep entry cost n w s A B) :
    RunsLE (populate entry) (s[work 40 ↦ unary n]) (prepared s n w A B) (populateCost n cost) := by
  let u := s[work 40 ↦ unary n]
  let v := u[work 44 ↦ unary n]
  have r1 := copyAll_runs (X := work 40) (Y := work 44) (T := tmp)
    (by decide) (by decide) (by decide) (s := u) ht
  rw [show u (work 40) = unary n from rfl,reverse_unary,length_unary,
    show u (work 44) = [] from high 44 (by decide),List.append_nil] at r1
  have frame (p q : ℕ) (c d a b : List Bool) :
      place v p q c d a b = place s p q c d a b := by
    funext i
    by_cases h40 : i = work 40
    · subst i; rfl
    by_cases h44 : i = work 44
    · subst i; rfl
    simp [place,u,v,Function.update_apply,h40,h44]
  have r2 := Layout.buildPair_runs (P := work 40) (P' := work 43) (Q := work 44)
    (Q' := work 45) (X := work 41) (Y := work 42) (by decide) (s := v) (n := n)
    (entry := entry) (e := cost) (fun q p => enc (w+1) (A q p)) (fun q p => enc (w+1) (B q p))
    rfl (high 43 (by decide)) rfl (high 45 (by decide)) (high 41 (by decide)) (high 42 (by decide))
    (fun p hp q hq c d a b => (step p hp q hq c d a b).congr (frame _ _ _ _ _ _).symm
      (frame _ _ _ _ _ _).symm le_rfl)
  let y := v[work 41 ↦ (Det.records n w A).flatten][work 42 ↦ (Det.records n w B).flatten]
  have r3 := dropAll_eq (A := work 44) (unary n) (s := y) rfl
  rw [length_unary] at r3
  refine ((r1.le le_rfl).seq (r2.seq (r3.le le_rfl))).congr rfl ?_ le_rfl
  funext i
  by_cases hi : i = work 44
  · subst i; exact (high 44 (by decide)).symm
  simp [y,u,v,prepared,Function.update_apply,hi]

def produce (entry : Flow Reg) := Flow.seq measure (populate entry)

theorem produce_runs (cols : Fin n ≃ Unknown (Alphabet r) (Fin M))
    (h : SweepReady M r (s[work 3 ↦ []])) (high : High s 40)
    (ht : s tmp = []) (j : ℕ) (top : s (work 3) = ulist (tuple M r j))
    (step : RecordStep entry cost n w s A B) :
    RunsLE (produce entry) s (prepared s n w A B) (measureCost M r + populateCost n cost) := by
  have m := measure_runs cols h ht (high 40 (by decide)) j
  have eq : visiting (s[work 3 ↦ []]) (tuple M r j) = s := by
    rw [visiting,Function.update_idem,← top,Function.update_eq_self]
  rw [eq] at m
  exact m.seq (populate_runs high ht step)

theorem visit_ready (h : SweepReady M r s) (W : ℕ)
    (F : ℕ → (Alphabet r → ℕ) → Fin M → ℤ) (i t j : ℕ) (k : Fin M) :
    SweepReady M r ((visitCell (atLevel s W F i t) W (F (i+1)) j k)[work 3 ↦ []]) := by
  refine ⟨rfl,h.bound,h.count,?_⟩
  intro a lo hi
  have cases' : a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.scratch _ lo hi

end HasseCounting.Stack.SampleSweep.SystemTables
