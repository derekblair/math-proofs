import HasseAffineIssue

/-! A column offset acts once per address. At an empty pop dropping
any number of bits leaves the empty stack unchanged. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

def editBits (d : Fin 5) (n : ℕ) (xs : List Bool) :=
  if d.val < 3 then xs.drop n else List.replicate n (decide (d.val = 4)) ++ xs

private theorem edit_succ (d : Fin 5) (n : ℕ) (xs : List Bool) :
    editBits d 1 (editBits d n xs) = editBits d (n+1) xs := by
  by_cases h : d.val < 3
  · simp only [editBits,ite_eq_left h,List.drop_drop]
  · simp only [editBits,ite_eq_right h,List.replicate_succ,List.replicate_zero,
      List.cons_append,List.nil_append]

variable {K L : Type} [DecidableEq K]

def power (n : ℕ) : Path K → Store K → Store K
  | [], s => s
  | (k,d) :: ds, s => power n ds (Function.update s k (editBits d n (s k)))

theorem power_zero (ds : Path K) (s : Store K) : power 0 ds s = s := by
  induction ds generalizing s with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨k,d⟩ := x
    simp [power,ih,editBits]

private theorem power_one (c : Code K L) (s : Store K) :
    power 1 (actions c s) s = (execute c s).2 := by
  induction c generalizing s with
  | jump | halt => rfl
  | put k b q ih =>
    cases b <;> rw [actions,power,execute] <;> exact ih _
  | take k f ih =>
    have tail : editBits (popDigit (s k).head?) 1 (s k) = (s k).tail := by
      cases s k with
      | nil => rfl
      | cons b bs => cases b <;> rfl
    rw [actions,power,tail,execute,ih]

private theorem power_fresh {k : K} {ds : Path K} (fresh : k ∉ ds.map Prod.fst)
    (n : ℕ) (s : Store K) (xs : List Bool) :
    power n ds (Function.update s k xs) = Function.update (power n ds s) k xs := by
  induction ds generalizing s with
  | nil => rfl
  | cons p ds ih =>
    obtain ⟨j,d⟩ := p
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    rw [power,Function.update_of_ne (Ne.symm fresh.1),Function.update_comm fresh.1,
      ih (fresh := fresh.2),power]

theorem power_succ {ds : Path K} (nd : (ds.map Prod.fst).Nodup) (n : ℕ) (s : Store K) :
    power 1 ds (power n ds s) = power (n+1) ds s := by
  induction ds generalizing s with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨k,d⟩ := x
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp (show (k :: ds.map Prod.fst).Nodup from nd)
    simp only [power]
    rw [power_fresh fresh n,Function.update_self,Function.update_idem,
      edit_succ,← power_fresh fresh n,ih (nd := rest)]

/-- Recover the whole source and target store at any column. No
freshness hypothesis is needed for a band of length one. -/
theorem power_frames {c : Code K L} {s t : Store K} {pc : Option L} {ds : Path K} {n : ℕ}
    (h : Frames c s t pc ds n) (distinct : n ≠ 1 → (ds.map Prod.fst).Nodup) :
    power n ds s = t ∧ ∀ j < n, Effect c (power j ds s) (power (j+1) ds s) pc ds := by
  obtain ⟨row,start,last,step⟩ := h
  have atCol (j : ℕ) (le : j ≤ n) : power j ds s = row j := by
    induction j with
    | zero => exact (power_zero ds s).trans start.symm
    | succ j ih =>
      have eq : power (j+1) ds s = power 1 ds (power j ds s) := by
        by_cases one : n = 1
        · rw [show j = 0 by omega,power_zero]
        · exact (power_succ (distinct one) j s).symm
      have e := step j le
      rw [eq,ih (by omega),← e.2,power_one,e.1]
  refine ⟨(atCol n le_rfl).trans last,?_⟩
  intro j lt
  rw [atCol j lt.le,atCol (j+1) lt]
  exact step j lt

end HasseCounting.Stack.Replay.Batch
