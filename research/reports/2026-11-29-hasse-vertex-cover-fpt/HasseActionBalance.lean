import HasseStepActions

/-! A conservation check independent of the clock. Decode the net
change in the population of either bit from one base-five word.
The leading sentinel and failed reads change neither population. -/
namespace HasseCounting.Stack.Replay.Actions

def changeAt (b : Bool) (d : ℕ) : ℤ :=
  if d = 3 + bit b then 1 else if d = 1 + bit b then -1 else 0

def net (b : Bool) (n : ℕ) : ℤ :=
  if n < 5 then 0 else changeAt b (n % 5) + net b (n / 5)
termination_by n
decreasing_by omega

private theorem sentinel (ds : List (Fin 5)) : 0 < number ds := by
  induction ds with
  | nil => exact Nat.zero_lt_one
  | cons d ds ih => rw [number]; omega

private theorem decode (b : Bool) (ds : List (Fin 5)) :
    net b (number ds) = (ds.map fun d => changeAt b d.val).sum := by
  induction ds with
  | nil => rw [number,net,ite_eq_left (by decide)] <;> rfl
  | cons d ds ih =>
    have pos := sentinel ds
    rw [number,net,ite_eq_right (by omega),show (5*number ds + d.val) % 5 = d.val by omega,
      show (5*number ds + d.val) / 5 = number ds by omega,ih,List.map_cons,List.sum_cons]

variable {K L : Type} [DecidableEq K] [Fintype K]

def stock (b : Bool) (s : Store K) : ℤ := ∑ k, ((s k).count b : ℤ)

theorem write_stock (b : Bool) (s : Store K) (k : K) (w : List Bool) :
    stock b (Function.update s k w) =
      stock b s + ((w.count b : ℤ) - ((s k).count b : ℤ)) := by
  have atKey (j : K) : ((Function.update s k w j).count b : ℤ) =
      ((s j).count b : ℤ) + if j = k then (w.count b : ℤ) - ((s k).count b : ℤ) else 0 := by
    by_cases e : j = k
    · subst j
      rw [Function.update_self,ite_eq_left rfl]
      omega
    · rw [Function.update_of_ne e,ite_eq_right e,add_zero]
  simp only [stock,atKey,Finset.sum_add_distrib]
  simp

private theorem raw (b : Bool) (q : Code K L) (s : Store K) :
    stock b s + (((actions q s).map Prod.snd).map fun d => changeAt b d.val).sum =
      stock b (execute q s).2 := by
  induction q generalizing s with
  | jump | halt => simp [execute,actions]
  | put k a q ih =>
    rw [execute,← ih,write_stock,actions,List.map_cons,List.map_cons,List.sum_cons]
    have diff : (((a :: s k).count b : ℤ) - ((s k).count b : ℤ)) =
        changeAt b (if a then (4 : Fin 5) else 3).val := by
      cases a <;> cases b <;> simp [List.count_cons,changeAt,bit] <;> omega
    rw [diff,add_assoc]
  | take k f ih =>
    rw [execute,← ih,write_stock,actions,List.map_cons,List.map_cons,List.sum_cons]
    have diff : (((s k).tail.count b : ℤ) - ((s k).count b : ℤ)) =
        changeAt b (popDigit (s k).head?).val := by
      cases s k with
      | nil => cases b <;> decide
      | cons a xs => cases a <;> cases b <;> simp [List.count_cons,changeAt,popDigit,bit] <;> omega
    rw [diff,add_assoc]

theorem net_step (b : Bool) (q : Code K L) (s : Store K) :
    stock b s + net b (stamp q s) = stock b (execute q s).2 := by
  rw [stamp,decode,List.map_reverse,List.sum_reverse,raw]

end HasseCounting.Stack.Replay.Actions
