import HasseSuccessorDivide
import HasseBankFrame

/-! Decode a positive active target without touching older suspended
coordinates. Increment its negative to zero. All but the last increment
push one cell on stack 36, the iteration count for the successor loop. -/
namespace HasseCounting.Stack.SampleSweep
open Reg Arith Grid
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t

private def negateTarget : Wiring Reg := ⟨a,b,total,d,e,f,g⟩
private def inspectCount : Wiring Reg := ⟨total,b,c,d,e,f,g⟩

def copyActive (X : Reg) : Flow Reg :=
  .seq (popWord pw tmp (work 20) X aux) (copyWord X (work 20) tmp aux)

def startCount : Flow Reg :=
  .seq (copyActive a) (.seq (negFlow negateTarget) (oneWord pw tmp one))

def countLevels : Flow Reg :=
  .loop (peekCode one) <| .seq (incrFlow alu one total tmp aux)
    (signFlow inspectCount (put (work 36) true) (dropAll one))

def prepareLevels : Flow Reg := .seq startCount (.seq countLevels (dropAll total))

private def counting (s : Store Reg) (w i j : ℕ) :=
  s[work 36 ↦ unary j][total ↦ enc (w+1) (-(i:ℤ))][one ↦ enc (w+1) 1]

variable {s : Store Reg} {w : ℕ}

theorem CellScratch.clear (h : CellScratch s) : alu.Clear s := by
  intro q hq
  simp only [alu,Wiring.list,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.left
  · exact h.right
  · exact h.out
  · exact h.factor
  · exact h.saved
  · exact h.result
  · exact h.quo

/-- Read the suspended word into an operand and restore the entire stack,
including any targets belonging to older calls. -/
theorem copyActive_runs {X : Reg} (operand : X = a ∨ X = b)
    (y : ℤ) (tail : List Bool) (top : s (work 20) = enc (w+1) y ++ tail)
    (hw : s pw = unary (w+1)) (ht : s tmp = []) (ha : s aux = []) (hx : s X = []) :
    Runs (copyActive X) s (s[X ↦ enc (w+1) y]) (7*w+13) := by
  have ne : X ≠ work 20 := by rcases operand with rfl|rfl <;> decide
  have pop := popWord_runs (I := pw) (I' := tmp) (A := work 20) (B := X) (T := aux)
    (by rcases operand with rfl|rfl <;> decide)
    (enc (w+1) y) tail top (by rw [enc_length,hw]) ht ha
  rw [enc_length,hx,List.append_nil] at pop
  let u := s[work 20 ↦ tail][X ↦ enc (w+1) y]
  have copy := copyWord_runs (A := X) (B := work 20) (T := tmp) (T' := aux)
    (by rcases operand with rfl|rfl <;> decide) (s := u)
    (by rcases operand with rfl|rfl <;> exact ht)
    (by rcases operand with rfl|rfl <;> exact ha)
  have eq : u[work 20 ↦ u X ++ u (work 20)] = s[X ↦ enc (w+1) y] := by
    funext q
    by_cases he : q = work 20
    · subst q; simp [u,ne.symm,top]
    simp [u,Function.update_apply,he]
  rw [eq,show u X = enc (w+1) y from Function.update_self _ _ _,enc_length] at copy
  exact (pop.seq copy).congr rfl (by omega)

private theorem startCount_runs (l : ℕ) (tail : List Bool)
    (top : s (work 20) = enc (w+1) l ++ tail) (hw : s pw = unary (w+1))
    (h : CellScratch s) (ha : s aux = []) (ho : s one = []) (hc : s (work 36) = []) :
    Runs startCount s (counting s w l 0) (12*w+24) := by
  have load := copyActive_runs (X := a) (.inl rfl) l tail top hw h.temp ha h.left
  have neg := negFlow_runs negateTarget (by decide) (w+1) l
    (s := s[a ↦ enc (w+1) l]) rfl h.dest h.saved
  change Runs _ _ ((s[a ↦ enc (w+1) l])[a ↦ []][total ↦ enc (w+1) (-(l:ℤ))]) _ at neg
  rw [Function.update_idem,← h.left,Function.update_eq_self] at neg
  have unit := oneWord_runs (W := pw) (W' := tmp) (A := one) (by decide) w
    (s := s[total ↦ enc (w+1) (-(l:ℤ))]) hw h.temp ho
  refine (load.seq (neg.seq unit)).congr ?_ (by omega)
  rw [counting,unary_zero,← hc,Function.update_eq_self]

private theorem peekOne (s : Store Reg) (w : ℕ) (h : s one = enc (w+1) 1) :
    execute (peekCode one) s = (some true,s) := by
  cases e : s one with
  | nil =>
    rw [h] at e
    have bad := congrArg List.length e
    simp [enc_length] at bad
  | cons x xs =>
    simp only [peekCode,execute,e,List.head?_cons,List.tail_cons,Function.update_self,
      Function.update_idem]
    rw [← e,Function.update_eq_self]

def countLevelCost (w l : ℕ) := (l+1)*(12*w+28)+1

/-- All but the last iteration push one cell. The last drains the
constant one word, and there is one more loop test. -/
def countLevelTicks (w l : ℕ) := l*(11*w+24) + (12*w+26)

private theorem countLevels_runs (h : CellScratch s) (ha : s aux = []) (ho : s one = [])
    (l j : ℕ) (small : (l:ℤ) < 2^w) :
    Runs countLevels (counting s w (l+1) j)
      (s[work 36 ↦ unary (j+l)][total ↦ enc (w+1) 0]) (countLevelTicks w l) := by
  have inc (i k : ℕ) :
      Runs (incrFlow alu one total tmp aux) (counting s w (i+1) k)
        (counting s w i k) (9*(w+1)+9) := by
    have clear : alu.Clear (counting s w (i+1) k) :=
      ((h.clear.upd (by decide : work 36 ∉ alu.list)).upd
        (by decide : total ∉ alu.list)).upd (by decide : one ∉ alu.list)
    have run := incrFlow_runs alu (One := one) (C := total) (T := tmp) (T' := aux)
      (by decide) (w+1) (-((i+1:ℕ):ℤ)) (s := counting s w (i+1) k) rfl rfl clear h.temp ha
    refine run.congr ?_ rfl
    rw [show -((i+1:ℕ):ℤ)+1 = -(i:ℤ) by omega]
    funext q
    by_cases he : q = total
    · subst q; rfl
    simp [counting,Function.update_apply,he]
  induction l generalizing j with
  | zero =>
    let v := counting s w 0 j
    let z := s[work 36 ↦ unary j][total ↦ enc (w+1) 0]
    have dropOne := dropAll_eq (A := one) (enc (w+1) 1) (s := v) rfl
    have eq : v[one ↦ []] = z := by
      funext q
      by_cases he : q = one
      · subst q; exact ho.symm
      simp [v,z,counting,Function.update_apply,he]
    rw [eq,enc_length] at dropOne
    have test := signFlow_runs inspectCount (by decide) w 0
      (neg_nonpos.mpr (by positivity)) (by positivity)
      (p := put (work 36) true) (q := dropAll one) (s := v) (t := z) (c := w+1+1)
      (by simp [v,counting,inspectCount]) h.saved (by simpa using dropOne)
    have stop : Runs countLevels z z 1 := by
      apply Runs.exit
      have e : z one = [] := ho
      simp [peekCode,execute,e] <;> rw [← e,Function.update_eq_self]
    refine (Runs.again (peekOne (counting s w (0+1) j) w rfl) ((inc 0 j).seq test) stop).congr rfl ?_
    simp only [countLevelTicks,Nat.zero_mul,Nat.zero_add]
    omega
  | succ i ih =>
    let v := counting s w (i+1) j
    have push : Runs (put (work 36) true) v (counting s w (i+1) (j+1)) 1 := by
      refine (put_runs _ _ v).congr ?_ rfl
      funext q
      by_cases he : q = work 36
      · subst q; exact (unary_succ j).symm
      simp [v,counting,Function.update_apply,he]
    have neg : -((i+1:ℕ):ℤ) < 0 := by omega
    have test := signFlow_runs inspectCount (by decide) w (-((i+1:ℕ):ℤ))
      (by omega) (by omega) (p := put (work 36) true) (q := dropAll one)
      (s := v) (t := counting s w (i+1) (j+1)) (c := 1)
      rfl h.saved (by rw [ite_eq_left (decide_eq_true neg)]; exact push)
    have rest := ih (j+1) (by omega)
    rw [show j+1+i = j+(i+1) by omega] at rest
    refine (Runs.again (peekOne (counting s w (i+1+1) j) w rfl) ((inc (i+1) j).seq test) rest).congr rfl ?_
    unfold countLevelTicks
    rw [Nat.succ_mul i]
    omega

def prepareLevelCost (w l : ℕ) := 12*w+24 + (countLevelCost w l + (w+1+1))

def prepareLevelTicks (w l : ℕ) := 12*w+24 + (countLevelTicks w l + (w+1+1))

theorem prepareLevelTicks_le (w l : ℕ) : prepareLevelTicks w l ≤ prepareLevelCost w l := by
  have h := Nat.mul_le_mul_left l (show 11*w+24 ≤ 12*w+28 by omega)
  unfold prepareLevelTicks countLevelTicks prepareLevelCost countLevelCost
  rw [Nat.succ_mul l]
  omega

theorem prepareLevels_exact (l : ℕ) (tail : List Bool)
    (top : s (work 20) = enc (w+1) (↑(l+1 : ℕ)) ++ tail)
    (small : (l:ℤ) < 2^w) (hw : s pw = unary (w+1))
    (h : CellScratch s) (ha : s aux = []) (ho : s one = [])
    (hc : s (work 36) = []) (hz : s (work 37) = []) :
    Runs prepareLevels s (s[work 36 ↦ unary l][work 37 ↦ []]) (prepareLevelTicks w l) := by
  have start := startCount_runs (l+1) tail top hw h ha ho hc
  have count := countLevels_runs h ha ho l 0 small
  rw [Nat.zero_add] at count
  let v := s[work 36 ↦ unary l][total ↦ enc (w+1) 0]
  have stop := dropAll_eq (A := total) (s := v) (enc (w+1) 0) rfl
  rw [enc_length] at stop
  refine (start.seq (count.seq stop)).congr ?_ rfl
  funext q
  by_cases he : q = work 37
  · subst q; exact hz
  by_cases he' : q = total
  · subst q; exact h.dest.symm
  simp [v,Function.update_apply,he,he']

theorem prepareLevels_runs (l : ℕ) (tail : List Bool)
    (top : s (work 20) = enc (w+1) (↑(l+1 : ℕ)) ++ tail)
    (small : (l:ℤ) < 2^w) (hw : s pw = unary (w+1))
    (h : CellScratch s) (ha : s aux = []) (ho : s one = [])
    (hc : s (work 36) = []) (hz : s (work 37) = []) :
    RunsLE prepareLevels s (s[work 36 ↦ unary l][work 37 ↦ []]) (prepareLevelCost w l) :=
  (prepareLevels_exact l tail top small hw h ha ho hc hz).le (prepareLevelTicks_le w l)

end HasseCounting.Stack.SampleSweep
