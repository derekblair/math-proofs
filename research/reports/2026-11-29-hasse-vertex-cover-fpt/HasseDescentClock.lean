import HasseExactLoop

/-! The root searches for a nonzero target. A suspended call instead
tests for a pending tag and an empty result on each descent. Both pay
for restoring each suspended coordinate, even in the negative case. -/
namespace HasseCounting.Stack.SampleSweep.Clock
open Reg Arith Routines Odometer CoMoMRecursiveEvaluator CoMoMActualStep
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
local notation:max v "[" k " ↦ " t "]" => Function.update v k t
variable {K : Type} [Fintype K] [DecidableEq K]

def guards (root : Bool) : ℕ := if root then 1 else 2

def coordinate (root : Bool) (w : ℕ) (x : ℤ) :=
  guards root + nextTicks w x + (4*w+9)

/-- A plan specifies the two costs between the entry marker and the
exit tests. A positive continuation starts *after* the scalar tag.
Only the root stops the return loop immediately after that continuation. -/
def Plan (next : Bool → Flow Reg) (w : ℕ) (m : K → ℕ) :
    (r : ℕ) → (K → Alphabet r → ℚ) → (Alphabet r → ℤ) → Store Reg → (Bool → ℕ) → Prop
  | 0, _, _, _, V => ∀ root, V root = guards root + 1 + (3*w+7)
  | r+1, D, p, s, V =>
    let x := p (active (Alphabet r))
    let v := down s w p
    (x < 0 → ∀ root, V root = coordinate root w x + (3*(w+1)+2)) ∧
    (x = 0 → ∃ U : Bool → ℕ, (∀ root, V root = coordinate root w x + U root) ∧
      Plan next w m r (inactiveD D) (fun i => p (.inl i)) v U) ∧
    (0 < x → ∃ P : ℕ, (∀ root, V root = coordinate root w x + (2+P+(if root then 1 else 0))) ∧
      Prefix (handlers next) (marked (tagged v false))
        (answerWord v w (Exec.point (r+1) D m p).num) P)

variable {k next : Bool → Flow Reg} {s t u : Store Reg} {a b n w r : ℕ}
  {root : Bool} {D : K → Alphabet r → ℚ} {m : K → ℕ} {p : Alphabet r → ℤ}
  {V : Bool → ℕ}

/-- The root unwinds directly. A child also has to dispatch on the
caller's tag, executing the handler before the next loop test. -/
private def Exit (root : Bool) (k : Bool → Flow Reg) (s t : Store Reg) (n : ℕ) : Prop :=
  if root then Runs rewind s t n
  else ∃ cell v a b, a+b+3 = n ∧ Runs rewind s (tagged v cell) a ∧ Runs (k cell) v t b

private theorem extend_exit {q : Alphabet (r+1) → ℤ} (h : CallReady s w q) (y : ℤ)
    (rest : Exit root k (answerWord s w y) t n) :
    Exit root k (answerWord (down s w q) w y) t (4*w+9+n) := by
  cases root
  · rw [Exit, ite_eq_right Bool.false_ne_true] at rest ⊢
    obtain ⟨cell,v,i,j,eq,run,step⟩ := rest
    exact ⟨cell,v,4*w+9+i,j,by omega,rewind_step_exact h y run,step⟩
  · exact rewind_step_exact h y rest

/-- For the root, include the final failed search test separately. -/
private def Route (root : Bool) (k : Bool → Flow Reg) (s t : Store Reg) (n : ℕ) : Prop :=
  if root then ∃ u a b, a+b = n+1 ∧ Runs (search (recursive k)) s u a ∧ Runs rewind u t b
  else Prefix k s t n

private theorem answered (tags : s (work 23) = [] ↔ root = true) {y : ℤ}
    (rest : Exit root k (answerWord s w y) t n) :
    Route root k (answerWord s w y) t n := by
  have filled : answerWord s w y total ≠ [] := by
    intro he
    have bad := congrArg List.length he
    simp [answerWord,enc_length] at bad
  cases root
  · have live : answerWord s w y (work 23) ≠ [] := fun e => Bool.false_ne_true (tags.mp e)
    rw [Exit, ite_eq_right Bool.false_ne_true] at rest
    rw [Route, ite_eq_right Bool.false_ne_true]
    obtain ⟨cell,v,i,j,eq,back,step⟩ := rest
    intro z d tail
    have test : execute (dropRunCode (work 23)) (tagged v cell) = (some cell,v) := by
      cases cell <;> simp [dropRunCode,execute,tagged]
    have cont : Runs (.test (dropRunCode (work 23)) (k true) (k false))
        (tagged v cell) t (j+1) := by
      cases cell
      · exact Runs.no test step
      · exact Runs.yes test step
    unfold returnLoop at tail ⊢
    exact (Runs.again (peek_pending live) (Runs.no (Minor.emptyCode_ne filled) (back.seq cont))
      tail).congr rfl (by omega)
  · rw [Route, ite_eq_left (rfl : true = true)]
    exact ⟨_,1,n,by omega,Runs.exit (Minor.emptyCode_ne filled),rest⟩

private def issue (root : Bool) (k : Bool → Flow Reg) :=
  if root then recursive k else tagCall false

private theorem prepend_coordinate (tags : s (work 23) = [] ↔ root = true) (e : s total = [])
    (step : Runs (nextCoordinate (issue root k)) s t a) (tail : Route root k t u b) :
    Route root k s u (guards root + a + b) := by
  have test : execute (emptyCode total) s = (some true,s) := by simp [emptyCode,execute,e]
  cases root
  · have live : s (work 23) ≠ [] := fun bad => Bool.false_ne_true (tags.mp bad)
    change Prefix k s u (2+a+b)
    change Prefix k t u b at tail
    intro z d last
    have rest := tail _ _ last
    unfold returnLoop at rest ⊢
    exact (Runs.again (peek_pending live) (Runs.yes test step) rest).congr rfl (by omega)
  · rw [Route, ite_eq_left (rfl : true = true)] at tail ⊢
    change ∃ v i j, i+j = 1+a+b+1 ∧ Runs (search (recursive k)) s v i ∧ Runs rewind v u j
    obtain ⟨v,i,j,eq,go,back⟩ := tail
    exact ⟨v,a+i+1,j,by omega,Runs.again test step go,back⟩

private theorem after_positive (body : Prefix k (marked (tagged s false)) t a)
    (empty : root = true → t (work 23) = [])
    (tail : Route root k t u b) :
    ∃ v i j, i+j = 2+a+(if root then 1 else 0)+b ∧
      Runs (issue root k) s v i ∧ Route root k v u j := by
  cases root
  · change Prefix k t u b at tail
    exact ⟨_,2,a+b,by simp [Nat.add_assoc],tagCall_exact s false,body.trans tail⟩
  · have stop : Runs (returnLoop k) t t 1 := by
      apply Runs.exit
      simp [peekCode,execute,empty rfl]
    exact ⟨t,2+(a+1),b,by simp [Nat.add_assoc],(tagCall_exact s false).seq (body _ _ stop),tail⟩

private theorem retime (run : Route root k s t a) (eq : a = b) : Route root k s t b :=
  eq ▸ run

private theorem descend_exact (h : CallReady s w p) (tags : s (work 23) = [] ↔ root = true)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (plan : Plan next w m r D p s V)
    (ret : Exit root (handlers next) (answerWord s w (Exec.point r D m p).num) t n) :
    Route root (handlers next) s t (V root+n) := by
  induction r generalizing s n V with
  | zero =>
    have one := oneWord_runs (W := pw) (W' := tmp) (A := total)
      (by decide) w h.width h.temp h.result
    have test := Layout.emptyCode_unary h.count
    simp only [decide_true] at test
    have step : Runs (nextCoordinate (issue root (handlers next))) s
        (answerWord s w 1) (3*w+7+1) := Runs.yes test one
    simp only [Exec.point,Rat.num_one] at ret
    rw [Plan] at plan
    rw [plan root]
    exact retime (prepend_coordinate tags h.result step (answered tags ret)) (by omega)
  | succ r ih =>
    let x := p (active (Alphabet r))
    let v := down s w p
    let y := (Exec.point (r+1) D m p).num
    have back := extend_exit h y ret
    have tv : v (work 23) = [] ↔ root = true := tags
    have hx := range (active (Alphabet r))
    rw [Plan] at plan
    by_cases hz : x = 0
    · obtain ⟨U,eq,sub⟩ := plan.2.1 hz
      have hy : y = (Exec.point r (inactiveD D) m (fun i => p (.inl i))).num := by
        unfold y
        rw [Exec.point]
        simp [show p (active (Alphabet r)) = 0 from hz]
      rw [hy] at back
      have onward := ih h.downReady tv (fun i => range (.inl i)) sub back
      have step := next_step_exact h (positive := issue root (handlers next)) hx.1 hx.2
        (t := v) (n := 0) (by
          simp only [show p (active (Alphabet r)) = 0 from hz,lt_self_iff_false,↓reduceIte]
          exact Runs.nop)
      rw [eq root, coordinate]
      exact retime (prepend_coordinate tags h.result step onward) (by omega)
    have done := answered tv back
    by_cases hn : x < 0
    · have hy : y = 0 := by
        unfold y
        rw [Exec.point]
        simp [show ¬ 0 ≤ p (active (Alphabet r)) from not_le.mpr hn]
      rw [hy] at done
      have zrun := zeroWord_runs (W := pw) (W' := tmp) (A := total) (by decide)
        (w+1) (s := v) h.width h.temp
      rw [show v total = [] from h.result,List.append_nil,← enc_zero] at zrun
      have step := next_step_exact h (positive := issue root (handlers next)) hx.1 hx.2
        (t := answerWord v w 0) (n := 3*(w+1)+2) (by
          rw [ite_eq_left (show p (active (Alphabet r)) < 0 from hn)]
          exact zrun)
      rw [plan.1 hn root, coordinate]
      exact retime (prepend_coordinate tags h.result step done) (by omega)
    obtain ⟨P,eq,body⟩ := plan.2.2 (show 0 < x by omega)
    obtain ⟨z,i,j,charge,run,tail⟩ := after_positive body tv.mpr done
    have step := next_step_exact h (positive := issue root (handlers next)) hx.1 hx.2
      (t := z) (n := i) (by
        rw [ite_eq_right (show ¬ p (active (Alphabet r)) < 0 from hn),
          ite_eq_right (show p (active (Alphabet r)) ≠ 0 from hz)]
        exact run)
    rw [eq root, coordinate]
    exact retime (prepend_coordinate tags h.result step tail) (by omega)

/-- A caller pays two steps to issue a child. From there to its deposit
the child pays for the rewind delimiter, three tests and one word move. -/
theorem child_exact (h : CallReady s w p) (cell : Bool)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (plan : Plan next w m r D p (marked (tagged s cell)) V) :
    Child next cell s (stored s cell w (Exec.point r D m p).num) (V false+1+3+(4*w+7)) := by
  let y := (Exec.point r D m p).num
  have ret : Runs rewind (answerWord (marked (tagged s cell)) w y)
      (tagged (answerWord s w y) cell) 1 := by
    apply Runs.exit
    have e : (answerWord (marked (tagged s cell)) w y)[work 22 ↦ s (work 22)] =
        tagged (answerWord s w y) cell := by
      funext i
      by_cases hi : i = work 22
      · subst i; rfl
      by_cases hj : i = work 23
      · subst i; rfl
      simp [answerWord,marked,tagged,Function.update_apply,hi,hj]
    simp only [dropRunCode,execute,show answerWord (marked (tagged s cell)) w y (work 22) =
      false :: s (work 22) from rfl,List.head?_cons,List.tail_cons,e]
  have hm : CallReady (marked (tagged s cell)) w p :=
    ⟨h.target,h.count,h.width,h.temp,h.scratch,h.left,h.out,h.saved,h.result⟩
  have tags : marked (tagged s cell) (work 23) = [] ↔ false = true :=
    iff_of_false (List.cons_ne_nil cell (s (work 23))) Bool.false_ne_true
  intro u n after
  obtain ⟨v,a,b,eq,run,tail⟩ := after
  have step := (deposit_exact h cell y).seq run
  have back : Exit false (handlers next) (answerWord (marked (tagged s cell)) w y)
      v (1+(4*w+7+a)+3) := by
    rw [Exit, ite_eq_right Bool.false_ne_true]
    exact ⟨cell,answerWord s w y,1,4*w+7+a,rfl,ret,step⟩
  have go : Prefix (handlers next) (marked (tagged s cell)) v (V false+(1+(4*w+7+a)+3)) :=
    descend_exact hm tags range plan back
  rw [show V false+1+3+(4*w+7)+n = V false+(1+(4*w+7+a)+3)+b by omega]
  exact go.trans tail

/-- The root pushes a single delimiter. The final search and rewind
tests cost one step each, with no deposit into a parent bank. -/
theorem root_exact (h : CallReady s w p)
    (range : ∀ i, -2^w ≤ p i ∧ p i < 2^w)
    (plan : Plan next w m r D p (marked s) V) (empty : s (work 23) = []) :
    Runs (childRoute (recursive (handlers next))) s (answerWord s w (Exec.point r D m p).num)
      (1+V true+2) := by
  let y := (Exec.point r D m p).num
  have ret : Runs rewind (answerWord (marked s) w y) (answerWord s w y) 1 := by
    apply Runs.exit
    have e : (answerWord (marked s) w y)[work 22 ↦ s (work 22)] = answerWord s w y := by
      funext i
      by_cases hi : i = work 22
      · subst i; rfl
      simp [answerWord,marked,Function.update_apply,hi]
    simp only [dropRunCode,execute,show answerWord (marked s) w y (work 22) =
      false :: s (work 22) from rfl,List.head?_cons,List.tail_cons,e]
  have hm : CallReady (marked s) w p :=
    ⟨h.target,h.count,h.width,h.temp,h.scratch,h.left,h.out,h.saved,h.result⟩
  have tags : marked s (work 23) = [] ↔ true = true := iff_of_true empty rfl
  have route := descend_exact hm tags range plan (t := answerWord s w y) (n := 1) ret
  rw [Route, ite_eq_left (rfl : true = true)] at route
  obtain ⟨u,i,j,eq,go,back⟩ := route
  exact ((put_runs (work 22) false s).seq (go.seq back)).congr rfl (by omega)

end HasseCounting.Stack.SampleSweep.Clock
