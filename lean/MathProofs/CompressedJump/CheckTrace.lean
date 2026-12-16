import MathProofs.CompressedJump.Depth

/-! # Boolean greedy trace checker on the written code -/
namespace CompressedJump.Batch
variable {α : Type*} [PartialOrder α] [DecidableLT α]

def active (u : List α) (r : α → Int) (a : α) : Bool :=
  decide (0 < r a) && u.all (fun b => !(decide (b < a)) || (r b == 0))

theorem active_correct (u : List α) (all : ∀ a, a ∈ u) (r : α → Int) (a : α) :
    active u r a = true ↔ Active r a := by
  simp only [active,Active,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
  exact and_congr_right fun _ => ⟨fun h b lt => (h b (all b)).resolve_left (not_not.mpr lt),
    fun h b _ => or_iff_not_imp_left.mpr (fun nn => h b (not_not.mp nn))⟩

variable [DecidableLE α]
variable (u : List α) (h : α → Nat) (tie : α → α → Bool)

def choice (p : Option α) (r : α → Int) (a : α) : Bool :=
  active u r a && u.all (fun b =>
    !(active u r b) || decide (edge p b < edge p a) ||
      ((edge p b == edge p a) &&
       (decide (h b + r b < h a + r a) || ((h b + r b == h a + r a) && tie b a))))

variable [DecidableEq α]

def checkWord (p : Option α) (r : α → Int) : List α → Bool
  | [] => true
  | x :: s => choice u h tie p r x && checkWord (some x) (spend r [x]) s

def checkPower (p : Option α) (r : α → Int) (w : List α) : Nat → Bool
  | 0 => true
  | 1 => checkWord u h tie p r w
  | 2 => checkWord u h tie p r w && checkWord u h tie (last p w) (shift r w 1) w
  | n+3 => checkWord u h tie p r w && checkWord u h tie (last p w) (shift r w 1) w &&
      checkWord u h tie (last p w) (shift r w (n+1)) w &&
      checkWord u h tie (last p w) (shift r w (n+2)) w

def checkTrace (p : Option α) (r : α → Int) : Code α → Bool
  | [] => true
  | (_,0) :: c => checkTrace p r c
  | (w,n+1) :: c => checkPower u h tie p r w (n+1) &&
      checkTrace (last p w) (shift r w (n+1)) c

def table : Keys α := ⟨h, fun b a => tie b a⟩

omit [DecidableEq α] in
theorem choice_correct (all : ∀ a, a ∈ u) (p : Option α) (r : α → Int) (a : α) :
    choice u h tie p r a = true ↔ Choice (table h tie) p r a := by
  have flip (v : Bool) : (!v) = true ↔ ¬ v = true := by cases v <;> decide
  simp only [choice,Choice,Leads,table,Bool.and_eq_true,active_correct u all,List.all_eq_true,
    Bool.or_eq_true,flip,beq_iff_eq,decide_eq_true_eq,or_assoc]
  apply and_congr_right
  intro _
  exact ⟨fun g b hb => (g b (all b)).resolve_left (not_not.mpr hb),
    fun g b _ => or_iff_not_imp_left.mpr (fun nn => g b (not_not.mp nn))⟩

theorem word_correct (all : ∀ a, a ∈ u) (p : Option α) (r : α → Int) (w : List α) :
    checkWord u h tie p r w = true ↔ Run (table h tie) p r w := by
  induction w generalizing p r with
  | nil => simp [checkWord,Run]
  | cons a w ih => rw [checkWord,Run,Bool.and_eq_true,choice_correct u h tie all,ih]

theorem power_correct (all : ∀ a, a ∈ u) (p : Option α) (r : α → Int) (w : List α) (n : Nat) :
    checkPower u h tie p r w n = true ↔ Test (table h tie) p r w n := by
  match n with
  | 0 | 1 | 2 | _+3 => simp [checkPower,Test,word_correct u h tie all,and_assoc]

theorem checkTrace_correct (all : ∀ a, a ∈ u) (p : Option α) (r : α → Int) (c : Code α) :
    checkTrace u h tie p r c = true ↔ Tests (table h tie) p r c := by
  induction c generalizing p r with
  | nil => simp [checkTrace,Tests]
  | cons f c ih =>
    obtain ⟨w,n⟩ := f
    cases n with
    | zero => exact ih _ _
    | succ n => rw [checkTrace,Tests,Bool.and_eq_true,power_correct u h tie all,ih]

/-- Both ordinary feasibility and greedy steps are checked without
visiting all copies. The comparison data form a separate input. -/
def check (L : α → Nat) (t : Nat) (c : Code α) : Bool :=
  verify u L t c && checkTrace u h tie none (fun a => L a) c

theorem check_correct (all : ∀ a, a ∈ u) (L : α → Nat) (t : Nat) (c : Code α) :
    check u h tie L t c = true ↔ Fits L (decode c) ∧ jumps (decode c) = t ∧
      Tests (table h tie) none (fun a => L a) c := by
  rw [check,Bool.and_eq_true,verify_iff _ all,checkTrace_correct _ _ _ all,and_assoc]

open Priority

/-- There are offsets and a Boolean table for which the executable
checker recognizes exactly the GreedLex outputs with the specified
counts and score. This includes at least one optimal output. -/
theorem checked_traces [DecidableLE (Label α)] (all : ∀ a, a ∈ u)
    {L : α → Nat} (w : List α) (ok : Fits L w) :
    ∃ h tie r sig, Offsets L h w ∧ Sequential r (number w) sig ∧
      (∃ c t, check u h tie L t c = true) ∧
      (∀ c t, check u h tie L t c = true ↔ Fits L (decode c) ∧ jumps (decode c) = t ∧
        Greedy r none (number (decode c))) ∧
      (∀ c t, check u h tie L t c = true → ∀ v, Fits L v → jumps v ≤ t) := by
  obtain ⟨H,r,sig,o,s,⟨z,hz,gz⟩,spec⟩ := exact_traces w ok
  let B := fun b a => decide (r (label b (H a - H b)) ≤ r (label a (H b - H a)))
  have eq : table H B = keys H r := by
    simp [table,B,keys]
  have exact_check (c t) : check u H B L t c = true ↔ Fits L (decode c) ∧
      jumps (decode c) = t ∧ Greedy r none (number (decode c)) := by
    rw [check_correct _ _ _ all,eq]
    exact and_congr_right (fun hc => and_congr_right (fun _ => (spec c hc).1))
  refine ⟨H,B,r,sig,o,s,⟨[(z,1)],jumps z,(exact_check _ _).mpr ?_⟩,exact_check,?_⟩
  · simpa [copies] using (show Fits L z ∧ jumps z = jumps z ∧ Greedy r none (number z) from
      ⟨hz,rfl,gz⟩)
  intro c t pass v hv
  obtain ⟨hc,sc,gr⟩ := (exact_check c t).mp pass
  have bound := (spec c hc).2 ((spec c hc).1.mpr gr) v hv
  rw [scan_eq] at bound
  exact bound.trans sc.le

end CompressedJump.Batch
