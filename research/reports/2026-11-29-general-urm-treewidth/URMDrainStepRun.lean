import URMDrainStep

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
open Forest.Stream.Returns (Head getBit)

/-- The shuttle measure decreases until the last pass. Outside
the shuttle count unread bits and one stop per remaining head. -/
def rank : State → ℕ
  | .active x => Shuttle.rank .subtract x
  | _ => 0

def pending : State → ℕ
  | .first l r t => l.live.length+r.live.length+t.live.length+3
  | .second l _ t => l.live.length+t.live.length+2
  | .active x => x.left.live.length+1
  | .halt .. => 0

theorem step_lt {x y : State} {p : ℕ} (go : step x = some (p,y)) :
    rank y < rank x ∨ (rank y = rank x ∧ pending y < pending x) := by
  cases x with
  | halt => cases go
  | first l r t =>
    obtain ⟨xs,f⟩ := r
    cases xs <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,pending,List.length_cons,List.length_nil] <;> omega
  | second l r t =>
    obtain ⟨xs,f⟩ := t
    cases xs <;> simp only [step,getBit] at go <;> cases go <;>
      simp only [rank,pending,clearLeft,Shuttle.rank,List.length_cons,List.length_nil] <;> omega
  | active x =>
    cases e : Shuttle.step .subtract x with
    | some pair =>
      obtain ⟨q,v⟩ := pair
      simp only [step,e] at go
      cases go
      exact Or.inl (Shuttle.step_lt e)
    | none =>
      obtain ⟨pc,⟨xs,f⟩,r,t⟩ := x
      cases xs <;> simp only [step,e,getBit] at go <;> cases go <;>
        simp only [rank,pending,clearLeft,Shuttle.rank,List.length_cons,List.length_nil] <;> omega

def run (x : State) (j p : ℕ) : State × ℕ × ℕ :=
  match go : step x with
  | none => (x,j,p)
  | some (a,y) => run y (j+1) (p+a)
termination_by (rank x,pending x)
decreasing_by
  change Prod.Lex (· < ·) (· < ·) (rank y,pending y) (rank x,pending x)
  rcases step_lt go with lt | ⟨eq,lt⟩
  · apply Prod.Lex.left
    exact lt
  · rw [eq]
    apply Prod.Lex.right
    exact lt

theorem Path.run_eq {x y : State} {j p : ℕ} (tr : Path x j p y)
    (stop : step y = none) (i q : ℕ) :
    run x i q = (y,i+j,q+p) := by
  revert i q
  revert stop
  induction tr with
  | nil =>
    intro stop i q
    rw [run]
    simp only [stop,add_zero]
  | cons go _ ih =>
    intro stop i q
    rw [run]
    simp only [go]
    rw [ih stop,add_assoc,add_assoc]

theorem run_compare (l r : Head) (k : List Bool) :
    let v := pairHeads .subtract l r k true
    let z := Spindle.drain v.left
    run (start l r k) 0 0 = (.halt v.carry z.1 v.right v.temp,
      12*l.live.length+2+(v.left.live.length+1),v.work+z.2) := by
  simpa only [zero_add] using (compare_path l r k).run_eq rfl 0 0

def result : State → Bool
  | .halt c .. => c
  | _ => false

def word (xs ys : List Bool) : Bool × ℕ :=
  let z := run (start ⟨xs,[]⟩ ⟨ys,[]⟩ []) 0 0
  (result z.1,z.2.2)

theorem word_eq (xs ys : List Bool) :
    word xs ys =
      let v := Shuttle.word .subtract xs ys true
      (v.carry,v.work+(Spindle.drain ⟨v.bits,[]⟩).2) := by
  rw [word,run_compare,Shuttle.word_eq]
  let v := pairHeads .subtract ⟨xs,[]⟩ ⟨ys,[]⟩ [] true
  change (v.carry,v.work+(Spindle.drain v.left).2) =
    (v.carry,v.work+(Spindle.drain ⟨v.left.live,[]⟩).2)
  rw [(Spindle.drain_eq v.left).2.1,(Spindle.drain_eq ⟨v.left.live,[]⟩).2.1]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.step_lt
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.Path.run_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.run_compare
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.DrainStep.word_eq
