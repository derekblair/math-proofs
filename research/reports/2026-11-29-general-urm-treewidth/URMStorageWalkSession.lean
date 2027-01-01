import URMStorageWalkUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
open Routing
open Memory.Frame (marks marks_succ)
variable {n m : ℕ}

def walkReply (js q d : List Bool) (z : Boot) (a : Request) (e : Bill) : Answer × Bill :=
  let y := match a with
    | .unrank i => walkUnrank js z.next q d i e
    | .rank x => walkRank js z.next q d x e
  (⟨z.answer,some y.1.bits,y.1.paid⟩,y.2)

theorem walkReply_spec (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (out : List Bool) (q d : Bus m) (a : Question m) (e : Bill) (ok : covered e p) :
    let z := Boot.mk out (context w k r t b p)
    let y := walkReply (marks m) (List.ofFn q) (List.ofFn d) z (request a) e
    y.1 = Raw.reply (marks m) (List.ofFn q) (List.ofFn d) z (request a) ∧ covered y.2 y.1.paid := by
  cases a with
  | unrank i =>
    obtain ⟨saved,cost⟩ := walkUnrank_spec w k r t b p q d i e ok
    refine ⟨?_,cost⟩
    simp only [walkReply,request,Raw.reply,saved]
  | rank x =>
    obtain ⟨saved,cost⟩ := walkRank_spec w k r t b p q d x e ok
    refine ⟨?_,cost⟩
    simp only [walkReply,request,Raw.reply,saved]

/-- Both length measurements use forks whose second output
is unary. The retained force bits initialize either walk. -/
def walkScreen (bs input force : List Bool) : Screen :=
  let b := Spindle.projectFork (Spindle.ForkStep.execute .one ⟨force,[]⟩ [] [] [])
  let c := scoreMarks bs b.made
  let d := expand c.first c.second
  let e := Spindle.projectFork (Spindle.ForkStep.execute .one ⟨input,[]⟩ [] [] [])
  let f := cancel d.bank e.made [] 0
  let u := checkGuard f.first e.kept false 0
  let p := 4*b.kept.length+b.extra+c.cost+d.work+e.extra+f.cost+(5*u.reads+1)
  ⟨b.kept,{d with bank := f.second},u,p⟩

theorem walkScreen_eq (bs input force : List Bool) :
    walkScreen bs input force = screenBits bs input force := by
  simp only [walkScreen,Spindle.ForkStep.execute_one,Spindle.fork_measure,screenBits]

/-- Rejection pays only for screening and the disabled cell.
Otherwise carry the setup and marker charges into the first play. -/
def runBits (bs t input force permit k : List Bool) (a : Request) : Answer × Bill :=
  let u := walkScreen bs input force
  if u.check.bad then
    let p := u.work+rejectWork u.info.exponent.length u.info.edges.length
    (⟨disabled u.info,none,p⟩,⟨p,0⟩)
  else
    let z := walkBoot u.info t u.check.bank k (u.work+markerWork u.info.edges.length)
    walkReply u.info.decisions u.force permit z.1 a z.2

theorem runBits_spec (B g : ℕ) (x : Dense.Streams m) (k : Bus (m+1)) (a : Question m)
    (input : x.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : x.tape.length = tapeBits (Nat.log 2 m+1+B) m x.steps) :
    let z := Storage.runBits (marks B) x.tape x.input (List.ofFn x.force) (List.ofFn x.permit)
        (List.ofFn k) (request a)
    z.1 = Raw.runBits (marks B) x.tape x.input (List.ofFn x.force) (List.ofFn x.permit)
        (List.ofFn k) (request a) ∧ covered z.2 z.1.paid := by
  cases h : (HeadTape.screen g x.input false).1 with
  | true =>
    simp [covered,Storage.runBits,walkScreen_eq,Raw.runBits,screenBits_eq B g x.input x.force input,h]
  | false =>
    let n := Nat.log 2 m+1+B
    let b := (HeadTape.screen g x.input false).2
    let p := setup B n m g+markerWork m
    let y := (evaluate n m x.steps x.tape b).out.value
    have first := walkBoot_spec x.tape b k p code
    have result := boot_eq x.tape b k p code
    dsimp only [p,n,b] at first result
    simp only [Storage.runBits,walkScreen_eq,Raw.runBits,screenBits_eq B g x.input x.force input,h,
      Bool.false_eq_true,if_false,masks,decisions_eq,first.1,result]
    exact walkReply_spec y.data.objective k x.steps x.tape b (p+reserve n m x.steps)
      (record (cellLayout n m) y) x.force x.permit a _ first.2

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkReply_spec
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.walkScreen_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.runBits_spec
