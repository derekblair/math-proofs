import URMDecisionUp

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
open Routing
open Memory.Frame (marks marks_succ)
open Forest.Stream.Returns (Head putBit getBit)

variable {n m : ℕ}

def decisionCost : Question m → ℕ
  | .unrank _ => downPrice m
  | .rank _ => upPrice m

def answer (js q d : List Bool) (z : Boot) (a : Request) (e : Bill) : (Answer × Bill) × ℕ :=
  let y := match a with
    | .unrank i => unrank js z.next q d i e
    | .rank x => rank js z.next q d x e
  ((⟨z.answer,some y.1.1.bits,y.1.1.paid⟩,y.1.2),y.2)

theorem answer_eq (w : Bus (n+1)) (k : Bus (m+1)) (r : ℕ) (t b : List Bool)
    (p : ℕ) (out : List Bool) (q d : Bus m) (a : Question m) (e : Bill) :
    let z := Boot.mk out (context w k r t b p)
    answer (marks m) (List.ofFn q) (List.ofFn d) z (request a) e =
      (walkReply (marks m) (List.ofFn q) (List.ofFn d) z (request a) e,decisionCost a) := by
  cases a <;> simp only [answer,request,unrank_eq,rank_eq,walkReply,decisionCost]

/-- No marker is opened if screening fails. The old marker
allowance is retained on the first counter for comparison. -/
def run (bs t input force permit k : List Bool) (a : Request) : (Answer × Bill) × ℕ :=
  let u := walkScreen bs input force
  if u.check.bad then
    let p := u.work+rejectWork u.info.exponent.length u.info.edges.length
    ((⟨disabled u.info,none,p⟩,⟨p,0⟩),0)
  else
    let z := walkBoot u.info t u.check.bank k (u.work+markerWork u.info.edges.length)
    answer u.info.decisions u.force permit z.1 a z.2

def quoteWork (g : ℕ) (x : Dense.Streams m) (a : Question m) :=
  if (HeadTape.screen g x.input false).1 then 0 else decisionCost a

theorem run_eq (B g : ℕ) (x : Dense.Streams m) (k : Bus (m+1)) (a : Question m)
    (input : x.input.length = g+bankSize (Nat.log 2 m+1+B) m)
    (code : x.tape.length = tapeBits (Nat.log 2 m+1+B) m x.steps) :
    run (marks B) x.tape x.input (List.ofFn x.force) (List.ofFn x.permit)
      (List.ofFn k) (request a) =
      (Storage.runBits (marks B) x.tape x.input (List.ofFn x.force) (List.ofFn x.permit)
        (List.ofFn k) (request a),quoteWork g x a) := by
  cases h : (HeadTape.screen g x.input false).1 with
  | true =>
    simp only [run,Storage.runBits,walkScreen_eq,screenBits_eq B g x.input x.force input,
      quoteWork,h,if_true]
  | false =>
    let n := Nat.log 2 m+1+B
    let b := (HeadTape.screen g x.input false).2
    let p := setup B n m g+markerWork m
    have first := (walkBoot_spec x.tape b k p code).1
    have result := boot_eq x.tape b k p code
    dsimp only [p,n,b] at first result
    simp only [run,Storage.runBits,walkScreen_eq,screenBits_eq B g x.input x.force input,
      quoteWork,h,Bool.false_eq_true,if_false,masks,decisions_eq,first,result,answer_eq]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.answer_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Sequential.Serial.Ribbon.Raw.Storage.Decision.run_eq
