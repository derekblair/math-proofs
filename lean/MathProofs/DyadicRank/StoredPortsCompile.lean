import MathProofs.DyadicRank.StoredPortsTurn
import MathProofs.DyadicRank.StoredDispatchCompile
import MathProofs.DyadicRank.StoredFlatHost

/-! Consume the two views of each split before either child. Passing
the unread suffix to the second child avoids an index or a search for
the end of the first subtree. The agreement proof allows any suffix. -/
noncomputable section
namespace DyadicRank.StoredPorts
open StoredJet (Site)
open StoredBuild (Lists Carry)
open StoredDispatch (Source Work)
open StoredNet (Net plus)
open StoredFlat (panels)
open Route (Tables)
variable {n p : ℕ}

def compile (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n) :
    ℕ → List (Fin n) → List (View n) → ℕ → Carry n (Site n p) → Work →
      (Net (Site n p) Unit × Work × ℕ) × List (View n)
  | 0, _, ts, _, _, x => ((StoredNet.scalar (.lit 0),x,0),ts)
  | h+1, vs, P::Q::ts, k, C, x =>
    let a := turn D b q r f B P Q (left vs) (right vs) k C x
    let c := turn D b q r f B Q P (right vs) (left vs) k C a.2.1
    let l := compile D b q r f B h (left vs) ts a.1.next a.1.carry c.2.1
    let u := compile D b q r f B h (right vs) l.2 c.1.next c.1.carry l.1.2.1
    let t := (∑ y ∈ vs.toFinset, StoredBuild.width B y)*(StoredStream.width n+1)
    let g := (t+t)*(p*(a.1.span+c.1.span))
    let v := plus (plus (plus l.1.1 u.1.1) a.1.body) c.1.body
    ((v,u.1.2.1,l.1.2.2+u.1.2.2+a.2.2+c.2.2+g),u.2)
  | _+1, _, ts, _, _, x => ((StoredNet.scalar (.lit 0),x,0),ts)

set_option maxHeartbeats 1600000 in
theorem compile_eq (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (h : ℕ) (vs : List (Fin n)) (T : Tables n h) (tail : List (View n))
    (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    compile D b q r f B h vs ((panels n h T).map view ++ tail) k C x =
      (StoredDispatch.compile D b q r f B h vs T k C x,tail) := by
  induction h generalizing vs tail k C x with
  | zero => rfl
  | succ h ih =>
    simp only [panels,List.map_cons,List.map_append,List.cons_append,List.append_assoc,
      compile,turn_eq,ih,StoredDispatch.compile,StoredStream.paths_eq]

end DyadicRank.StoredPorts
