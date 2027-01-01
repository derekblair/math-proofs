import MathProofs.DyadicRank.StoredPathInstall
import MathProofs.DyadicRank.StoredPortsCompile
import MathProofs.DyadicRank.StoredSinkDriverFamily

/-! Build the source producer from the measured decision at this
prime. The two alternatives have different wiring, even at a tie. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredJet (Site)
open StoredBuild (Lists Carry Col)
open StoredDispatch (Source Work)
open StoredPorts (View turn)
open StoredSink (Circuit)
variable {n p : ℕ}

def wireBody (D b q : ℕ) [Fact q.Prime] (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (k : ℕ) (x y i : ℕ × ℕ) :
    Circuit (StoredIssue.byCount D b q s t a k x y i).1 := by
  dsimp only [StoredIssue.byCount]
  refine Circuit.bind (Circuit.table _) ?_
  split
  · exact Circuit.scalar _
  · unfold StoredNet.moments StoredNet.Moment.pair StoredNet.Moment.shore
    refine Circuit.seq (Circuit.both ?_ ?_) (Circuit.table _)
    · exact (Circuit.table _).seq (Circuit.grid q b _ _ _ _)
    · exact (Circuit.table _).seq (Circuit.grid q b _ _ _ _)

def wire (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (P Q : View n) (xs ys : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    Circuit (turn D b q r f B P Q xs ys k C x).1.body := by
  dsimp only [turn,StoredIssue.rectangle]
  exact wireBody D b q _ _ _ _ _ _ _

end DyadicRank.StoredPath
