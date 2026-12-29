import MathProofs.DyadicRank.StoredWordMask
import MathProofs.DyadicRank.StoredBuildStencils

/-! One directory tests the left shore and the opposite directory
tests the right. The same filtered incoming projection is available
to a child and to the crossing rectangle. -/
noncomputable section
namespace DyadicRank.StoredStream
open StoredBuild (Lists Col Carry applyRow)
open Route (Panel Input panel)
variable {n : ℕ} {I : Type}

def send (B : Lists n) (P : Panel n) (w : Col n I) : Carry n I :=
  fun z => w.map fun a =>
    (fun x => applyRow (select P (B.rows x)).1 z a.1,a.2)

def receive (B : Lists n) (P : Panel n) (w : Col n I) : Carry n I :=
  fun z => w.map fun a =>
    (a.1,fun y => applyRow (select P (B.cols y)).1 z a.2)

def lower (B : Lists n) (Q : Panel n) (C : Carry n I) (w : Col n I) : Carry n I :=
  fun z => C z ++ receive B Q w z

def across (B : Lists n) (P Q : Panel n) (C : Carry n I) (w : Col n I) : Carry n I :=
  fun z => C z ++ send B P w z ++ receive B Q w z

theorem lower_eq (B : Lists n) (N : Input n) (xs ys : List (Fin n))
    (C : Carry n I) (w : Col n I) :
    lower B (panel N ys xs).1 C w = StoredBuild.lower B ys.toFinset C w := by
  funext z
  simp only [lower,receive,select_eq,StoredBuild.lower,StoredBuild.incoming]

theorem across_eq (B : Lists n) (N : Input n) (xs ys : List (Fin n))
    (C : Carry n I) (w : Col n I) :
    across B (panel N xs ys).1 (panel N ys xs).1 C w =
      StoredBuild.across B xs.toFinset ys.toFinset C w := by
  funext z
  simp only [across,send,receive,select_eq,StoredBuild.across,
    StoredBuild.outgoing,StoredBuild.incoming]

end DyadicRank.StoredStream
