import MathProofs.ATSPCore.PathSetup
import MathProofs.ATSPCore.Widen

/-! Simultaneous space and time for pricing a *fixed* row prescription
and path pin set. All numeric and pin data arrive through Boolean ports.
The physical layout is static. The path work can be shared by several
prescriptions in the outer minimum. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset
variable {V I : Type} [Fintype V] [Fintype I] {b k : ℕ}

def combinedWidth (n b : ℕ) := joinedWidth (Chip.width n (b+1)) (pathWidth n b)

def pairTime (n a b calls : ℕ) := Chip.matchFee n a b +
  (setupTicks n (pathWidth n b)+calls*pathFactor n b) + unitCost (combinedWidth n b)

def pairSpace (n a b k : ℕ) :=
  max (Chip.matchFee n a b) (setupTicks n (pathWidth n b)+(k+1)*pathFrame n b) +
    2*(combinedWidth n b+2)+unitCost (combinedWidth n b)

local notation "n" => Fintype.card V

structure PairCode (I : Type) (P : Parts V) (b : ℕ) where
  assignment : Chip.Matcher V I b
  builder : Builder P b (pathWidth n b)
  unit : Arithmetic (pathWidth n b)
  finalAdd : Arithmetic (combinedWidth n b)

def pairRun {P : Parts V} (c : PairCode I P b) (k : ℕ) (x : Chip.Port V I b → Bool)
    (y : RoadPort V b → Bool) :=
  together c.finalAdd (fire c.assignment x) (pathRun P c.builder c.unit k y)

theorem price_pair (I : Type) [Fintype I] (P : Parts V) (b : ℕ) :
    ∃ c : PairCode I P b, ∀ k, P.letters.card ≤ 2^k →
      ∀ (N : Network V I) (h : Bounded N (2^b)) (sq : P.R.card = P.U.card)
        (A : Finset I) (H : Finset V) (r : V → Option I) (t : V → V) (D : Finset (V × V)),
      Models (pairRun c k (Chip.pins ⟨N,P,A,H,r,t,sq,h⟩) (roadInput (I := I) ⟨N,D,h⟩))
        (Word.combine (Hungarian.solve P.R P.U (edgeCost N P A H r t)) (Stream.pathCost N P D k))
        (pairTime n (Fintype.card I) b (visits P k))
        (pairSpace n (Fintype.card I) b k) := by
  let _ : Emit.Enum V := ⟨Emit.Order.all V⟩
  let _ : Emit.Enum I := ⟨Emit.Order.all I⟩
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq I := Classical.decEq I
  obtain ⟨g,hg⟩ := build_table I P b (pathWidth n b)
  refine ⟨⟨Chip.matchNet V I b,g,arithmetic _,arithmetic _⟩,fun k size N h sq A H r t D => ?_⟩
  exact combined (arithmetic _) (Chip.match_program ⟨N,P,A,H,r,t,sq,h⟩)
    (path_resources I hg (arithmetic _) ⟨N,D,h⟩ size)

end ATSPCore.Circuit
