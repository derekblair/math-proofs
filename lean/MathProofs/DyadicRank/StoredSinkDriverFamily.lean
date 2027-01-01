import MathProofs.DyadicRank.StoredSinkCircuit
import MathProofs.DyadicRank.StoredNetFamily

/-! Instantiate the relocatable producer through the rectangle
decision and the full dyadic tree. An empty host issues only zero.
The nonempty case puts a copy of the field net in every free leaf. -/
noncomputable section
namespace DyadicRank.StoredSink.Circuit
open Route (Input)
open StoredJet (Site)
open StoredNet (Layout Branch GridBatch)
open StoredBuild (Col Carry Lists)
variable {n p : ℕ}

def square (X : Type) [Layout X] (q : ℕ) [Fact q.Prime] (b m : ℕ) :
    Circuit (StoredNet.square X q b m) := by
  induction m generalizing X with
  | zero =>
    rw [StoredNet.square]
    exact table _
  | succ m ih =>
    rw [StoredNet.square]
    exact ((table _).seq (ih (Branch X))).seq (table _)

def grid (q : ℕ) [Fact q.Prime] (b d z e : ℕ) (hd : 0 < d) :
    Circuit (StoredNet.grid q b d z e hd) := by
  unfold StoredNet.grid
  exact ((table _).seq (square (GridBatch d z e) q b (Nat.clog 4 d))).seq (table _)

def rectangle (q : ℕ) [Fact q.Prime] (b : ℕ) (s t : Finset (Fin n))
    (a : Fin p → Col n (Site n p)) (R : ℕ) (hr : 1 ≤ R) :
    Circuit (StoredNet.rectangle q b s t a R hr) := by
  unfold StoredNet.rectangle StoredNet.body
  refine bind (table _) ?_
  split
  · exact scalar _
  · unfold StoredNet.moments StoredNet.Moment.pair StoredNet.Moment.shore
    refine seq (both ?_ ?_) (table _)
    · exact (table _).seq (grid q b _ _ _ _)
    · exact (table _).seq (grid q b _ _ _ _)

def compile (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (B : Lists n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    Circuit (StoredNet.compile q b N B d vs k C) := by
  induction d generalizing vs k C with
  | zero =>
    rw [StoredNet.compile]
    exact scalar _
  | succ d ih =>
    rw [StoredNet.compile]
    refine plus (plus (plus (ih _ _ _) (ih _ _ _)) ?_) ?_
    · exact rectangle q b _ _ _ _ _
    · exact rectangle q b _ _ _ _ _

def builder (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Radix.PrimeTape.Entry) :
    Driver (StoredNet.builder n p b o N q).code :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  program (compile (p := p) q.val b N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => []))

def family (o : Order (Fin n)) (N : Input n) (p b : ℕ) (q : Radix.PrimeTape.Entry) :
    Driver (StoredNet.family o N p b q).code := by
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    have he : StoredNet.family o N p b q =
        (StoredNet.wrap a (StoredNet.builder (n+n) p b (StoredPad.order o)
          (StoredPad.hostList N a) q)).1 := by
      simp only [StoredNet.family,StoredNet.generate,dite_eq_left h,a]
    rw [he]
    exact Driver.wrap a (builder (StoredPad.order o) (StoredPad.hostList N a) p b q)
  · have he : StoredNet.family o N p b q = StoredPad.empty n p := by
      simp only [StoredNet.family,StoredNet.generate,dite_eq_right h]
    rw [he]
    exact Driver.empty n p

end DyadicRank.StoredSink.Circuit
