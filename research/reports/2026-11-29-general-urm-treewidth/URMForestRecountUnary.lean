import URMForestRankCheck
import URMSurvivors

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
open URMChoice
open URMForestLift.Reduction.Output (Entry Projection)
variable {b n m : ℕ} {R : Type} [CommRing R]

/-- Forget starts with the old terminal still exposed. An edge adds
at most a copy of an endpoint rank. Both use the child's live count. -/
theorem unary_loss (s : Row b n m) {z : Entry b} {K : Finset ℕ}
    (h : Projection z (liveRanks s) K) :
    pinCount (Program.key z.2.2.1).2.2 ≤ pinCount s ∧
    z.2.2.2 = (-1 : ℤ)^(pinCount s - pinCount (Program.key z.2.2.1).2.2) := by
  have hk : pinCount (Program.key z.2.2.1).2.2 = K.card := h.count
  rw [hk,← liveRanks_card s]
  exact ⟨Finset.card_le_card h.subset,h.sign⟩

def unaryFinish (s : Row b n m) (delta : ℤ) (factor : R) (z : Entry b) :
    State b × Value R :=
  let u := Program.key z.2.2.1
  (u,delta,(↑((-1 : ℤ)^(pinCount s - pinCount u.2.2)) : R) * factor)

theorem unary_rows (s : Row b n m) (K : Finset ℕ) (delta : ℤ) (factor : R)
    (o : Option (Entry b)) (proj : ∀ z, o = some z → Projection z (liveRanks s) K) :
    o.toList.map (unaryFinish s delta factor) =
      o.toList.map (Program.finish delta factor) := by
  cases o with
  | none => rfl
  | some z =>
    change [unaryFinish s delta factor z] = [Program.finish delta factor z]
    simp only [unaryFinish,Program.finish,(unary_loss s (proj z rfl)).2]

def recountForget (R : Type) [CommRing R] (x : Fin b) (u : State b) : Rows (State b) R :=
  (dropTrial u.2.2 x).value.toList.map (unaryFinish u.2.2 0 (1 : R))

theorem recount_forget (R : Type) [CommRing R] (x : Fin b) :
    recountForget R x = Program.forget (R := R) x := by
  funext u
  rw [recountForget,dropTrial_eq,Program.forget]
  exact unary_rows u.2.2 (Forget.remaining u.2.2 x) 0 (1 : R)
    (Forget.branch u.2.2 x) (fun _ hz => Forget.projection _ _ hz)

def edgeRows (s : Row b n m) (x y : Fin b) (take : Bool) (delta : ℤ) (factor : R) :=
  (edgeTrial s x y take).value.toList.map (unaryFinish s delta factor)

theorem edge_rows (s : Row b n m) (x y : Fin b) (take : Bool) (delta : ℤ) (factor : R) :
    edgeRows s x y take delta factor =
      (Edge.branch s x y take).toList.map (Program.finish delta factor) := by
  rw [edgeRows,edgeTrial_eq]
  exact unary_rows s (Edge.remaining s x y take) delta factor
    (Edge.branch s x y take) (fun _ hz => Edge.projection _ _ _ _ hz)

/-- Preserve the two mask decisions and the selected factor separately
from the sign, including the unselected skip on inactive endpoints. -/
def recountEdge (X : R) (x y : Fin b) (req allow : Bool) (w : ℤ) (u : State b) :=
  (if req then [] else edgeRows u.2.2 x y false 0 (1 : R)) ++
  (if allow then edgeRows u.2.2 x y true w (-X) else [])

theorem recount_edge (X : R) (x y : Fin b) (req allow : Bool) (w : ℤ) :
    recountEdge X x y req allow w = Program.edge X x y req allow w := by
  funext u
  simp only [recountEdge,Program.edge,edge_rows]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.unary_loss
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.unary_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_forget
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.edge_rows
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.Forest.RankCheck.recount_edge
