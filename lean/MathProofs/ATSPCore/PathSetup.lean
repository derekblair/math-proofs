import MathProofs.ATSPCore.Transitions

/-! Pay once per path instance to generate the transitions. Retain
the entire output of the setup circuit during the midpoint search. -/
noncomputable section
namespace ATSPCore.Circuit
open Finset Packing
open scoped Classical
variable {V I : Type} [Fintype V] {b k : ℕ}
local notation "n" => Fintype.card V

def pathRun (P : Parts V) (c : Builder P b (pathWidth n b)) (u : Arithmetic (pathWidth n b))
    (k : ℕ) (data : RoadPort V b → Bool) :=
  (fire c data).seq (Fintype.card (Cell P (pathWidth n b))) fun table =>
    evaluate u n (fun x v y i => table (x,v,y,i)) k P.letters
      (beginState P.exits.toList _) (endState ..)

theorem path_resources (I : Type) {P : Parts V} {c : Builder P b (pathWidth n b)}
    (h : Builds I c) (u : Arithmetic (pathWidth n b)) (d : Roads V I b)
    (size : P.letters.card ≤ 2^k) :
    Models (pathRun P c u k (roadInput d)) (Stream.pathCost d.N P d.pins k)
      (setupTicks n (pathWidth n b)+visits P k*pathFactor n b)
      (setupTicks n (pathWidth n b)+(k+1)*pathFrame n b) := by
  obtain ⟨e,t,p⟩ := h d
  have z := path_bill d.rate P d.pins u size
  have le : Fintype.card (Cell P (pathWidth n b)) ≤ setupTicks n (pathWidth n b) :=
    (table_size P _).trans (Nat.le_add_left ..)
  unfold pathRun Run.seq
  rw [e]
  exact ⟨z.value,z.safe,Nat.add_le_add t z.work,
    max_le (p.trans (Nat.le_add_right ..)) (Nat.add_le_add le z.liveBits)⟩

end ATSPCore.Circuit
