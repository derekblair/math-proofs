import MathProofs.ATSPCore.StateSlots

/-! Generate transitions inside the run on a cut. The table and one
recursive path stack coexist. No circuit indexed by the cut is required. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

open Packing

def cellCount (n : ℕ) := (n+1)*(n+1)*(n*((n+1)*(n+1)))
def buildCost (n b : ℕ) := tableCap (cellCount n) (pathWidth n b) (readCost n (pathWidth n b))
def routeCap (n b k : ℕ) := buildCost n b + (pathFactor n b+(k+1)*pathFrame n b)

variable [Fintype V]
local notation "n₀" => Fintype.card V

abbrev Index (P : Parts V) := Place P × V × Place P

lemma indexCount (P : Parts V) : Fintype.card (Index P) ≤ cellCount n₀ := by
  simp only [Index,Fintype.card_prod]
  exact Nat.mul_le_mul (state_limit P) (Nat.mul_le_mul_left _ (state_limit P))

def indexOrder (P : Parts V) :=
  (positions P).prodCongr ((Equiv.refl V).prodCongr (positions P))

def indices (P : Parts V) : List (Index P) :=
  univ.toList.map (indexOrder P)

lemma indices_length (P : Parts V) : (indices P).length = Fintype.card (Index P) := by
  rw [indices,List.length_map,length_toList,card_univ,Fintype.card_congr (indexOrder P)]

lemma indices_full (P : Parts V) (i : Index P) : i ∈ indices P :=
  List.mem_map.mpr ⟨(indexOrder P).symm i,by simp,(indexOrder P).apply_symm_apply i⟩

def layout (P : Parts V) (data : RoadPort V b → Bool) :=
  tabulate (fun i : Index P =>
    readStep (pathWidth n₀ b) data P.sinks i.1.val i.2.1 i.2.2.val) (indices P)

theorem layout_ok (P : Parts V) (d : Roads V I b) :
    let z := layout P (roadInput d)
    (∀ x y r, z.value (x,y,r) = encodeStep _ (step d.N P.sinks d.pins) x y r) ∧
    z.ticks ≤ buildCost n₀ b ∧ z.peak ≤ buildCost n₀ b := by
  let f := fun i : Index P =>
    readStep (pathWidth n₀ b) (roadInput d) P.sinks i.1.val i.2.1 i.2.2.val
  have h (i : Index P) := read_ok d P (pathWidth n₀ b) i.1 i.2.1 i.2.2
  obtain ⟨v,c,p⟩ := table_cost (f := f) (fun i => (h i).2) (indices P)
  rw [indices_length] at c p
  have le : tableCap (Fintype.card (Index P)) (pathWidth n₀ b) (readCost n₀ (pathWidth n₀ b)) ≤
      buildCost n₀ b := Nat.add_le_add_left (Nat.mul_le_mul_right _ (indexCount P)) _
  exact ⟨fun x y r => (v (x,y,r) (indices_full P _)).trans (h (x,y,r)).1,c.trans le,p.trans le⟩

def route (P : Parts V) (u : Arithmetic (pathWidth n₀ b)) (k : ℕ)
    (data : RoadPort V b → Bool) :=
  (layout P data).seq (buildCost n₀ b) fun f =>
    evaluate u n₀ (fun x y z => f (x,y,z)) k P.letters
      (beginState P.exits.toList _) (endState ..)

theorem route_ok (P : Parts V) (u : Arithmetic (pathWidth n₀ b)) (d : Roads V I b)
    (size : P.letters.card ≤ 2^k) (pos : 1 ≤ w) (count : visits P k ≤ w) :
    FitsRun (route P u k (roadInput d)) (Stream.pathCost d.N P d.pins k) w (routeCap n₀ b k) := by
  obtain ⟨v,c,p⟩ := layout_ok P d
  have z := path_bill d.rate P d.pins u size
  have eq : (fun x y r => (layout P (roadInput d)).value (x,y,r)) =
      encodeStep _ (step d.N P.sinks d.pins) :=
    funext fun x => funext fun y => funext fun r => v x y r
  simp only [route,Run.seq,eq]
  refine ⟨z.value,z.safe,?_,?_⟩
  · rw [routeCap,Nat.mul_add,Nat.mul_add w (pathFactor ..)]
    exact Nat.add_le_add (c.trans (factor pos _))
      ((z.work.trans (Nat.mul_le_mul_right _ count)).trans (Nat.le_add_right ..))
  exact max_le (p.trans (Nat.le_add_right ..))
    (Nat.add_le_add_left (z.liveBits.trans (Nat.le_add_left ..)) _)

end ATSPCore.Meter
