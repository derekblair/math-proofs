import MathProofs.ATSPCore.RowsOfBits

/-! One transition reader for all physical cuts. It scans the pin row,
checks the two pending lists and copies the signed price or a missing word. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

open Packing

def fetch (data : RoadPort V b → Bool) (x y : V) (w : ℕ) : Scalar w
  | none => true
  | some i => data (x,y,.inr ⟨min i.val (b+1),Nat.lt_succ_of_le (min_le_right ..)⟩)

lemma fetch_value (d : Roads V I b) (x y : V) (w : ℕ) :
    fetch (roadInput d) x y w = packed w (some (d.N.price x y)) := by
  have e : Safe (b+1) (some (d.N.price x y)) := Chip.fit_of_bound (d.rate.2 x y).1
  rw [← extended e]
  funext i
  cases i <;> rfl

def comparison (n : ℕ) := 1+(4*n+2+(n*(8*n+8)+2)+3)+3
def readCost (n w : ℕ) := comparison n + w + 6

variable [Fintype V]
local notation "n₀" => Fintype.card V

lemma keyLength (P : Parts V) (z : Place P) : z.val.length ≤ n₀ := by
  obtain ⟨⟨i,x⟩,_,e⟩ := mem_image.mp z.property
  rw [← e]
  have h (l : List V) : (pending l (x.map Subtype.val)).length = l.length := by
    cases l <;> simp [pending,initial]
  rw [h,List.length_drop]
  exact (Nat.sub_le ..).trans ((length_toList _).le.trans (card_le_univ _))

def permit (data : RoadPort V b → Bool) (T : Finset V) (s y : V) : Run Bool :=
  Run.pre 1 1 (if y ∈ T then
    allBits (fun i => !data (s,i,.inl true) || oneHot y i) univ.toList
    else ⟨true,1,1⟩)

lemma permit_ok (d : Roads V I b) (T : Finset V) (s y : V) :
    Checks (permit (roadInput d) T s y) (y ∈ T → Pair d.pins s y) (4*n₀+2) := by
  by_cases e : y ∈ T
  · have h := allBits_ok (fun i => !roadInput d (s,i,.inl true) || oneHot y i) univ.toList
    rw [length_toList,card_univ] at h
    simp only [permit,e,ite_true,Run.pre,true_implies]
    refine ⟨h.valid.trans ?_,by dsimp only; have := h.cost; omega,by dsimp only; have := h.room; omega⟩
    simp [Pair,roadInput,oneHot,imp_iff_not_or]
  simp only [permit,e,ite_false,Run.pre]
  exact ⟨by simp,by dsimp only; omega,by dsimp only; omega⟩

def permitted (data : RoadPort V b → Bool) (T : Finset V) (s x y : V)
    (l r : List (V × V)) :=
  conjunction ⟨data (x,y,.inl false),1,1⟩ (conjunction (permit data T s y)
    (Run.pre 1 1 (keyCheck r (advance T s y l))))

def readStep (w : ℕ) (data : RoadPort V b → Bool) (T : Finset V) (l : List (V × V))
    (y : V) (r : List (V × V)) :=
  match l with
  | [] => literal w none
  | (s,x)::t => (permitted data T s x y t r).seq 1 fun good =>
    Run.pre 1 1 (if good then ⟨fetch data x y w,w+2,w+2⟩ else literal w none)

lemma permit_step (d : Roads V I b) (T : Finset V) (s x y : V) (l r : List (V × V))
    (hr : r.length ≤ n₀) :
    Checks (permitted (roadInput d) T s x y l r)
      (d.N.direct x y ∧ (y ∈ T → Pair d.pins s y) ∧ r = advance T s y l) (comparison n₀) := by
  have a : Checks ⟨roadInput d (x,y,.inl false),1,1⟩ (d.N.direct x y) 1 :=
    ⟨by simp [roadInput],le_rfl,le_rfl⟩
  have k := key_ok r (advance T s y l)
  have u := Nat.mul_le_mul_right (8*n₀+8) hr
  apply a.both
  apply (permit_ok d T s y).both
  exact ⟨k.valid,by dsimp [Run.pre]; have := k.cost; omega,
    by dsimp [Run.pre]; have := k.room; omega⟩

end ATSPCore.Meter
