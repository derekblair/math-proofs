import MathProofs.ATSPCore.Prescribe
import MathProofs.ATSPCore.Routes

/-! The tree bit gates a whole row search and a single path run. The
path calculation is outside the minimum over row prescriptions. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def bothCap (b t p : ℕ) := t+p+(2*(b+2)+unitCost b)

lemma plus_ok {r : Run (Scalar b)} {s : Run (Scalar k)} {x y : Option ℤ}
    (c : Arithmetic (joinedWidth b k)) (pos : 1 ≤ w)
    (h : FitsRun r x w t) (g : FitsRun s y w p) :
    FitsRun (together c r s) (Word.combine x y) w (bothCap (joinedWidth b k) t p) := by
  apply (combined c h g).mono
  · rw [bothCap,mul_add,mul_add w t]
    exact Nat.add_le_add_left ((Nat.le_add_left ..).trans (factor pos _)) _
  unfold bothCap
  omega

def pinCap (n a b L k : ℕ) :=
  guardCap (outWidth n b) (Guard.guardFee n a)
    (bothCap (outWidth n b) (assignCap n a b L) (routeCap n b k))

lemma rows_pos : 1 ≤ rowsWeight n a L := Nat.one_le_pow _ _ (by omega)

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (P : Parts V) (A : Finset I)
  (W : Finset (I × I)) (B : Finset (V × V))

lemma start_mem (k : ℕ) : start V I ∈ settings V I k :=
  sequence_mono (Nat.zero_le k) (by simp [sequenceSet,start])

def pricePins (k : ℕ) :=
  filtered (examine c P A W B (start V I)) false
    (together c.big (assign c j P A W B)
      (route P c.path k (roadInput (I := I) (b := b) ⟨j.N,B,j.bound⟩)))

def pinsValue (k : ℕ) (L : ℕ) :=
  if Stream.treeTest P A W B then
    Word.combine (Stream.assign j.N P A W B L) (Stream.pathCost j.N P B k)
  else none

variable {P A W B}

theorem pricePins_ok (sq : P.R.card = P.U.card)
    (hw : W ∈ smallSets (I × I) (A.card-1)) (hb : B ∈ smallSets (V × V) W.card)
    (size : P.letters.card ≤ 2^k) (pos : 1 ≤ w) (count : visits P k ≤ w) :
    FitsRun (pricePins c j P A W B k) (pinsValue j P A W B k L)
      (rowsWeight N₀ A₀ L*w) (pinCap N₀ A₀ b L k) := by
  obtain ⟨tree,_,t,p⟩ := c.guards ⟨P,A,W,B,start V I,hw,hb,start_mem _⟩
  have hw' : 1 ≤ rowsWeight N₀ A₀ L*w := positive_mul rows_pos pos
  apply filtered_ok tree t p hw'
  intro _
  have a := assign_ok c j sq hw hb
  have z := route_ok P c.path (⟨j.N,B,j.bound⟩ : Roads V I b) size pos count
  exact plus_ok c.big hw' (a.lift (Nat.le_mul_of_pos_right _ pos) le_rfl)
    (z.lift (factor rows_pos _) le_rfl)

end ATSPCore.Meter
