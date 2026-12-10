import Haar319ConcreteLower
import Haar319Reversal

namespace Haar319Matrix
open Haar319.Reversal
open Haar319.GraphBridge

def upperEntry (j : Fin 7) (u : genGroup) : F251 :=
  asMatrix u j.castSucc j.succ

def portWeight (j : Fin 7) (c : Fin 3) : F251 :=
  if c = 0 then 0 else chosenWeights c j.succ

theorem upperEntry_move (j : Fin 7) (pos : Bool) (u : genGroup) (c : Fin 3) :
    upperEntry j (realMove pos u c) =
      upperEntry j u + (if pos then portWeight j c else -portWeight j c) := by
  by_cases hz : c = 0
  · subst c
    cases pos <;> simp [realMove,portWeight,port]
  · cases pos
    · have h : asMatrix (u*(port c)⁻¹) * bidiag (chosenWeights c) = asMatrix u := by
        rw [← asMatrix_port_ne_zero c hz, ← asMatrix_mul]
        simp [mul_assoc]
      have e := ((right_inverse_iff _ _ _).mp h).2 j.castSucc j
      rw [(asMatrix_upper (u*(port c)⁻¹)).2 j.castSucc, one_mul] at e
      simpa [upperEntry,realMove,portWeight,hz,sub_eq_add_neg] using e
    · have e := right_succ (asMatrix u) (chosenWeights c) j.castSucc j
      rw [(asMatrix_upper u).2 j.castSucc, one_mul, ← asMatrix_port_ne_zero c hz, ← asMatrix_mul] at e
      simpa [upperEntry,realMove,portWeight,hz] using e

def aw (c : Fin 3) : Int := if c = 1 then 1 else 0
def bw (c : Fin 3) : Int := if c = 2 then 1 else 0
def weight (w : Int) (c : Fin 3) : Int := aw c + w*bw c

theorem two_port_weights (c : Fin 3) :
    portWeight 0 c = (weight 3 c : F251) ∧
    portWeight 1 c = (weight 5 c : F251) := by
  fin_cases c <;> decide

theorem binary_charge_bounds {P : Type} (f : P → Int)
    (hf : ∀ p, 0 ≤ f p ∧ f p ≤ 1) (l : List P) :
    -((l.length : Int)/2) ≤ charge f l ∧ charge f l ≤ ((l.length : Int)+1)/2 := by
  induction l with
  | nil => simp [charge]
  | cons p l ih =>
    simp only [charge, List.length_cons]
    have hh := hf p
    omega

theorem charge_linear (u : Int) (l : List (Fin 3)) :
    charge (weight u) l = charge aw l + u*charge bw l := by
  induction l with
  | nil => simp [charge]
  | cons p l ih =>
    simp only [charge, weight, ih]
    ring

#print axioms upperEntry_move
#print axioms two_port_weights
#print axioms binary_charge_bounds
#print axioms charge_linear

theorem charge_trace (j : Fin 7) (w : Int)
    (hw : ∀ c, portWeight j c = (weight w c : F251))
    (l : List (Fin 3)) (pos : Bool) (u : genGroup) :
    upperEntry j (l.foldl groupStep (pos,u)).2 =
      upperEntry j u +
        (if pos then (charge (weight w) l : F251) else -(charge (weight w) l : F251)) := by
  induction l generalizing pos u with
  | nil => cases pos <;> simp [charge]
  | cons c l ih =>
    change upperEntry j (l.foldl groupStep (!pos,realMove pos u c)).2 = _
    rw [ih, upperEntry_move, hw]
    cases pos <;> simp [charge, Int.cast_sub] <;> ring

theorem charge_of_full_endpoint_eq (a b : List (Fin 3))
    (la : a.length = 22) (lb : b.length = 22)
    (eq : a.foldl groupStep (true,1) = b.foldl groupStep (true,1)) :
    charge aw a = charge aw b ∧ charge bw a = charge bw b := by
  have h3 := congrArg (fun s : Bool × genGroup => upperEntry 0 s.2) eq
  have h5 := congrArg (fun s : Bool × genGroup => upperEntry 1 s.2) eq
  change upperEntry 0 (a.foldl groupStep (true,1)).2 =
    upperEntry 0 (b.foldl groupStep (true,1)).2 at h3
  change upperEntry 1 (a.foldl groupStep (true,1)).2 =
    upperEntry 1 (b.foldl groupStep (true,1)).2 at h5
  rw [charge_trace 0 3 (fun c => (two_port_weights c).1),
      charge_trace 0 3 (fun c => (two_port_weights c).1)] at h3
  rw [charge_trace 1 5 (fun c => (two_port_weights c).2),
      charge_trace 1 5 (fun c => (two_port_weights c).2)] at h5
  simp only [ite_true, add_right_inj, charge_linear] at h3 h5
  have ha : ∀ c, 0 ≤ aw c ∧ aw c ≤ 1 := by intro c; unfold aw; split <;> omega
  have hb : ∀ c, 0 ≤ bw c ∧ bw c ≤ 1 := by intro c; unfold bw; split <;> omega
  apply window251
  · simpa [la] using binary_charge_bounds aw ha a
  · simpa [la] using binary_charge_bounds bw hb a
  · simpa [lb] using binary_charge_bounds aw ha b
  · simpa [lb] using binary_charge_bounds bw hb b
  · exact (ZMod.intCast_eq_intCast_iff' _ _ 251).1 h3
  · exact (ZMod.intCast_eq_intCast_iff' _ _ 251).1 h5

#print axioms charge_trace
#print axioms charge_of_full_endpoint_eq

theorem side_fold (l : List (Fin 3)) (pos : Bool) (u : genGroup) :
    (l.foldl groupStep (pos,u)).1 = if l.length % 2 = 0 then pos else !pos := by
  induction l generalizing pos u with
  | nil => simp
  | cons c l ih =>
    change (l.foldl groupStep (!pos,realMove pos u c)).1 = _
    rw [ih]
    simp only [List.length_cons]
    split <;> split <;> simp_all <;> omega

def Origin : Bool × genGroup := (true,1)

theorem reverse_full_endpoint_eq (a b : List (Fin 3))
    (la : a.length = 22) (eq : a.foldl groupStep Origin = b.foldl groupStep Origin) :
    a.reverse.foldl groupStep Origin = b.reverse.foldl groupStep Origin := by
  let s := a.foldl groupStep Origin
  have side : s.1 = true := by
    change (a.foldl groupStep (true,1)).1 = true
    rw [side_fold, la]
    rfl
  apply reverse_collision groupStep (haarStep_inv groupLaw port) Origin a b eq
    (haarShift groupLaw s.2⁻¹) (haarShift_comm groupLaw port _)
  exact Prod.ext side (groupLaw.inv_left _)

theorem full_injective_of_selected
    (uniq : ∀ a b : List (Fin 3), a.length = 22 → b.length = 22 →
      Haar319.nonbacktracking a = true → Haar319.nonbacktracking b = true →
      kept aw bw a → kept aw bw b →
      Haar319Row.endpoint (a.map Fin.val) = Haar319Row.endpoint (b.map Fin.val) → a = b)
    (a b : List (Fin 3)) (la : a.length = 22) (lb : b.length = 22)
    (na : Haar319.nonbacktracking a = true) (nb : Haar319.nonbacktracking b = true)
    (eq : a.foldl groupStep Origin = b.foldl groupStep Origin) : a = b := by
  apply kept_injective_all groupStep Origin aw bw 22 (by decide) _ _ _ a b la lb na nb eq
  · intro a b la _ eq
    exact reverse_full_endpoint_eq a b la eq
  · exact charge_of_full_endpoint_eq
  · intro a b la lb na nb ka kb eq
    apply uniq a b la lb na nb ka kb
    rw [← endpoint_word a, ← endpoint_word b]
    exact congrArg (fun u : Bool × genGroup => (rowEncoding u).2) eq

#print axioms reverse_full_endpoint_eq
#print axioms full_injective_of_selected
end Haar319Matrix
