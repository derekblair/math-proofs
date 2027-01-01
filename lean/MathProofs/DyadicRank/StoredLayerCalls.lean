import MathProofs.DyadicRank.StoredPadReduction

/-! Every free leaf initializes the entire private file, executes
the relocated program and copies its answer. Thus a bound on the
signed program also bounds the independent program at each call,
without multiplying that bound again by the number of leaves. -/
noncomputable section
namespace DyadicRank.StoredLayer
open StoredJet (Program Site)
open StoredChain (Inputs)
open StoredPad (call acc plus minus build reduce)
open StoredBuild.Block (move)
open StoredBind (Aux fill)
open Tape (Code Formula)
open Tape.Formula (File combine)
variable {I : Type} {n p k m j C : ℕ}

theorem fill_floor (f : Aux m → Formula I) (xs : List (Aux m)) (t : Code (File I k)) :
    xs.length+t.length ≤ (fill k f xs t).length := by
  induction xs with
  | nil => exact (Nat.zero_add _).le
  | cons a xs ih =>
    have := StoredSynth.scratch (f a)
    rw [List.length_cons,fill,StoredSynth.emitTo_eq,List.length_append,Tape.Formula.emit_length]
    omega

def footprint (P : Program m p) := (2+p)*m+(P.k+1)+P.code.length+2

theorem call_floor (h : ℕ) (P : Program m p) (f : Site m p → Formula (Site n p)) :
    footprint P ≤ (call h P f).code.length := by
  dsimp only [call]
  refine le_trans ?_ (fill_floor _ _ _)
  simp only [footprint,StoredPad.positions,List.length_map,List.length_finRange,StoredNumber.card,
    List.length_append,move,StoredPad.copyOut,List.length_cons,List.length_nil]
  omega

theorem acc_floor (f : Fin j → Program n p) (hf : ∀ i, C ≤ (f i).code.length)
    (xs : List (Fin j)) : xs.length*C ≤ (acc f xs).code.length := by
  induction xs with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Nat.zero_le _
  | cons i xs ih =>
    have := hf i
    simp only [List.length_cons,Nat.succ_mul,acc,plus,move,List.length_append,List.length_map]
    omega

theorem build_floor (j : ℕ) (w : Inputs (Fin n) (Site n p) j)
    (F : List (Fin n → Formula (Site n p)) → Program n p) (h : ∀ zs, C ≤ (F zs).code.length) :
    j.factorial*C ≤ (build j w F).code.length := by
  induction j generalizing F with
  | zero => rw [Nat.factorial_zero,Nat.one_mul,build]; exact h []
  | succ j ih =>
    have hl := ih (fun i => w i.succ) (fun zs => F (w 0 :: zs)) (fun _ => h _)
    have hr := acc_floor (fun i => build j (combine w i) F)
      (fun i => ih (combine w i) F h) (List.finRange j)
    rw [List.length_finRange] at hr
    rw [Nat.factorial_succ,Nat.mul_assoc,Nat.succ_mul,build]
    simp only [plus,minus,move,List.length_append,List.length_map]
    omega

theorem call_share (a : Fin n) (P : Program (n+n) p) {L : ℕ}
    (hl : (reduce a P).code.length ≤ L) : footprint P ≤ L/p.factorial := by
  apply (Nat.le_div_iff_mul_le (Nat.factorial_pos p)).mpr
  rw [Nat.mul_comm]
  unfold reduce at hl
  refine le_trans ?_ hl
  exact build_floor p _ _ (fun _ => call_floor _ P _)

end DyadicRank.StoredLayer
