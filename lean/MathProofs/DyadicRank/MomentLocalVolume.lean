import MathProofs.DyadicRank.MomentLocalBand
import MathProofs.DyadicRank.MomentTracePower

/-! Charge just the padded leaf volume below the first nonblank
cuts. For a band the resulting sufficient test can use either the
rank bound or the sharper rank and dimension estimate. -/
noncomputable section
namespace DyadicRank.MomentLocal
open MomentTrace (Width VC onCuts)
open Route (Input)
variable {V : Type} [DecidableEq V] (N : V → List V)

def volume : ℕ → List V → ℕ
  | 0, _ => 0
  | d+1, vs =>
    if letters N vs = 1 then volume d (left vs) + volume d (right vs)
    else 2^(d+1)

theorem volume_le (d : ℕ) (vs : List V) : volume N d vs ≤ 2^d := by
  induction d generalizing vs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [volume]
    split
    · exact (Nat.add_le_add (ih _) (ih _)).trans_eq (by rw [pow_succ,Nat.mul_two])
    · exact le_rfl

variable {N} {d q : ℕ} {vs : List V}

theorem tax_le (h : Width N q d vs) (k : ℕ) :
    tax N k d vs ≤ volume N d vs * ((q+q+1)^k-1) := by
  induction d generalizing vs with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have hb := letters_le h
    rw [Width,onCuts] at h
    rw [tax,volume]
    split_ifs
    · rw [Nat.add_mul]
      exact Nat.add_le_add (ih h.2.2.1) (ih h.2.2.2)
    · exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (Nat.pow_le_pow_left hb k) 1)

variable {n r v p : ℕ} {o : Order (Fin n)} {G : Input n}

theorem band_iff (h : band G (depth o) o.vertices) :
    Fits o G r p ↔ tax G (2+p) (depth o) o.vertices ≤ quota n (Arena.entries G) r p := by
  rw [Fits,root,mass_band h (2+p) (by omega)]
  omega

theorem band_fits (h : band G (depth o) o.vertices)
    (hw : Width G q (depth o) o.vertices)
    (hc : volume G (depth o) o.vertices * ((q+q+1)^(2+p)-1) ≤ quota n (Arena.entries G) r p) :
    Fits o G r p :=
  (band_iff h).mpr ((tax_le hw _).trans hc)

theorem band_rank (h : band G (depth o) o.vertices)
    (hr : bounded (Sparse.host G) r (depth o) o.vertices)
    (hc : volume G (depth o) o.vertices * ((2^r+2^r+1)^(2+p)-1) ≤ quota n (Arena.entries G) r p) :
    Fits o G r p :=
  band_fits h (MomentTrace.width_rank hr) hc

theorem band_vc (h : band G (depth o) o.vertices)
    (hr : bounded (Sparse.host G) r (depth o) o.vertices)
    (hv : onCuts G (fun F => VC F v) (depth o) o.vertices)
    (hc : volume G (depth o) o.vertices * (((r+1)^v+(r+1)^v+1)^(2+p)-1) ≤
      quota n (Arena.entries G) r p) :
    Fits o G r p :=
  band_fits h (MomentTrace.width_mono (MomentTrace.width_vc hr hv)
    (MomentTrace.bound_le r v)) hc

end DyadicRank.MomentLocal
