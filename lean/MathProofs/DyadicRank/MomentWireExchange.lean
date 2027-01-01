import MathProofs.DyadicRank.MomentWireImage
import MathProofs.DyadicRank.MomentWirePass

/-! One read before the prime. After the reverse pass overwrite
the used prefix, return home, reload, and return home again. -/
noncomputable section
namespace DyadicRank.MomentWire
open Sieve.Pinned (Role)
open Tape.Ram (Ready)
open MomentEmit (footprint)
variable {n K L p b q : ℕ} {s : Cells}

def openBank (n K L p b : ℕ) (s : Cells) :=
  let r := sample (area n K L p b) s
  ((readBank n K L p b r.1).1,r.2)

theorem openBank_eq (hs : footprint n K L p b ≤ s.length) :
    (openBank n K L p b s).1.size = L+1 ∧ (openBank n K L p b s).2 = 3*area n K L p b := by
  have ha : area n K L p b ≤ footprint n K L p b := by
    unfold area footprint
    omega
  exact ⟨readBank_size _ _ _ _ _ _,sample_cost (ha.trans hs)⟩

def exchange (L : ℕ) (u : State n K p b) (s : Cells) :=
  let a := stamp (image L u) s
  let r := sample (footprint n K L p b) a.1
  ((reload n K L p b r.1).1,a.1,a.2+r.2)

theorem exchange_eq {x v : Role p × Fin n → ZMod q} {u : State n K p b}
    (hu : Ready (L+1) x v u) (hs : footprint n K L p b ≤ s.length) :
    let y := exchange L u s
    y.1 = u ∧ y.2.1.length = s.length ∧
      y.2.1 = image L u ++ s.drop (footprint n K L p b) ∧ y.2.2 = 6*footprint n K L p b := by
  have he := image_size hu
  have h := he.trans_le hs
  have hr := sample_image (image L u) (s.drop (footprint n K L p b))
  rw [he] at hr
  refine ⟨?_,stamp_length _ _ h,?_,?_⟩
  · simp only [exchange,stamp_eq _ _ h,he,hr,reload_image hu]
  · simp only [exchange,stamp_eq _ _ h,he]
  · simp only [exchange,stamp_eq _ _ h,he,hr]
    omega

def moves (n K L p b : ℕ) := 3*area n K L p b + 6*footprint n K L p b

end DyadicRank.MomentWire
