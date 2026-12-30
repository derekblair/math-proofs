import MathProofs.DyadicRank.StoredHitLayout
import MathProofs.DyadicRank.StoredHitPrice

/-! Start a new column-major image only when the transform changes.
The output is the pivot transcript, plus the two banks and the bit
charge for image placement and gathering. -/
noncomputable section
namespace DyadicRank.StoredHit
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open StoredPivot (Step order order_length sample update)
variable {I J : Type} [LinearOrder I] [Fintype I] [LinearOrder J]
variable {A b q c k : ℕ} {m s : Bank}

def row (b : ℕ) (x : I) := (order I).idxOf x*b

def imageCost (A b d : ℕ) := d*(d*cellFee A b+A)

def refresh (A b c : ℕ) (P : Matrix I I (ZMod q)) (m : Bank) :=
  lay A b P (order I) (order I) c m

def Holds (A b c : ℕ) (P : Matrix I I (ZMod q)) (m : Bank) :=
  ∀ x, Image A b (Fintype.card I*b) (row b x) m (P x) c (order I)

theorem refresh_spec [NeZero q] (hq : q ≤ 2^b) (P : Matrix I I (ZMod q))
    (hm : c+Fintype.card I*(Fintype.card I*b) ≤ m.size)
    (hc : c+Fintype.card I*(Fintype.card I*b) < 2^A) :
    let z := refresh A b c P m
    Holds A b c P z.1 ∧ Window c (c+Fintype.card I*(Fintype.card I*b)) m z.1 ∧
      z.2 = imageCost A b (Fintype.card I) := by
  rw [← order_length I] at hm hc
  obtain ⟨hw,hp,hr⟩ := lay_spec hq P (order I) (order I) hm hc
  simp only [order_length] at hw hp hr
  exact ⟨fun x => hr x (by simp [order]),hw,hp⟩

variable [Fact q.Prime]

/-- The logical matrix remains available for normalization and updates.
The sample used to select the pivot comes solely from the two banks. -/
def scan (A b c k : ℕ) (flag : J → I → Bool) :
    List J → Matrix I I (ZMod q) → Bank → Bank → List (Step I J (ZMod q)) × Bank × Bank × ℕ
  | [], _, m, s => ([],m,s,0)
  | j::js, P, m, s =>
    let z := column A b q (Fintype.card I*b) c k (row b) (flag j) m s
    let v := fun x => (z.1 x : ZMod q)
    match (order I).find? (fun i => decide (v i ≠ 0)) with
    | none =>
      let r := scan A b c k flag js P m z.2.1
      (r.1,r.2.1,r.2.2.1,z.2.2+r.2.2.2)
    | some i =>
      let u := fun x => P i x / v i
      let D := update P v u
      let t := refresh A b c D m
      let r := scan A b c k flag js D t.1 z.2.1
      (⟨i,j,u⟩::r.1,r.2.1,r.2.2.1,z.2.2+t.2+r.2.2.2)

def run (A b q c k : ℕ) [Fact q.Prime] (flag : J → I → Bool) (js : List J) (m s : Bank) :=
  let t := refresh A b c (1 : Matrix I I (ZMod q)) m
  let r := scan A b c k flag js (1 : Matrix I I (ZMod q)) t.1 s
  (r.1,r.2.1,r.2.2.1,t.2+r.2.2.2)

end DyadicRank.StoredHit
