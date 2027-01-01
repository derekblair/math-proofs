import MathProofs.DyadicRank.StoredUniformGrid
import MathProofs.DyadicRank.StoredNetBodyPrice

/-! Each direction has one coordinate table. These prices begin
after its construction, counting all new words used by the two
feature/accumulator arrays and the reverse records in the body. -/
noncomputable section
namespace DyadicRank.StoredUniform
open MomentGrid (rankScale)
variable {R p S x y : ℕ}

def rate (p : ℕ) := 30*(p+1)+2*StoredFast.gridRate 0

def long (S p d e : ℕ) :=
  S*(d+e)*(6*p+1) + 14*d*e + 2*tileWords d S e

theorem long_le (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : R^(p/2) ≤ S) :
    long S p (R^(p/2)) (R^(p-p/2)) ≤ S*rankScale R p*rate p := by
  let d := R^(p/2)
  let T := rankScale R p
  obtain ⟨hd,he⟩ := StoredFast.sides hr hp
  have hx : d ≤ T := (Nat.le_mul_of_pos_right _ hr).trans hd
  have ht : 1 ≤ S*T := Nat.mul_pos ((pow_pos hr _).trans_le hs) (MomentGrid.scale_pos hr hp)
  have h₁ := Nat.mul_le_mul_right (6*p+1) (Nat.mul_le_mul_left S (Nat.add_le_add hx he))
  have h₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 14 hs) he
  have h₃ := Nat.mul_le_mul_left 2 ((grid_fit hr hp hs).trans
    (Nat.add_le_add_left ht _))
  refine (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans ?_
  unfold rate T
  ring_nf
  omega

def short (x y p R : ℕ) := 6*x*y*(2+p*(2*R+1))

theorem short_le (hr : 1 ≤ R) (hp : 3 ≤ p) (hs : x+y < R^(p/2)) :
    short x y p R ≤ (x+y)*rankScale R p*rate p := by
  have h₁ : 2+p*(2*R+1) ≤ R*(2+p*3) := by
    have h := Nat.mul_le_mul_left p (show 2*R+1 ≤ 3*R by omega)
    nlinarith
  have h₂ : y*R ≤ rankScale R p :=
    (Nat.mul_le_mul_right _ ((Nat.le_add_left y x).trans hs.le)).trans (StoredFast.sides hr hp).1
  calc
    _ ≤ 6*x*y*(R*(2+p*3)) := Nat.mul_le_mul_left _ h₁
    _ = x*(y*R)*(6*(2+p*3)) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right x y) h₂) (by unfold rate; omega)

def body (x y p R : ℕ) :=
  if x+y < R^(p/2) then short x y p R
  else long (x+y) p (R^(p/2)) (R^(p-p/2))

theorem body_le {r h : ℕ} (hr : 1 ≤ R) (hp : 3 ≤ p) (hw : R ≤ (h+2)*r) (x y : ℕ) :
    body x y p R ≤ (x+y)*((h+2)^p*rankScale r p)*rate p := by
  have hu : body x y p R ≤ (x+y)*rankScale R p*rate p := by
    unfold body
    split
    · exact short_le hr hp (by assumption)
    · exact long_le hr hp (by omega)
  exact hu.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((StoredNet.scale_mono p hw).trans (StoredFast.scale h p r))))

end DyadicRank.StoredUniform
