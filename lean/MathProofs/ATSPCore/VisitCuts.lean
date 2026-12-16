import MathProofs.ATSPCore.PriceLinks
import MathProofs.ATSPCore.CutShape
import MathProofs.ATSPCore.Totals

/-! Three nested pruned selections. The alphabet size and visit bound
are uniform in the actual labels at a fixed pair of layer indices. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

def logTerm (k : ℕ) := 2^((2*k+5)*k)
def pathWeight (m s k : ℕ) := 4^(m+s)*logTerm k
def loadFactor (n a L k : ℕ) := extras n a L * logTerm k
def leading (p m d s : ℕ) := p.choose (d+s) * ((d+s).choose d * m.choose d) * 4^(m+s)

lemma leading_eq (p m d s : ℕ) : (leading p m d s : ℚ) = branch p m d s := by
  unfold leading branch
  push_cast
  ring

lemma extra_pos (n a L : ℕ) : 1 ≤ extras n a L :=
  Nat.succ_le_of_lt (by unfold extras; positivity)

lemma load_pos (n a L k : ℕ) : 1 ≤ loadFactor n a L k :=
  positive_mul (extra_pos ..) (Nat.one_le_pow _ 2 (by decide))

def visitCap (n a b L k : ℕ) :=
  let t := pickFee n (outWidth n b)
  t+(t+(t+priceCap n a b L k))

variable [Fintype V] [Fintype I]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I
variable (c : Kit V I b L) (j : Job V I b) (dta : Packet V I b) (S : Finset V) (d s : ℕ)

def visit (k : ℕ) :=
  select c.big N₀ S.toList (d+s) fun X =>
    select c.big N₀ X.toList d fun E =>
      select c.big N₀ (univ \ S).toList d fun T =>
        price c dta ⟨(S \ X) ∪ T,(S \ X) ∪ E⟩ k

variable {S d s}

omit [Fintype I] in
lemma enough (hs : d+s ≤ (L+1)*(univ \ S).card) :
    (univ \ S).card+s ≤ 2^levels S L := by
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) ((L+2)*(univ \ S).card))
  rw [Nat.succ_mul]
  omega

theorem visit_ok (hd : d ≤ (univ \ S).card) (hs : d+s ≤ (L+1)*(univ \ S).card)
    (valid : 2*d+s ≤ S.card) :
    let m := (univ \ S).card
    let k := levels S L
    FitsRun (visit c j S d s k) (Stream.visit S d s fun P => Stream.price j.N S P L k)
      (leading S.card m d s * loadFactor N₀ A₀ L k) (visitCap N₀ A₀ b L k) := by
  let m := (univ \ S).card
  let k := levels S L
  let r := pathWeight m s k
  let z := extras N₀ A₀ L*r
  have hr : 1 ≤ r := Nat.succ_le_of_lt (by unfold r pathWeight logTerm; positivity)
  have hz : 1 ≤ z := positive_mul (extra_pos ..) hr
  have ht := positive_mul (Nat.choose_pos hd) hz
  have he := positive_mul (Nat.choose_pos (Nat.le_add_right d s)) ht
  have eq : leading S.card m d s * loadFactor N₀ A₀ L k =
      S.card.choose (d+s)*((d+s).choose d*(m.choose d*z)) := by
    unfold leading loadFactor z r pathWeight
    ring
  dsimp only
  rw [eq]
  apply pick_bound _ _ _ _ _ (card_le_univ _) (by omega) he
  intro X hx cx
  rw [← cx]
  apply pick_bound _ _ _ _ _ (card_le_univ _) (by omega) ht
  intro E e ce
  apply pick_bound _ _ _ _ _ (card_le_univ _) hd hz
  intro T t ct
  let P : Parts V := ⟨(S \ X) ∪ T,(S \ X) ∪ E⟩
  have mem : P ∈ cutsOf S d s := mem_biUnion.mpr ⟨X,mem_powersetCard.mpr ⟨hx,cx⟩,
    mem_biUnion.mpr ⟨E,mem_powersetCard.mpr ⟨e,ce⟩,
      mem_image.mpr ⟨T,mem_powersetCard.mpr ⟨t,ct⟩,rfl⟩⟩⟩
  have sh := (shape_iff mem hd hs).mpr valid
  have size := enough hs
  have len : P.letters.card ≤ 2^k := by rw [P.alphabet_size sh,(cut_sizes mem).1]; exact size
  exact price_ok c j sh len hr ((visits_bound mem sh k).trans
    (Nat.mul_le_mul_left _ (Stream.log_factor size)))

end ATSPCore.Meter
