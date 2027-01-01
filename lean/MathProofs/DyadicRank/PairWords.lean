import MathProofs.DyadicRank.PairProfiles
import MathProofs.DyadicRank.TapeSweep
import MathProofs.DyadicRank.JointRecovery

/-! Reduce each signed input once and reuse it for scaling. The reply
charges a single common word sweep and a conversion and product per
coordinate. Literals 0, 1 and -1 are supplied as residue constants. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned
variable {n p M b : ℕ}

def convertWeight (b q M : ℕ) (w : Rows n p) (j : Role p × Fin n) :=
  Bits.reduce b q (Nat.clog 2 (M+1)) (w j.1 j.2)

def conversion (b M : ℕ) := 4*(b+1)*Nat.clog 2 (M+1)

theorem convertWeight_spec {q : ℕ} [Fact q.Prime] (hq : q ≤ 2^b) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (j : Role p × Fin n) :
    convertWeight b q M w j = ((weights (ZMod q) w j).val,conversion b M) := by
  have h := hw j.1 j.2
  rw [Int.abs_eq_natAbs] at h
  exact Bits.reduce_spec b hq _ _ ((Nat.lt_succ_of_le (Int.ofNat_le.mp h)).trans_le
    (Nat.le_pow_clog (by decide : 1 < 2) (M+1)))

def tapeFeed (b M : ℕ) (a : Tape.Formula (Role p × Fin n)) (w : Rows n p) :
    Radix.Joint.Feed (Role p × Fin n) Unit :=
  fun q _ =>
    let z := convertWeight b q.val M w
    let y := Tape.Words.allWords b q.val a (fun j => (z j).1)
    ⟨fun j => ((y.1 j).1,(z j).2+(y.1 j).2),y.2,()⟩

def sweepLimit (b : ℕ) (N : Fin n → List (Fin n)) (p : ℕ) :=
  (1+volume N p*coefficient p)*(3*Tape.Words.price b)

def pointLimit (b M : ℕ) := conversion b M + Bits.productCost b

theorem tapeFeed_good (N : Fin n → List (Fin n)) (w : Rows n p)
    (hw : ∀ j, small M (w j)) (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) :
    Radix.Joint.Good (fun _ => True) (tapeFeed b M (circuit N p) w)
      (fun j => entry N w j.1 j.2) (sweepLimit b N p) (pointLimit b M) q := by
  intro _ _
  let : Fact q.val.Prime := ⟨q.property⟩
  let x := weights (ZMod q.val) w
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs x :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hc,he⟩ := Tape.Words.allWords_spec hq (circuit N p) x
  simp only [tapeFeed,hx]
  refine ⟨trivial,hc.trans (Nat.mul_le_mul_right _ (circuit_size N p)),?_⟩
  rintro ⟨s,a⟩
  have hr := he (s,a)
  have hv : ((circuit N p).all x).1 (s,a) = (entry N w s a : ZMod q.val) :=
    all_entries N w s a
  rw [hv] at hr
  exact ⟨congrArg Prod.fst hr,(congrArg₂ Nat.add
    (congrArg Prod.snd (convertWeight_spec hq w hw (s,a))) (congrArg Prod.snd hr)).le⟩

end DyadicRank.Sieve.Pinned
