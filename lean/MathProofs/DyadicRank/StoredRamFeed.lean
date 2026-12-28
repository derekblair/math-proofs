import MathProofs.DyadicRank.StoredRamSite

/-! One input conversion per coordinate, one common execution and
one readout per coordinate. The program is independent of weights. -/
noncomputable section
namespace DyadicRank.StoredRam
open Radix
open StoredJet (Program Site divisor Implements)
open Sieve.Pinned (Rows entry weights convertWeight convertWeight_spec conversion)
variable {n p b R M : ℕ} {N : Fin n → List (Fin n)} {o : Order (Fin n)}

def feed (b M : ℕ) (P : Program n p) (w : Rows n p) : Joint.Feed (Site n p) Unit :=
  fun q _ =>
    let z := convertWeight b q.val M w
    let y := run b q.val P (fun j => (z j).1)
    ⟨fun j => ((y.1 j).1,(z j).2+(y.1 j).2),y.2,()⟩

theorem good_correct {P : Program n p} (w : Rows n p)
    (hw : ∀ j, Sieve.small M (w j)) (q : PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (h : Correct q.val N P w) (hs : Tape.Ram.SimpleCode P.code) :
    Joint.Good (fun _ => True) (feed b M P w)
      (fun j => entry N w j.1 j.2) (opening b P) (conversion b M+readCost b P) q := by
  intro _ _
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hx : (fun j => (convertWeight b q.val M w j).1) = Tape.Words.regs (weights (ZMod q.val) w) :=
    funext fun j => congrArg Prod.fst (convertWeight_spec hq w hw j)
  obtain ⟨hc,he⟩ := run_correct hs hq w h
  simp only [feed,hx]
  refine ⟨trivial,hc,fun j => ?_⟩
  exact ⟨congrArg Prod.fst (he j),(congrArg₂ Nat.add
    (congrArg Prod.snd (convertWeight_spec hq w hw j)) (congrArg Prod.snd (he j))).le⟩

theorem good {P : Program n p} (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hw : ∀ j, Sieve.small M (w j)) (q : PrimeTape.Entry)
    (hg : q.val.Coprime (divisor o N)) (hq : q.val ≤ 2^b)
    (hP : @Implements n p q.val ⟨q.property⟩ o N R P) (hs : Tape.Ram.SimpleCode P.code) :
    Joint.Good (fun _ => True) (feed b M P w)
      (fun j => entry N w j.1 j.2) (opening b P) (conversion b M+readCost b P) q := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  exact good_correct w hw q hq (StoredJet.scaled hn hg hP w) hs

end DyadicRank.StoredRam
