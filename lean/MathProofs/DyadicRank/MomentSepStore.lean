import MathProofs.DyadicRank.MomentSepWords
import MathProofs.DyadicRank.MomentJointSumStored

/-! The same signed merge also serves two different weight arrays on one host. -/
noncomputable section
namespace DyadicRank.MomentSep
open MomentWire (Cells Result dump word answerBits)
open MomentReuse (Answer)
open MomentSplice (fields fields_eq layout restore)
open Cache.Slots.Deferred.Direct (outputBits)
open Route (Input)
open Sieve Sieve.Pinned
open MomentJoint (readSum_eq sumImage sum_size readFee_le)
variable {n p M F G : ℕ} {s : Cells}

theorem merged {N : Input n} {wl wr w : Rows n p}
    (ha : Adds N wl wr w) (hw : ∀ j, small M (w j))
    (hs : answerBits n M p ≤ s.length)
    {x y : Result (outputBits n M p+1)}
    (hl : Answer N M wl s F (some x))
    (hr : Answer N M wr (x.tape.drop (answerBits n M p)) G (some y)) :
    let z := MomentJoint.merge (n := n) M p x.tape y.tape
    Answer N M w s (MomentSplice.edge F G (answerBits n M p)) (some z) ∧
      z.cost ≤ 20*answerBits n M p := by
  obtain ⟨l,hx,el,sl,al,kl⟩ := hl
  obtain ⟨r,hy,er,sr,ar,kr⟩ := hr
  have hxl := Option.some.inj hx
  have hyr := Option.some.inj hy
  subst l
  subst r
  rw [← fields_eq] at sl sr
  rw [← layout] at al ar
  have he := readSum_eq sl sr al ar
  have hd : (dump (word _) (sumImage (fields n p) x.data y.data)).length = answerBits n M p :=
    (MomentWire.dump_size _ _).trans
      ((congrArg (· * (outputBits n M p+1)) (sum_size _ _ _)).trans (layout _ _ _))
  have ht := MomentWire.sample_image (dump (word _) (sumImage (fields n p) x.data y.data)) y.tape
  rw [hd] at ht
  have hcost := readFee_le (fields n p) (outputBits n M p)
  rw [layout] at hcost
  dsimp only [MomentJoint.merge]
  rw [he]
  exact ⟨⟨_,rfl,sum_pins ha hw sl sr el er,(sum_size _ _ _).trans (fields_eq _ _),
    ht,restore hd hs kl kr⟩,hcost⟩

end DyadicRank.MomentSep
