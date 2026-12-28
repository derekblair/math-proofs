import MathProofs.DyadicRank.MomentJointSumRead
import MathProofs.DyadicRank.MomentJointSumPin
import MathProofs.DyadicRank.MomentSpliceStored

/-! Reclaim the first workspace after its answer. The two signed
images may both contribute at the shared vertex. The resulting
tape preserves every cell beyond the two writers' boundaries. -/
noncomputable section
namespace DyadicRank.MomentJoint
open MomentWire (Cells Result dump word answerBits)
open MomentReuse (Answer)
open MomentSplice (fields fields_eq layout restore)
open Cache.Slots.Deferred.Direct (outputBits)
open Route (Input)
open Sieve Sieve.Pinned
variable {n p M F G : ℕ} {s : Cells}

def merge {n : ℕ} (M p : ℕ) (s t : Cells) :=
  readSum (fields n p) (outputBits n M p) s t

theorem merged {N : Input n} {u : Fin n} {f : Fin n → Bool} {w : Rows n p}
    (hc : Closed N u f) (hp : 2 ≤ p) (hw : ∀ j, small M (w j))
    (hs : answerBits n M p ≤ s.length)
    {x y : Result (outputBits n M p+1)}
    (hl : Answer (part N u f false) M w s F (some x))
    (hr : Answer (part N u f true) M w (x.tape.drop (answerBits n M p)) G (some y)) :
    let z := merge (n := n) M p x.tape y.tape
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
  dsimp only [merge]
  rw [he]
  exact ⟨⟨_,rfl,sum_pins hc hp hw sl sr el er,(sum_size _ _ _).trans (fields_eq _ _),
    ht,restore hd hs kl kr⟩,hcost⟩

end DyadicRank.MomentJoint
