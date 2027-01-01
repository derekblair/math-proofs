import MathProofs.DyadicRank.MomentSplicePin
import MathProofs.DyadicRank.MomentReuseRun
import MathProofs.DyadicRank.MomentPostSlot

/-! A successful second call can reuse the entire first workspace
past its signed answer. The combined suffix guarantee concerns the
original tape, including cells past both answers. -/
noncomputable section
namespace DyadicRank.MomentSplice
open MomentWire (Cells Result dump word answerBits)
open MomentReuse (Keeps Stored Answer)
open Cache.Slots.Deferred.Direct (outputBits)
open MomentIsland (Closed part)
open Route (Input)
open Sieve.Pinned
variable {n p M F G Y : ℕ} {s t : Cells}

def edge (F G Y : ℕ) := max (max F Y) (Y+max G Y)

theorem restore {a : Cells} (ha : a.length = Y) (hs : Y ≤ s.length)
    {u : Cells} (hl : Keeps (max F Y) s u) (hr : Keeps (max G Y) (u.drop Y) t) :
    Keeps (max (edge F G Y) Y) s (a ++ t) := by
  have h := MomentPost.restore (x := a) (s := u) (a := max G Y) (t := t)
    (ha.le.trans (hs.trans_eq hl.size.symm)) (by rw [ha]; exact hr)
  rw [ha] at h
  have hk := hl.chain h
  exact ⟨hk.size,fun j hj => hk.tail j ((le_max_left (edge F G Y) Y).trans hj)⟩

def merge (M p : ℕ) (f : Fin n → Bool) (s t : Cells) :=
  read (outputBits n M p+1) (switches p f) s t

theorem layout (n M p : ℕ) :
    fields n p * (outputBits n M p+1) = answerBits n M p := by
  rw [fields_eq,answerBits]

theorem merged {N : Input n} {f : Fin n → Bool} {w : Rows n p} (hc : Closed N f)
    (hp : 0 < p) (hs : answerBits n M p ≤ s.length)
    {x y : Result (outputBits n M p+1)}
    (hl : Answer (part N f false) M w s F (some x))
    (hr : Answer (part N f true) M w (x.tape.drop (answerBits n M p)) G (some y)) :
    let z := merge M p f x.tape y.tape
    Answer N M w s (edge F G (answerBits n M p)) (some z) ∧
      z.cost = 13*answerBits n M p + (2+p)*n := by
  obtain ⟨l,hx,el,sl,al,kl⟩ := hl
  obtain ⟨r,hy,er,sr,ar,kr⟩ := hr
  have hxl := Option.some.inj hx
  have hyr := Option.some.inj hy
  subst l
  subst r
  rw [← fields_eq] at sl sr
  rw [← layout] at al ar
  have he := read_eq (switches p f) sl sr al ar
  have hw : (dump (word _) (join (switches p f) x.data y.data)).length = answerBits n M p :=
    (MomentWire.dump_size _ _).trans
      ((congrArg (· * (outputBits n M p+1)) (join_size _ _ _)).trans (layout _ _ _))
  have ht := MomentWire.sample_image (dump (word _) (join (switches p f) x.data y.data)) y.tape
  rw [hw] at ht
  have hcost : 13*(fields n p * (outputBits n M p+1))+fields n p =
      13*answerBits n M p+(2+p)*n := by rw [layout,fields_eq]
  dsimp only [merge]
  rw [he]
  exact ⟨⟨_,rfl,pins hc hp w sl sr el er,(join_size _ _ _).trans (fields_eq _ _),
    ht,restore hw hs kl kr⟩,hcost⟩

end DyadicRank.MomentSplice
