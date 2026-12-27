import MathProofs.DyadicRank.DestinationWriter
import MathProofs.DyadicRank.ScratchDrain

/-! Read the live endpoints backwards and clear every touched
head. Feed only qualifying chains to the growing image block. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Linked (Heads Nodes Pending Blank lookup threshold cell foldChain)
variable {n : ℕ}

structure Sink (n : ℕ) where
  heads : Heads n
  out : Writer n

def flush (p : ℕ) (x : Fin n) (a : Nodes n) (s : Sink n) (y : Fin n) : Sink n :=
  let h := lookup s.heads y
  let out := if x ≠ y ∧ threshold n p h.1 = true then
      let r := foldChain accept a (narrow (cursorWidth n) h.1) h.2 (beginRow s.out.data)
      commit s.out (x,y) r
    else s.out
  ⟨s.heads.setIfInBounds y.val (cell n 0 0),out⟩

variable {a : Nodes n} {f : Fin n → List (Fin n)} {ys : List (Fin n)}

theorem flush_out (p : ℕ) (x y : Fin n) (s : Sink n) (hp : Pending a f (y::ys) s.heads) :
    (flush p x a s y).out =
      if x ≠ y ∧ enough p (f y) = true then emit s.out ((x,y),f y) else s.out := by
  obtain ⟨hd,hc⟩ := hp.ready y (by simp)
  have he : threshold n p (lookup s.heads y).1 = true ↔ p ≤ (f y).length := by
    rw [Linked.threshold_spec,hd]
  have hf := Linked.foldChain_spec accept hc (narrow (cursorWidth n) (lookup s.heads y).1)
    ((narrow_ok _ _ (Linked.lookup_fit s.heads y)).trans hd)
  simp only [flush,he,enough_iff,hf,emit]

theorem flush_fold (p : ℕ) (x : Fin n) (s : Sink n)
    (hp : Pending a f ys s.heads) (hn : ys.Nodup) :
    let z := ys.foldl (flush p x a) s
    Blank n z.heads ∧ z.out = (offer p x f ys).foldl emit s.out := by
  induction ys generalizing s with
  | nil => exact ⟨⟨hp.width,fun y => hp.clear y (by simp)⟩,rfl⟩
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hb,ho⟩ := ih (flush p x a s y) (hp.next hy) ht
    refine ⟨hb,ho.trans ?_⟩
    rw [flush_out p x y s hp]
    by_cases he : x ≠ y ∧ enough p (f y) = true
    · simp only [offer,if_pos he,List.foldl_cons]
    · simp only [offer,if_neg he]

def release (p : ℕ) (x : Fin n) (r : Scratch.Row n) (w : Writer n) :=
  Neighbor.descend r.live.data (fun y s => flush p x r.nodes.data s y)
    r.live.pos (Sink.mk r.heads w)

theorem release_spec {r : Scratch.Row n} {u : Linked.Bin n} {v : Buckets n}
    {c : Word (Packed.headWidth n)} (p : ℕ) (x : Fin n) (w : Writer n)
    (h : Scratch.Models r u c) (hr : Linked.Represents u v) (hi : Indexed v) :
    let z := release p x r w
    Blank n z.heads ∧ z.out = (offer p x (images v) v.touched).foldl emit w := by
  have hs := h.live.segment
  rw [hr.order] at hs
  have he := h.live.cursor.trans hr.live_size
  have hd := Neighbor.descend_spec r.live.data (fun y s => flush p x r.nodes.data s y)
    r.live.pos (Sink.mk u.heads w) v.touched hs he
  simp only [release,h.heads,hd]
  exact flush_fold p x (Sink.mk u.heads w) (h.pending hr hi) hi.1

end DyadicRank.Sieve.Pinned.Discovery.Destination
