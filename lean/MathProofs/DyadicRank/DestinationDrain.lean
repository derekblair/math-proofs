import MathProofs.DyadicRank.DestinationWriter
import MathProofs.DyadicRank.ScratchDrain

/-! Read the live endpoints backwards and clear every touched
head. The consumer decides whether to read a qualifying chain. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Destination
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Linked (Heads Nodes Pending Blank lookup threshold cell foldChain)
variable {n : ℕ}

/-- A head supplies a checked length and an initial pointer. The
job list appears only in the specification of the positive-arity
branch. Zero arity calls emit with an empty list. -/
structure Port (n : ℕ) (S : Type) where
  send : S → Key n → Nodes n → Word (cursorWidth n) → ℕ → S
  emit : S → Job n → S
  agrees : ∀ (s : S) (k : Key n) (a : Nodes n) (d : Word (cursorWidth n))
    (i : ℕ) (xs : List (Fin n)), Linked.Chain a i xs → d.val = xs.length →
      send s k a d i = emit s (k,xs)

def growing (n : ℕ) : Port n (Writer n) where
  send w k a d i := commit w k (foldChain accept a d i (beginRow w.data))
  emit := Destination.emit
  agrees w k a d i xs hc hd := by
    simp only [Linked.foldChain_spec accept hc d hd,Destination.emit]

structure Sink (n : ℕ) (S : Type) where
  heads : Heads n
  out : S

variable {S : Type} (port : Port n S)

def flush (p : ℕ) (x : Fin n) (a : Nodes n) (s : Sink n S) (y : Fin n) : Sink n S :=
  let h := lookup s.heads y
  let out := if x ≠ y ∧ threshold n p h.1 = true then
      port.send s.out (x,y) a (narrow (cursorWidth n) h.1) h.2
    else s.out
  ⟨s.heads.setIfInBounds y.val (cell n 0 0),out⟩

variable {a : Nodes n} {f : Fin n → List (Fin n)} {ys : List (Fin n)}

theorem flush_out (p : ℕ) (x y : Fin n) (s : Sink n S) (hp : Pending a f (y::ys) s.heads) :
    (flush port p x a s y).out =
      if x ≠ y ∧ enough p (f y) = true then port.emit s.out ((x,y),f y) else s.out := by
  obtain ⟨hd,hc⟩ := hp.ready y (by simp)
  have he : threshold n p (lookup s.heads y).1 = true ↔ p ≤ (f y).length := by
    rw [Linked.threshold_spec,hd]
  have hf := port.agrees s.out (x,y) a (narrow (cursorWidth n) (lookup s.heads y).1)
    _ (f y) hc
    ((narrow_ok _ _ (Linked.lookup_fit s.heads y)).trans hd)
  simp only [flush,he,enough_iff,hf]

theorem flush_fold (p : ℕ) (x : Fin n) (s : Sink n S)
    (hp : Pending a f ys s.heads) (hn : ys.Nodup) :
    let z := ys.foldl (flush port p x a) s
    Blank n z.heads ∧ z.out = (offer p x f ys).foldl port.emit s.out := by
  induction ys generalizing s with
  | nil => exact ⟨⟨hp.width,fun y => hp.clear y (by simp)⟩,rfl⟩
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hb,ho⟩ := ih (flush port p x a s y) (hp.next hy) ht
    refine ⟨hb,ho.trans ?_⟩
    rw [flush_out port p x y s hp]
    by_cases he : x ≠ y ∧ enough p (f y) = true
    · simp only [offer,ite_eq_left he,List.foldl_cons]
    · simp only [offer,ite_eq_right he]

def release (p : ℕ) (x : Fin n) (r : Scratch.Row n) (w : S) :=
  Neighbor.descend r.live.data (fun y s => flush port p x r.nodes.data s y)
    r.live.pos (Sink.mk r.heads w)

theorem release_spec {r : Scratch.Row n} {u : Linked.Bin n} {v : Buckets n}
    {c : Word (Packed.headWidth n)} (p : ℕ) (x : Fin n) (w : S)
    (h : Scratch.Models r u c) (hr : Linked.Represents u v) (hi : Indexed v) :
    let z := release port p x r w
    Blank n z.heads ∧ z.out = (offer p x (images v) v.touched).foldl port.emit w := by
  have hs := h.live.segment
  rw [hr.order] at hs
  have he := h.live.cursor.trans hr.live_size
  have hd := Neighbor.descend_spec r.live.data (fun y s => flush port p x r.nodes.data s y)
    r.live.pos (Sink.mk u.heads w) v.touched hs he
  simp only [release,h.heads,hd]
  exact flush_fold port p x (Sink.mk u.heads w) (h.pending hr hi) hi.1

end DyadicRank.Sieve.Pinned.Discovery.Destination
