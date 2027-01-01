import MathProofs.DyadicRank.PoolLease

/-! A completed inner scope can be replaced by any sequence of
completed scopes. All live segments of the caller survive. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Pool
open Reservation (Lengths request)
open Packed (directory directory_length contents headWidth dataWidth)
open Cache.Slots.Deferred (Segment)
open Route (Input)
variable {n p : ℕ} {a b c : Store n} {N : Input n}

theorem Restored.valid (h : Restored a b) (ha : Valid a) : Valid b := by
  refine ⟨h.heads.trans_lt ha.heads,h.data.trans_lt ha.data,?_,?_⟩
  · rw [h.top,h.heads]
    exact ha.left
  · rw [h.top,h.data]
    exact ha.right

theorem Restored.room (h : Restored a b) (k : Lengths n) : Room b k ↔ Room a k := by
  simp only [Room,h.top,h.heads,h.data]

theorem Restored.trans (h : Restored a b) (g : Restored b c) : Restored a c := by
  refine ⟨g.top.trans h.top,g.heads.trans h.heads,g.data.trans h.data,?_,?_⟩
  · intro i hi
    exact (g.left i (by rw [h.top]; exact hi)).trans (h.left i hi)
  · intro i hi
    exact (g.right i (by rw [h.top]; exact hi)).trans (h.right i hi)

structure Live (a : Store n) (base : Lengths n) (js : List (Job n)) : Prop where
  heads : Segment (headWidth n) a.mem.headers base.heads.val (directory base.data.val js)
  data : Segment (dataWidth n) a.mem.images base.data.val (contents js)
  stop : a.top.heads.val = base.heads.val+js.length
  last : a.top.data.val = base.data.val+(contents js).length

theorem issued_live (ha : Valid a) (hr : Room a (request N p)) :
    Live (issued a N p).bank a.top (Forward.order N p) := by
  have h := fill_spec ha hr
  obtain ⟨he,hu⟩ := fill_ends ha hr
  exact ⟨h.heads.live,h.data.live,(congrArg Fin.val he.symm).trans h.stop,
    (congrArg Fin.val hu.symm).trans h.last⟩

private theorem keep_segment {α : Type} {D i j : ℕ} {u v : Array α} {xs : List α}
    (hs : Segment D u i xs) (he : j = i+xs.length)
    (hr : ∀ k, k < j → v[k]? = u[k]?) : Segment D v i xs := by
  refine ⟨hs.1,fun k hk => ?_⟩
  exact (hr (i+k) (by rw [he]; exact Nat.add_lt_add_left hk i)).trans (hs.2 k hk)

variable {base : Lengths n} {js : List (Job n)}

theorem Live.restore (hl : Live a base js) (h : Restored a b) : Live b base js := by
  refine ⟨keep_segment hl.heads ?_ h.left,keep_segment hl.data hl.last h.right,?_,?_⟩
  · rw [directory_length,hl.stop]
  · rw [h.top,hl.stop]
  · rw [h.top,hl.last]

def read (a : Store n) (base : Lengths n) (w : ℕ) (code : List (Template.Block p)) :
    PairSweep n p w :=
  Packed.passFrom w code a.mem base.heads base.data a.top.heads (a.top.heads.val+1)

theorem Live.read_eq (h : Live a base js) {v : Packed.Table n} (hv : Packed.Holds v js) (w : ℕ) :
    read (p := p) a base w = fun code => Packed.pass w code v :=
  Packed.passFrom_eq (p := p) (js := js) a.mem base.heads base.data a.top.heads
    h.heads h.data h.stop hv w

theorem restored_read (hl : Live a base js) (h : Restored a b)
    {v : Packed.Table n} (hv : Packed.Holds v js) (w : ℕ) :
    read (p := p) b base w = read (p := p) a base w :=
  ((hl.restore h).read_eq (p := p) hv w).trans (hl.read_eq (p := p) hv w).symm

end DyadicRank.Sieve.Pinned.Discovery.Pool
