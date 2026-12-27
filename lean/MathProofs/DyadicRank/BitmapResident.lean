import MathProofs.DyadicRank.BitmapInstall

/-! The ticket at a slot identifies both live segments. Edits to
other slots preserve a suspended query, even when they reuse holes
on opposite sides of its two segments. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
open Reservation (request Writer Lengths)
open Cache.Slots.Deferred (Segment)
variable {n i p : ℕ} {a b : Heap n} {N : Input n} {t : Ticket n}

structure Resident (a : Heap n) (i : ℕ) (t : Ticket n) (N : Input n) (p : ℕ) : Prop where
  ticket : slot a i = some t
  live : Pool.Live (store a t.stop) t.base (Forward.order N p)
  count : t.count = request N p
  peak : t.peak = (Forward.load N p).1.peak

private theorem preserve {α : Type} {D l r : ℕ} {u v : Array α} {xs : List α}
    (h : Segment D u l xs) (he : r = l+xs.length)
    (hw : ∀ j, l ≤ j → j < r → v[j]? = u[j]?) : Segment D v l xs := by
  refine ⟨h.1,?_⟩
  intro j hj
  exact (hw (l+j) (by omega) (by omega)).trans (h.2 j hj)

theorem Resident.keep (h : Resident a i t N p) (k : Keeps a b i) : Resident b i t N p := by
  have hh : t.h1.val = t.h0.val+(Packed.directory t.d0.val (Forward.order N p)).length := by
    rw [Packed.directory_length]
    exact h.live.stop
  exact ⟨k.same.trans h.ticket,
    ⟨preserve h.live.heads hh (k.left t h.ticket),
      preserve h.live.data (r := t.d1.val) h.live.last (k.right t h.ticket),
      h.live.stop,h.live.last⟩,h.count,h.peak⟩

def ticket (b k : Lengths n) (w : Writer n) : Ticket n :=
  ⟨b,⟨w.heads.pos,w.data.pos⟩,k,w.peak⟩

structure Placed (a b : Heap n) (i : ℕ) (t : Ticket n) (N : Input n) (p : ℕ) : Prop where
  valid : Valid b
  reader : Resident b i t N p
  size : b.book.size = a.book.size
  heads : b.heads.size = a.heads.size
  data : b.data.size = a.data.size
  others : ∀ l, l ≠ i → Keeps a b l

theorem placed (ha : Valid a) {pos : Lengths n} (h : Site a i (request N p) pos)
    {w : Writer n} (hw : Pool.Placed (store a pos) w (Forward.order N p)) :
    let s := ticket pos (request N p) w
    Placed a (install a i (Reservation.table w) s) i s N p := by
  let s := ticket pos (request N p) w
  let m := Reservation.table w
  have hc := Forward.covers N p
  obtain ⟨he,hu⟩ := Pool.request_eq N p
  have eh := hc.count.trans he.symm
  have ed := (Packed.contents_eq hc).trans hu.symm
  have hs : Sized s :=
    ⟨hw.stop.trans (congrArg (pos.heads.val + ·) eh),
      hw.last.trans (congrArg (pos.data.val + ·) ed)⟩
  have hv := install_valid (t := s) (mem := m) ha h hs hw.heads.size hw.data.size
  have hl : Pool.Live (store (install a i m s) s.stop) s.base (Forward.order N p) :=
    ⟨hw.heads.live,hw.data.live,hw.stop,hw.last⟩
  exact ⟨hv,⟨(install_edit h.empty m s).new,hl,rfl,
    Fin.ext (hw.peak.trans (Forward.loaded N p).2.1.symm)⟩,
    by simp [install],hv.left.trans (hw.heads.size.trans ha.left.symm),
    hv.right.trans (hw.data.size.trans ha.right.symm),
    install_keeps (t := s) (mem := m) (js := Forward.order N p) ha h hw.heads hw.data eh ed⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
