import MathProofs.DyadicRank.NeighborBuild

/-! Issue one stamp-table operation per forward input symbol.
The reversed lists occur only in the specification. The natural
counter charges input symbols and never serves as an address. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Forward
open Route (Input)
open Neighbor (Buffer Writer Index Installed vertices view takeKey)
variable {n : ℕ}

def mirror (N : Input n) : Input n := fun x => (N x).reverse

def accept (x : Fin n) (s : Buffer n × ℕ) (y : Fin n) :=
  (takeKey x y s.1,s.2+1)

theorem accept_spec (x : Fin n) (ys : List (Fin n)) (a : Buffer n) (m : ℕ) :
    ys.foldl (accept x) (a,m) = (ys.reverse.foldr (takeKey x) a,m+ys.length) := by
  induction ys generalizing a m with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,accept,ih,List.reverse_cons,List.foldr_append,
      List.foldr_cons,List.foldr_nil,List.length_cons]
    exact Prod.ext rfl (show m+1+ys.length = m+(ys.length+1) by omega)

def place (N : Input n) (w : Writer n) (x : Fin n) : Writer n :=
  let r := (N x).foldl (accept x) (w.buf,w.raw)
  ⟨w.dir.setIfInBounds x.val (w.buf.pos,r.1.pos),r.1,r.2⟩

/-- Changing which occurrence wins lets the same directory invariant
apply without a spool or even a bound on the raw input length. -/
theorem place_eq (N : Input n) {R : ℕ} (hr : Neighbor.FitsInput (mirror N) R) :
    place N = Neighbor.place R (mirror N) := by
  funext w x
  obtain ⟨hd,he,_⟩ := Neighbor.spool_spec (mirror N x) (hr x)
  let t := Neighbor.spool R (mirror N x)
  have ht := Neighbor.read_zero t.data (takeKey x) t.pos w.buf (mirror N x) hd he
  dsimp only [t] at ht
  simp only [place,accept_spec,Neighbor.place,Neighbor.ingest,ht,he]
  simp only [mirror,List.length_reverse]

def index (N : Input n) : Index n × ℕ :=
  let w := vertices (place N) (Neighbor.initial n)
  (view w,w.raw)

theorem index_spec (N : Input n) :
    Installed (mirror N) (index N).1 ∧ (index N).2 = rawCount N := by
  have hr := Neighbor.fits_total (mirror N)
  have he : index N = Neighbor.build (Cache.Slots.Deferred.cursorWidth (rawCount (mirror N)))
      (mirror N) := by unfold index Neighbor.build; rw [place_eq N hr]
  rw [he]
  obtain ⟨h,m⟩ := Neighbor.build_spec hr
  exact ⟨h,m.trans (by simp only [rawCount,mirror,List.length_reverse])⟩

def source (N : Input n) (p : ℕ) : Index n × ℕ :=
  if p = 0 then (⟨#[],#[]⟩,0) else index N

theorem source_spec (N : Input n) {p : ℕ} (hp : p ≠ 0) :
    Installed (mirror N) (source N p).1 ∧ (source N p).2 = rawCount N := by
  rw [source,ite_eq_right hp]
  exact index_spec N

end DyadicRank.Sieve.Pinned.Discovery.Forward
