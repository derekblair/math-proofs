import MathProofs.DyadicRank.StoredPathStream
import MathProofs.DyadicRank.StoredPathView

/-! Discharge one root slot at a time. The cursor returned after the
left subtree supplies the first root of the right subtree. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredHit (port)
open Route (Panel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank fetch)
variable {n A : ℕ} {s : Heap} {m : Bank} {ps : List (Panel n)} {rs : List ℕ}

def pop (n A : ℕ) (m : Bank) (c : Cursor) : StoredPorts.View n × Cursor :=
  let z := fetch A c.pos c.bank
  let a := Bits.adc A c.pos A 0
  (view n A m z.1.val,⟨c.bank,a.1,c.fee+(port A z.2+a.2)⟩)

def Reads (A : ℕ) (m : Bank) : Cursor → List (Panel n) → Cursor → Prop
  | c, [], t => c = t
  | c, P::ps, t => (pop n A m c).1 = StoredPorts.view P ∧ Reads A m (pop n A m c).2 ps t

theorem split {c t : Cursor} (qs : List (Panel n)) (h : Reads A m c (ps++qs) t) :
    ∃ u, Reads A m c ps u ∧ Reads A m u qs t := by
  induction ps generalizing c with
  | nil => exact ⟨c,rfl,h⟩
  | cons P ps ih =>
    rw [List.cons_append,Reads] at h
    obtain ⟨u,ha,hb⟩ := ih h.2
    exact ⟨u,⟨h.1,ha⟩,hb⟩

theorem reads_spec (h : Forest A s ps rs) (c : Cursor)
    (he : (StoredRoots.scan A c.bank rs.length c.pos).1 = rs) :
    ∃ t, Reads A s.mem c ps t ∧ t.fee = c.fee+(StoredRoots.scan A c.bank rs.length c.pos).2 := by
  induction h generalizing c with
  | nil => exact ⟨c,rfl,rfl⟩
  | @cons P p ps rs h _ ih =>
    simp only [List.length_cons,StoredRoots.scan,List.cons.injEq] at he
    obtain ⟨t,ht,hc⟩ := ih (pop n A s.mem c).2 he.2
    refine ⟨t,⟨?_,ht⟩,hc.trans (Nat.add_assoc _ _ _)⟩
    dsimp only [pop]
    rw [he.1,view_eq h]

end DyadicRank.StoredPath
