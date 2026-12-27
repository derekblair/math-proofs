import MathProofs.DyadicRank.LinkedHeads
import MathProofs.DyadicRank.PackedWriter

/-! Drain each qualifying chain directly into the packed image writer.
The head is cleared even if the endpoint or threshold test fails. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Packed
variable {n L : ℕ}

def follow (stride : ℕ) (a : Nodes n) : ℕ → ℕ → Row n L → Row n L
  | 0, _, w => w
  | d+1, i, w =>
    match nodeAt a i with
    | none => w
    | some (x,j) => follow stride a d j (appendImage stride w x)

theorem follow_spec (stride : ℕ) {a : Nodes n} {xs : List (Fin n)} {i : ℕ}
    (hc : Chain a i xs) (w : Row n L) :
    follow stride a xs.length i w = appendImages stride xs w := by
  induction xs generalizing i w with
  | nil => rfl
  | cons x xs ih =>
    rw [Chain] at hc
    obtain ⟨_,j,hj,ht⟩ := hc
    simp only [List.length_cons,follow,hj,appendImages]
    exact ih ht _

structure Sink (n L : ℕ) where
  heads : Heads n
  out : Builder n L

def flush (p fixed stride : ℕ) (x : Fin n) (a : Nodes n) (s : Sink n L) (y : Fin n) :
    Sink n L :=
  let h := lookup s.heads y
  let out := if x ≠ y ∧ p ≤ h.1 then
      let w : Row n L := ⟨s.out.table.images,s.out.used,Arena.narrow L (fixed+1),0⟩
      finishRow s.out (x,y) (follow stride a h.1 h.2 w)
    else s.out
  ⟨s.heads.setIfInBounds y.val (cell n 0 0),out⟩

structure Pending (a : Nodes n) (f : Fin n → List (Fin n)) (ys : List (Fin n))
    (h : Heads n) : Prop where
  width : h.size = n
  ready : ∀ y ∈ ys, (lookup h y).1 = (f y).length ∧ Chain a (lookup h y).2 (f y)
  clear : ∀ y ∉ ys, lookup h y = (0,0)

variable {a : Nodes n} {f : Fin n → List (Fin n)} {ys : List (Fin n)}
  {s : Sink n L} {y : Fin n}

theorem Pending.next {h : Heads n} (hp : Pending a f (y::ys) h) (hn : y ∉ ys) :
    Pending a f ys (h.setIfInBounds y.val (cell n 0 0)) := by
  refine ⟨by rw [Array.size_setIfInBounds,hp.width],?_,?_⟩
  · intro z hz
    have ne : z ≠ y := fun he => hn (he ▸ hz)
    rw [lookup_set hp.width,if_neg ne]
    exact hp.ready z (List.mem_cons_of_mem _ hz)
  · intro z hz
    rw [lookup_set hp.width]
    split
    · exact unpack_zero n
    next he => exact hp.clear z (by simp [he,hz])

theorem flush_out (p fixed stride : ℕ) (x : Fin n) (hp : Pending a f (y::ys) s.heads) :
    (flush p fixed stride x a s y).out =
      if x ≠ y ∧ enough p (f y) = true then appendJob fixed stride s.out ((x,y),f y)
      else s.out := by
  obtain ⟨hd,hc⟩ := hp.ready y (by simp)
  simp only [flush,hd,enough_iff,follow_spec stride hc,appendJob,loadRow]

theorem flush_fold (p fixed stride : ℕ) (x : Fin n) (s : Sink n L)
    (hp : Pending a f ys s.heads) (hn : ys.Nodup) :
    let z := ys.foldl (flush p fixed stride x a) s
    Blank n z.heads ∧ z.out = (offer p x f ys).foldl (appendJob fixed stride) s.out := by
  induction ys generalizing s with
  | nil => exact ⟨⟨hp.width,fun y => hp.clear y (by simp)⟩,rfl⟩
  | cons y ys ih =>
    obtain ⟨hy,ht⟩ := List.nodup_cons.mp hn
    obtain ⟨hb,ho⟩ := ih (flush p fixed stride x a s y) (hp.next hy) ht
    refine ⟨hb,ho.trans ?_⟩
    rw [flush_out (s := s) p fixed stride x hp]
    by_cases he : x ≠ y ∧ enough p (f y) = true <;> simp only [offer,he,if_true,if_false,List.foldl_cons]

end DyadicRank.Sieve.Pinned.Discovery.Linked
