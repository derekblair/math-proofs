import MathProofs.DyadicRank.StoredHeadTransit
import MathProofs.DyadicRank.StoredHeadSweep

/-! The recursive call receives updated pointers for immediate
serialization. Only the restored pointers drive the next poll. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open MomentStream (readWord)
open StoredStream (heads pick test peel)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] [Fintype I] {n A B : ℕ}

def buffered (n B : ℕ) (d : Bank) :
    ℕ → Bank → (I → Option (Word A)) → List (Fin n × Finset I) × ℕ
  | 0, _, _ => ([],0)
  | k+1, s, c =>
    let z := transit B s c
    let u := fun i => readWord n d (z.1 i)
    let f := fun i => (u i).1.toList
    let v := ∑ i, (u i).2.2
    let a := pick (heads f)
    match a.1 with
    | none => ([],v+a.2+z.2.2)
    | some j =>
      let chk := fun i => test j (f i)
      let hits := Finset.univ.filter (fun i => (chk i).1 = true)
      let t := buffered n B d k z.2.1 (fun i => if (chk i).1 then (u i).2.1 else z.1 i)
      ((j,hits)::t.1,v+(a.2+∑ i, (chk i).2)+t.2+z.2.2)

theorem unfold_buffered (d : Bank) (k : ℕ) (s : Bank) (c : I → Option (Word A)) :
    buffered n B d (k+1) s c =
      let z := transit B s c
      let a := pick (heads (peek n d z.1))
      match a.1 with
      | none => ([],traffic n d z.1+a.2+z.2.2)
      | some j =>
        let p := peel j (peek n d z.1)
        let t := buffered n B d k z.2.1 (fun i => move j d (z.1 i))
        ((j,p.1)::t.1,traffic n d z.1+(a.2+p.2.2)+t.2+z.2.2) := by
  delta peek
  simp only [buffered,look,traffic,move,peel]
  cases (pick (heads (fun i => (readWord n d ((transit B s c).1 i)).1.toList))).1 <;> rfl

end DyadicRank.StoredHead
