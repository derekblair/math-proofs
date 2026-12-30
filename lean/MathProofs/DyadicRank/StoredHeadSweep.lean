import MathProofs.DyadicRank.StoredHeadPoll

/-! Drive both passes from the same vector of decoded words.
Fuel caps the number of columns. A last unsuccessful poll may
take place even though it produces no packet. -/
noncomputable section
namespace DyadicRank.StoredHead
open Arena (Word)
open MomentStream (readWord)
open StoredStream (heads pick peel test)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {I : Type} [LinearOrder I] [Fintype I] {n A : ℕ}

def sweep (n : ℕ) (d : Bank) :
    ℕ → (I → Option (Word A)) → List (Fin n × Finset I) × ℕ
  | 0, _ => ([],0)
  | k+1, c =>
    let u := fun i => readWord n d (c i)
    let f := fun i => (u i).1.toList
    let v := ∑ i, (u i).2.2
    let a := pick (heads f)
    match a.1 with
    | none => ([],v+a.2)
    | some j =>
      let chk := fun i => test j (f i)
      let hits := Finset.univ.filter (fun i => (chk i).1 = true)
      let t := sweep n d k (fun i => if (chk i).1 then (u i).2.1 else c i)
      ((j,hits)::t.1,v+(a.2+∑ i, (chk i).2)+t.2)

theorem unfold_sweep (d : Bank) (k : ℕ) (c : I → Option (Word A)) :
    sweep n d (k+1) c =
      let a := pick (heads (peek n d c))
      match a.1 with
      | none => ([],traffic n d c+a.2)
      | some j =>
        let p := peel j (peek n d c)
        let t := sweep n d k (fun i => move j d (c i))
        ((j,p.1)::t.1,traffic n d c+(a.2+p.2.2)+t.2) := by
  delta peek
  simp only [sweep,look,traffic,move,peel]
  cases (pick (heads (fun i => (readWord n d (c i)).1.toList))).1 <;> rfl

end DyadicRank.StoredHead
