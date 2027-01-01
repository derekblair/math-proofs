import MathProofs.DyadicRank.StoredPathWire

/-! Fetch a pair of records for each internal node. No root counts,
lists of views or externally supplied row dictionaries are inputs. -/
noncomputable section
namespace DyadicRank.StoredPath
open StoredJet (Site)
open StoredBuild (Lists Carry)
open StoredDispatch (Source Work)
open StoredNet (Net plus)
open StoredPorts (turn)
open StoredFlat (panels)
open Route (Tables)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p A : ℕ} {m : Bank} {c t : Cursor}

structure Result (n p : ℕ) where
  out : (Net (Site n p) Unit × Work × ℕ) × Cursor
  producer : StoredSink.Circuit out.1.1

def compile (A : ℕ) (m : Bank) (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n) :
    ℕ → List (Fin n) → Cursor → ℕ → Carry n (Site n p) → Work → Result n p
  | 0, _, c, _, _, x => ⟨((StoredNet.scalar (.lit 0),x,0),c),StoredSink.Circuit.scalar _⟩
  | h+1, vs, c, k, C, x =>
    let P := pop n A m c
    let Q := pop n A m P.2
    let a := turn D b q r f B P.1 Q.1 (left vs) (right vs) k C x
    let v := turn D b q r f B Q.1 P.1 (right vs) (left vs) k C a.2.1
    let l := compile A m D b q r f B h (left vs) Q.2 a.1.next a.1.carry v.2.1
    let u := compile A m D b q r f B h (right vs) l.out.2 v.1.next v.1.carry l.out.1.2.1
    let w := (∑ y ∈ vs.toFinset, StoredBuild.width B y)*(StoredStream.width n+1)
    let g := (w+w)*(p*(a.1.span+v.1.span))
    let z := plus (plus (plus l.out.1.1 u.out.1.1) a.1.body) v.1.body
    let wa := wire D b q r f B P.1 Q.1 (left vs) (right vs) k C x
    let wv := wire D b q r f B Q.1 P.1 (right vs) (left vs) k C a.2.1
    ⟨((z,u.out.1.2.1,l.out.1.2.2+u.out.1.2.2+a.2.2+v.2.2+g),u.out.2),
      ((l.producer.plus u.producer).plus wa).plus wv⟩

set_option maxHeartbeats 2000000 in
theorem compile_eq (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (h : ℕ) (vs : List (Fin n)) (T : Tables n h) (hr : Reads A m c (panels n h T) t)
    (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    (compile A m D b q r f B h vs c k C x).out =
      (StoredDispatch.compile D b q r f B h vs T k C x,t) := by
  induction h generalizing vs c k C x t with
  | zero =>
    rw [panels,Reads] at hr
    subst t
    rfl
  | succ h ih =>
    rw [panels,Reads,Reads] at hr
    obtain ⟨hp,hq,hw⟩ := hr
    obtain ⟨u,hl,hu⟩ := split _ hw
    simp only [compile,hp,hq,StoredPorts.turn_eq,ih _ T.ll hl,ih _ T.rr hu,
      StoredDispatch.compile,StoredStream.paths_eq]

end DyadicRank.StoredPath
