import MathProofs.DyadicRank.StoredMeterCount
import MathProofs.DyadicRank.StoredPathCompile

/-! Keep two counters next to the producer. Differences of the returned
and inherited term counts give the two ranks, including in bad reduction.
The mask counter reuses the two spans and the common scan width. -/
noncomputable section
namespace DyadicRank.StoredMeter
open StoredJet (Site)
open StoredBuild (Lists Carry)
open StoredDispatch (Source Work probes)
open StoredNet (plus)
open StoredPorts (turn)
open StoredPath (Cursor pop wire)
open StoredFlat (panels)
open Route (Tables)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p A : ℕ} {m : Bank} {c t : Cursor}

structure Run (n p : ℕ) where
  result : StoredPath.Result n p
  binary : ℕ
  filters : ℕ

def compile (A : ℕ) (m : Bank) (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n) :
    ℕ → List (Fin n) → Cursor → ℕ → Carry n (Site n p) → Work → Run n p
  | 0, _, c, _, _, x =>
    ⟨⟨((StoredNet.scalar (.lit 0),x,0),c),StoredSink.Circuit.scalar _⟩,0,0⟩
  | h+1, vs, c, k, C, x =>
    let P := pop n A m c
    let Q := pop n A m P.2
    let s := left vs
    let t := right vs
    let a := turn D b q r f B P.1 Q.1 s t k C x
    let v := turn D b q r f B Q.1 P.1 t s k C a.2.1
    let l := compile A m D b q r f B h s Q.2 a.1.next a.1.carry v.2.1
    let u := compile A m D b q r f B h t l.result.out.2 v.1.next v.1.carry l.result.out.1.2.1
    let w := ∑ y ∈ vs.toFinset, StoredBuild.width B y
    let g := 2*w*(p*(a.1.span+v.1.span))
    let i := probes s.length t.length (a.1.next-k)
    let j := probes t.length s.length (v.1.next-k)
    let z := plus (plus (plus l.result.out.1.1 u.result.out.1.1) a.1.body) v.1.body
    let fee := l.result.out.1.2.2+u.result.out.1.2.2+a.2.2+v.2.2+g*(StoredStream.width n+1)
    let wa := wire D b q r f B P.1 Q.1 s t k C x
    let wv := wire D b q r f B Q.1 P.1 t s k C a.2.1
    ⟨⟨((z,u.result.out.1.2.1,fee),u.result.out.2),
       ((l.result.producer.plus u.result.producer).plus wa).plus wv⟩,
      l.binary+u.binary+(i+j),l.filters+u.filters+g⟩

theorem regroup (w p a b f : ℕ) :
    2*w*(p*(a+b))*f = (w*f+w*f)*(p*(a+b)) := by ring

set_option maxHeartbeats 2300000 in
theorem compile_eq (D b q r : ℕ) [Fact q.Prime] (f : Source n) (B : Lists n)
    (h : ℕ) (vs : List (Fin n)) (T : Tables n h)
    (hr : StoredPath.Reads A m c (panels n h T) t)
    (k : ℕ) (C : Carry n (Site n p)) (x : Work) :
    (compile A m D b q r f B h vs c k C x).result.out =
      (StoredDispatch.compile D b q r f B h vs T k C x,t) := by
  induction h generalizing vs c k C x t with
  | zero =>
    rw [panels,StoredPath.Reads] at hr
    subst t
    rfl
  | succ h ih =>
    rw [panels,StoredPath.Reads,StoredPath.Reads] at hr
    obtain ⟨hp,hq,hw⟩ := hr
    obtain ⟨u,hl,hu⟩ := StoredPath.split _ hw
    simp only [compile,hp,hq,StoredPorts.turn_eq,ih _ T.ll hl,ih _ T.rr hu,
      StoredDispatch.compile,StoredStream.paths_eq,regroup]

end DyadicRank.StoredMeter
