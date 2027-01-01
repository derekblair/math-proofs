import MathProofs.DyadicRank.StoredDispatchCut
import MathProofs.DyadicRank.StoredWordMask

/-! Each directed cut supplies three operations. In particular a
source with no keys must still pass the source membership test. -/
noncomputable section
namespace DyadicRank.StoredPorts
open Route (Input Panel)
open StoredBank (build terms)
open StoredDispatch (Source Work opens probes relay)
variable {n : ℕ}

structure View (n : ℕ) where
  keys : Input n
  present : Fin n → Bool
  bit : Fin n → Fin n → ℕ

def view (P : Panel n) : View n :=
  ⟨Route.keys P,fun x => (Route.fetch P x).1.isSome,StoredStream.bit P⟩

theorem select_eq (P : Panel n) (xs : List (Fin n)) :
    xs.filter (view P).present = (StoredStream.select P xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons,ih,StoredStream.select]
    rfl

def pull (b q r : ℕ) (f : Source n) (P : View n)
    (s : Finset (Fin n)) (w : ℕ) (x : Work) :=
  let V := Matrix.of fun i : s => P.bit i.val
  let u := opens (f s (fun i => P.keys i.val))
  let z := build b q 0 0 r u V x.main x.pointers
  (terms q s V z.names z.coeff,Work.mk z.mem z.buf,
    z.fee + probes s.card w z.names.card * StoredStream.readRate n)

def columns (I : Type) (b q r : ℕ) (f : Source n) (P : View n)
    (xs ys : List (Fin n)) (x : Work) :=
  let z := pull b q r f P xs.toFinset ys.toFinset.card x
  let a := relay I b xs ys z.1 z.2.1
  (a.1,a.2.1,z.2.2+a.2.2)

theorem columns_eq (I : Type) (b q r : ℕ) (f : Source n) (P : Panel n)
    (xs ys : List (Fin n)) (x : Work) :
    columns I b q r f (view P) xs ys x = StoredDispatch.columns I b q r f P xs ys x := rfl

end DyadicRank.StoredPorts
