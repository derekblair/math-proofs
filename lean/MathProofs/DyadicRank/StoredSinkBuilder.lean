import MathProofs.DyadicRank.StoredSinkRectangle
import MathProofs.DyadicRank.StoredNetSupply

/-! Direct issuance of the field builder before collision reduction.
The bank theorem uses the actual quota and directed rank hypothesis.
It does not price the construction of formulas and their input maps. -/
noncomputable section
namespace DyadicRank.StoredSink
open Route (Input)
open StoredJet (Site)
open StoredBuild (Carry Lists)
open StoredNet (builder allowance)
open StoredSource (capacity Saved)
open StoredNumber (width translated)
open MomentLocal (quota)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n p b r : ℕ} {N : Input n}

def compile (q : ℕ) [Fact q.Prime] (b : ℕ) (N : Input n) (B : Lists n)
    (d : ℕ) (vs : List (Fin n)) (k : ℕ) (C : Carry n (Site n p)) :
    Writer (StoredNet.compile q b N B d vs k C) := by
  induction d generalizing vs k C with
  | zero =>
    rw [StoredNet.compile]
    exact scalar _
  | succ d ih =>
    rw [StoredNet.compile]
    refine Writer.plus (Writer.plus (Writer.plus (ih _ _ _) (ih _ _ _)) ?_) ?_
    · exact rectangle q b _ _ _ _ _
    · exact rectangle q b _ _ _ _ _

def build (o : Order (Fin n)) (N : Input n) (p b L : ℕ)
    (q : Radix.PrimeTape.Entry) (d : Bank) : State (L+1) :=
  letI : Fact q.val.Prime := ⟨q.property⟩
  complete L (compile (p := p) q.val b N (StoredBuild.prepare N).1
    (depth o) o.vertices 0 (fun _ => [])) d

theorem build_eq (o : Order (Fin n)) (N : Input n) (p b L : ℕ)
    (q : Radix.PrimeTape.Entry) (d : Bank) :
    build o N p b L q d = prepare L (builder n p b o N q) d := by
  unfold build
  rw [complete_eq]
  rfl

theorem build_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices) (q : Radix.PrimeTape.Entry)
    (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) (d : Bank) :
    let L := quota n (Arena.entries N) r p * allowance n p b
    let P := builder n p b o N q
    let u := build o N p b L q d
    let m := P.code.length+1
    capacity n p L ≤ d.size →
      Window 0 (0+m*StoredSource.width (width n p P.k)) d u.bank ∧
      Saved 0 m u.bank 0 (translated P).code ∧
      u.pos.val = m ∧ u.cost ≤ price n p L := by
  obtain ⟨_,_,hl,hk⟩ := StoredNet.supplies n b hr hp o N hn ha q hq ho
  intro L P u m hd
  dsimp only [u]
  rw [build_eq]
  exact prepare_spec P hl hk hd

end DyadicRank.StoredSink
