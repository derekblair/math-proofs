import MathProofs.DyadicRank.StoredSynthWinner
import MathProofs.DyadicRank.StoredFastProgram

/-! No order, rank promise, size advice or chosen formula enters
the generator. Competitors are used only in the proof. -/
namespace DyadicRank.StoredSynth
open StoredJet (Program Family)
open StoredFast (Literal coefficient)
open MomentLocal (quota)
open Tape.Ram (SimpleCode)
variable {n p q b r L : ℕ} {N : Fin n → List (Fin n)}

def family (N : Fin n → List (Fin n)) (p : ℕ) : Family n p :=
  fun a => (generate N p a.val).1

theorem generate_spec [NeZero q] (N : Fin n → List (Fin n)) (p : ℕ) :
    let y := generate N p q
    Literal q N y.1 ∧ SimpleCode y.1.code ∧ y.1.code.length = y.1.k+2 ∧
      y.1.k ≤ ceiling n p ∧ y.2 ≤ trials ((2+p)*n) y.1.k ∧
      ∀ W : Program n p, Literal q N W → SimpleCode W.code →
        W.code.length = W.k+2 → y.1.k ≤ W.k := by
  let t := table N p q
  obtain ⟨P,he,hv,hk⟩ := won t (ceiling n p) (witness N p)
  have hg : generate N p q = (P,(search t (ceiling n p)).2) := by
    change ((search t (ceiling n p)).1.getD ⟨0,[]⟩,(search t (ceiling n p)).2) = _
    simp only [he,Option.getD_some]
  rw [hg]
  exact ⟨(accepts_iff N P).mp hv.1,hv.2.1,hv.2.2,hk,(least t _ he P hv).2,
    fun W hw hs hl => (least t _ he W ⟨(accepts_iff _ _).mpr hw,hs,hl⟩).1⟩

theorem ready (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hl : quota n (Arena.entries N) r p * coefficient (depth o) p b ≤ L)
    (a : Radix.PrimeTape.Entry) (hq : a.val ≤ 2^b) (ho : (16 : ZMod a.val) ≠ 0) :
    let P := family N p a
    Literal a.val N P ∧ SimpleCode P.code ∧ P.code.length ≤ L ∧ P.k+1 ≤ L := by
  letI : NeZero a.val := ⟨a.property.ne_zero⟩
  obtain ⟨he,hs,ht,_,_,hm⟩ := generate_spec (q := a.val) N p
  obtain ⟨hw,hf,hk⟩ := StoredFast.selected o hn hr hp ha hl a hq ho
  let f := StoredFast.select N L p a
  have hwk := hm (StoredDag.program f) hw (StoredDag.simple_compile f hf)
    (StoredDag.compile_length f)
  have h : (generate N p a.val).1.k+2 ≤ L := (Nat.add_le_add_right hwk 2).trans hk
  exact ⟨he,hs,ht.trans_le h,(Nat.le_succ _).trans h⟩

end DyadicRank.StoredSynth
