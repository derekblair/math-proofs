import MathProofs.DyadicRank.StoredRamBound

/-! Stage a different simple program at each prime. Its scratch
count can vary independently of its length. Both bounds are used
only at the prime being executed. -/
noncomputable section
namespace DyadicRank.StoredBatch
open Radix
open StoredJet (Family Program Site Implements divisor)
open StoredRam (FileOf registers opening readCost common each)
open Sieve.Pinned (Rows entry conversion)
variable {n p M L R b : ℕ} {N : Fin n → List (Fin n)} {o : Order (Fin n)}

def Ready (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Fin n → List (Fin n))
    (M R L : ℕ) (P : Family n p) :=
  ∀ q : PrimeTape.Entry, q.val ∈ (σ.run (divisor o N) (requests (WordSieve.bound n M p))).1 →
    @Implements n p q.val ⟨q.property⟩ o N R (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
    (P q).code.length ≤ L ∧ (P q).k+1 ≤ L

theorem of_formula (σ : PrimeTable.Screening) (o : Order (Fin n))
    {a : PrimeTape.Entry → Tape.Formula (Site n p)}
    (h : ∀ q : PrimeTape.Entry,
      q.val ∈ (σ.run (divisor o N) (requests (WordSieve.bound n M p))).1 →
      @Implements n p q.val ⟨q.property⟩ o N R (StoredDag.program (a q)) ∧
      Tape.Ram.SimpleFormula (a q) ∧ (StoredDag.keys (a q)).card+2 ≤ L) :
    Ready σ o N M R L (fun q => StoredDag.program (a q)) := by
  intro q hq
  obtain ⟨he,hs,hk⟩ := h q hq
  exact ⟨he,StoredDag.simple_compile _ hs,(StoredDag.compile_length (a q)).trans_le hk,
    (Nat.le_succ ((StoredDag.keys (a q)).card+1)).trans hk⟩

theorem ports (b : ℕ) (P : Program n p) (hl : P.code.length ≤ L) (hk : P.k+1 ≤ L) :
    opening b P ≤ common n p b L ∧ readCost b P ≤ each n p b L := by
  have hs : Fintype.card (FileOf P) ≤ registers n p L := by
    simp only [FileOf,Tape.Formula.File,Site,Sieve.Pinned.Role,Fintype.card_sum,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,registers]
    exact Nat.add_le_add le_rfl hk
  have ha := Nat.clog_mono_right 2 hs
  refine ⟨StoredRam.fee_mono b ha hl hs,?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.add_le_add_left ha b) 1)) _

def feed (b M : ℕ) (P : Family n p) (w : Rows n p) : Joint.Feed (Site n p) Unit :=
  fun q => StoredRam.feed b M (P q) w q

theorem good {P : Family n p} (hn : ∀ x, x ∉ N x) (w : Rows n p)
    (hw : ∀ j, Sieve.small M (w j)) (q : PrimeTape.Entry)
    (hg : q.val.Coprime (divisor o N)) (hq : q.val ≤ 2^b)
    (hP : @Implements n p q.val ⟨q.property⟩ o N R (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Joint.Good (fun _ => True) (feed b M P w) (fun j => entry N w j.1 j.2)
      (common n p b L) (conversion b M+each n p b L) q := by
  obtain ⟨he,hs,hl,hk⟩ := hP
  obtain ⟨ha,hc⟩ := ports b (P q) hl hk
  intro u hu
  obtain ⟨ho,ht,hi⟩ := StoredRam.good (o := o) hn w hw q hg hq he hs u hu
  exact ⟨ho,ht.trans ha,fun i => ⟨(hi i).1,(hi i).2.trans (Nat.add_le_add le_rfl hc)⟩⟩

end DyadicRank.StoredBatch
