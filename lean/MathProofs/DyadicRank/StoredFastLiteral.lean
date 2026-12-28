import MathProofs.DyadicRank.StoredBatchRound
import MathProofs.DyadicRank.StoredCutPolynomial

/-! Specify the output on dual inputs directly by the assignment
polynomial. Once a program meets this specification, its reverse
sweep needs no assumptions about how the host was factored. -/
noncomputable section
namespace DyadicRank.StoredFast
open Radix
open StoredJet (Program Family Site)
open StoredRam (Correct common each)
open StoredBatch.Packed (feed space surcharge)
open Tape (run stacked stacked_spec jet mark profile_entry)
open Tape.Formula (initial slot all_eq)
open Sieve.Pinned (Rows entry weights conversion all_entries value_circuit)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {n p M q b L : ℕ} {N : Fin n → List (Fin n)}

def Literal (q : ℕ) (N : Fin n → List (Fin n)) (P : Program n p) :=
  ∀ v : Site n p → DualNumber (ZMod q),
    run P.code (initial P.k v) (slot (Site n p) P.k 0) =
      StoredCut.polynomial N p (DualNumber (ZMod q)) v

theorem literal_correct {P : Program n p} (hP : Literal q N P) (w : Rows n p) :
    Correct q N P w := by
  let x := weights (ZMod q) w
  let u := initial P.k x
  let j := slot (Site n p) P.k 0
  intro i
  have he : jet u (mark u (.inl i)) = initial P.k (jet x (mark x i)) := by
    funext k
    cases k <;> apply TrivSqZeroExt.ext <;> simp [u,initial,jet,mark]
  change u (.inl i) * (stacked j P.code u).2.1 (.inl i) = _
  rw [(stacked_spec _ _ _).2.1,profile_entry,he,hP _,StoredCut.apply_poly]
  have hv := all_entries (R := ZMod q) N w i.1 i.2
  rw [all_eq,value_circuit] at hv
  exact hv

theorem good_literal {P : Family n p} (w : Rows n p) (hw : ∀ j, Sieve.small M (w j))
    (q : PrimeTape.Entry) (hq : q.val ≤ 2^b)
    (hP : Literal q.val N (P q) ∧ Tape.Ram.SimpleCode (P q).code ∧
      (P q).code.length ≤ L ∧ (P q).k+1 ≤ L) :
    Joint.Good (fun d : Bank => space n p b L ≤ d.size) (feed b M L P w)
      (fun j => entry N w j.1 j.2)
      (common n p b L+surcharge n p b L) (conversion b M+each n p b L) q := by
  obtain ⟨he,hs,hl,hk⟩ := hP
  obtain ⟨ha,hc⟩ := StoredBatch.ports b (P q) hl hk
  obtain ⟨_,ht,hi⟩ := StoredRam.good_correct w hw q hq (literal_correct he w) hs () trivial
  intro d hd
  obtain ⟨hz,ho,hv⟩ := StoredBatch.Packed.compare P w q hq hl hk d hd M
  refine ⟨hd.trans_eq hz.symm,ho.trans (Nat.add_le_add_right (ht.trans ha) _),fun i => ?_⟩
  rw [hv]
  exact ⟨(hi i).1,(hi i).2.trans (Nat.add_le_add le_rfl hc)⟩

end DyadicRank.StoredFast
