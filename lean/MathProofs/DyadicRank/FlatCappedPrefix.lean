import MathProofs.DyadicRank.FlatCappedBoundary
import MathProofs.DyadicRank.FlatCappedStop

/-! Lengths and charges depend on the admitted prefix. Apart from
one reservation and its surveys there is no suffix allowance. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
variable {A B : ℕ} {front rest : List Op}

def cutPrice (A : ℕ) (front rest : List Op) :=
  tapeLimit front + front.length*reserveFee A 0 front.length 0 +
    stopPrice A (footprint front) (need start front).1 (need start front).2 rest

theorem Cut.prefix (hc : Cut A blank front rest) (hf : positive front) (ha : B+1 = 2^A) :
    let r := finiteRun A blank (front ++ rest)
    r.1.2 = view (drive (beginAt #[]) front).1 ∧
      (r.1.1 = true ↔ rest = []) ∧ r.2 ≤ cutPrice A front rest := by
  obtain ⟨_,_,_,hx⟩ := finiteTape hf ha
  obtain ⟨hu,_,hp⟩ := hx hc.1
  have he : (finiteRun A blank front).1.2 = view (drive (beginAt #[]) front).1 :=
    hu.trans (runTape_spec hf).1
  have hs := hc.2
  rw [he] at hs
  have hl := (from_zero hf).1
  have hz := (run_fits hf ha).mp hc.1
  obtain ⟨h,hm,hw,_⟩ := history #[] hf
  obtain ⟨hv,ht,hr⟩ := stopped_run h (hl.trans_le hz) ha hs
  rw [hl,hm,hw] at hr
  rw [run_append hc.1 rest,he]
  exact ⟨hv,ht,Nat.add_le_add hp hr⟩

theorem finite_prefix (ops : List Op) (ho : positive ops) (ha : B+1 = 2^A) :
    let r := finiteRun A blank ops
    ∃ front rest, ops = front ++ rest ∧ footprint front ≤ B ∧ Beyond B front rest ∧
      r.1.2 = view (drive (beginAt #[]) front).1 ∧ r.1.2.tape.length = footprint front ∧
      (r.1.1 = true ↔ rest = []) ∧ r.2 ≤ cutPrice A front rest := by
  obtain ⟨front,rest,he,hc⟩ := splitRun A blank ops
  subst ops
  obtain ⟨hf,_⟩ := positive_parts ho
  obtain ⟨hb,hn⟩ := (cut_iff ho ha).mp hc
  obtain ⟨hv,ht,hp⟩ := hc.prefix hf ha
  refine ⟨front,rest,rfl,hb,hn,hv,?_,ht,hp⟩
  rw [hv]
  exact (from_zero hf).1

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical.InPlace.Spool
