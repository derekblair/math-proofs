import MathProofs.DyadicRank.ElasticProbes
import MathProofs.DyadicRank.PageImage

/-! Build the page independently of stale bits. No external
page template or concurrency limit is an input to a claim. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
open Route (Input)
variable {n : ℕ} {s : Store (pageWidth n)}

def claim (s : Store (pageWidth n)) (N : Input n) (p : ℕ) :
    Option (ℕ × (ℕ × ℕ) × ℕ) × Store (pageWidth n) :=
  match provision n (universal n) with
  | none => (none,s)
  | some (a,c) =>
    match acquire a 0 N p with
    | (none,_) => (none,s)
    | (some bill,b) =>
      let z := s.meterInsert (encodePage b)
      (some (z.1.1,bill,c+z.2),z.1.2)

theorem claim_spec (h : s.Fits) (N : Input n) (p : ℕ) :
    let z := claim s N p
    z.1 = some (s.next,fees N p,setupFee n (universal n)+s.insertCost) ∧
      z.2.Fits ∧ z.2.live = insert s.next s.live ∧
      z.2.count = max s.count z.2.live.card ∧
      (∀ j, j ≠ s.next → z.2.read j = s.read j) ∧
      ∃ a t, z.2.read s.next = some (encodePage a) ∧ PageReady a ∧
        Resident a 0 t N p ∧ t.h0.val = 0 ∧ t.d0.val = 0 := by
  obtain ⟨a,he,ha,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty ha).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨b,t,hb,hf,hr,hl,hd⟩ := page_acquire ha hz N p
  obtain ⟨hs,hw,hk,_⟩ := insert_spec h (encodePage b)
  simp only [claim,he,hb,meterInsert_eq]
  exact ⟨True.intro,hs,insert_live h _,insert_peak h _,hk,b,t,hw,hf,hr,hl,hd⟩

theorem suspended (h : s.Fits) (N : Input n) (p : ℕ)
    (ops : List (Op (pageWidth n))) (hn : Op.drop s.next ∉ ops) :
    let b := run (claim s N p).2 ops
    b.Fits ∧ ∃ a t, b.read s.next = some (encodePage a) ∧ PageReady a ∧
      Resident a 0 t N p ∧ t.h0.val = 0 ∧ t.d0.val = 0 := by
  obtain ⟨_,hf,_,_,_,a,t,he,ha,hr,hl,hd⟩ := claim_spec h N p
  have hi : (claim s N p).2.read s.next ≠ none := by rw [he]; simp
  exact ⟨(run_peak hf ops).1,a,t,(held hf hi ops hn).trans he,ha,hr,hl,hd⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Elastic
