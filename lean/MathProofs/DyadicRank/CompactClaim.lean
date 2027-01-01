import MathProofs.DyadicRank.CompactTrace

/-! A failed preflight returns before building a temporary page.
On success the ordinary insertion checks capacity again. Both scans
are charged. No frame or page is retained at a vacant handle. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
open Route (Input)
variable {n m c : ℕ} {a : Pool m c}

def Pool.gate (a : Pool m c) (w : ℕ) : Bool × ℕ :=
  let j := search a m 0
  let z := a.tally m
  (decide (0 < w ∧ j.1 < m ∧ z.1+w ≤ c),j.2+z.2)

theorem gate_eq (a : Pool m c) (w : ℕ) : a.gate w = (decide (a.Room w),a.scanCost) := by
  simp only [Pool.gate,(gap_spec a).2.2.2,tally_eq,Pool.Room,Pool.scanCost]

theorem room_page (a : Pool m c) (n : ℕ) :
    a.Room (pageWidth n) ↔ (∃ i < m, a.len i = 0) ∧ a.pos m+pageBits n ≤ c := by
  have hp : 0 < pageWidth n := by unfold pageWidth; omega
  rw [Pool.Room,and_iff_right hp,gap_lt,pageWidth_eq]

def claim (a : Pool m c) (N : Input n) (p : ℕ) :
    (Option (ℕ × ℕ × ℕ) × Pool m c) × ℕ :=
  let g := a.gate (pageWidth n)
  if g.1 then
    match provision n (universal n) with
    | none => ((none,a),g.2)
    | some (b,f) =>
      match acquire b 0 N p with
      | (none,_) => ((none,a),g.2+f)
      | (some bill,u) =>
        let t := a.insert (encodePage u)
        ((t.1.1.map (fun i => (i,bill)),t.1.2),g.2+f+t.2)
  else ((none,a),g.2)

def Pool.claimCost (a : Pool m c) (n : ℕ) :=
  a.scanCost + setupFee n (universal n) + a.insertCost (pageWidth n)

theorem claim_reject (hr : ¬ a.Room (pageWidth n)) (N : Input n) (p : ℕ) :
    claim a N p = ((none,a),a.scanCost) := by
  simp only [claim,gate_eq,decide_eq_true_eq,ite_eq_right hr]

theorem claim_spec (h : a.Fits) (hr : a.Room (pageWidth n)) (N : Input n) (p : ℕ) :
    let q := claim a N p
    q.1.1 = some (a.gap,fees N p) ∧ q.2 = a.claimCost n ∧
      q.1.2.Fits ∧ q.1.2.pos m = a.pos m + pageWidth n ∧
      (∀ j, j ≠ a.gap → ∀ v, q.1.2.read j v = a.read j v) ∧
      ∃ u t, q.1.2.read a.gap (pageWidth n) = some (encodePage u) ∧
        PageReady u ∧ Resident u 0 t N p ∧ t.h0.val = 0 ∧ t.d0.val = 0 := by
  obtain ⟨b,he,hb,hv⟩ := provision_spec (universal_ports n)
  have hz := (page_empty hb).mpr (hv 0 (by change 0 < 1; decide))
  obtain ⟨u,t,hu,hf,ht,hl,hd⟩ := page_acquire hb hz N p
  obtain ⟨hi,hc,hs,hp,hx,ha⟩ := insert_spec h hr (encodePage u)
  simp only [claim,gate_eq,decide_eq_true_eq,ite_eq_left hr,he,hu,hi,Option.map_some,hc]
  exact ⟨trivial,rfl,hs,hp,ha,u,t,hx,hf,ht,hl,hd⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction
