import MathProofs.DyadicRank.FlatSupplyHold

/-! The admission path is used with a fitting layout and room for
the initial page. Subsequent edits can fail. The saved fee includes
the cost of provisioning and the probes of all intervening edits. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Route (Input)
variable {A m c n : ℕ}

def issue (A m c : ℕ) (N : Input n) (p : ℕ) (ops : List Op) :
    (Option (ℕ × ℕ × ℕ) × Memory A) × ℕ :=
  let r := obtainBank (empty A) 0 m c
  let b := r.1.2
  match r.1.1 with
  | none => ((none,b),r.2)
  | some _ =>
    let t := claimHere 0 m c b.data N p
    match t.1.1 with
    | none => ((none,b),setup A 0 m c+bill b+t.2)
    | some ticket =>
      let v := play 0 m c t.1.2 ops
      ((some ticket,{b with data := v.1.2}),setup A 0 m c+bill b+t.2+v.2)

theorem issue_spec (hz : stop 0 m c < 2^A) (hm : 0 < m) (hc : pageWidth n ≤ c)
    (N : Input n) (p : ℕ) (ops : List Op) (hi : Op.drop 0 ∉ ops) :
    let r := issue A m c N p ops
    r.1.1 = some (0,fees N p) ∧ Sized r.1.2 (stop 0 m c) ∧
      r.2 ≤ setup A 0 m c + (20*A+22)*stop 0 m c +
        setupFee n (universal n) + (ops.length+2)*editLimit m c ∧
      ∃ a : Pool m c, Image 0 a r.1.2.data ∧ Suspended a 0 N p := by
  obtain ⟨he,hu,h,_,hb⟩ := supply hz
  obtain ⟨hg,hr⟩ := first_page hm hc
  obtain ⟨ht,hp,e⟩ := h.claim_eq hr N p
  obtain ⟨hq,hf,ha,_,_,hs⟩ := claim_spec h.fits hr N p
  obtain ⟨_,hv,g⟩ := e.image.play_spec ops
  have f : Suspended (claim (boot m c).1 N p).1.2 (boot m c).1.gap N p := hs
  rw [hg] at hq f
  simp only [issue,he,ht,hq]
  refine ⟨trivial,hu.update _ (g.frame.size.trans e.frame.size),?_,_,
    g.image,f.survives ha ops hi⟩
  have h₁ := scan_le (boot m c).1
  have h₂ := insertCost_le hr
  have h₃ := probes_le ha ops
  simp only [hp,hf,hv,Pool.claimCost,Nat.add_mul ops.length]
  have h₄ : 2*(m*cursorWidth c) ≤ editLimit m c := by unfold editLimit; omega
  omega

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat.Physical
