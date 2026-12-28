import MathProofs.DyadicRank.StoredBatchDrain

/-! Run both passes on a caller-supplied bit slice. The logical
staging pass remains charged, as does reading each staged record
once to initialize the slice. The word files use their old ports. -/
noncomputable section
namespace DyadicRank.StoredBatch.Packed
open Arena (narrow)
open Batch (bits)
open Cache.Slots (transfer)
open Tape (Code stacked)
open Tape.Ram (pack addrBits framePort Matches SimpleCode)
open StoredRam (stage stage_spec fee)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {I : Type} [Fintype I] [DecidableEq I] {q b A k : ℕ} {d : Bank}

def extra (A n b a : ℕ) :=
  let w := stride b a
  n*(port A n w + framePort b a (bits n)) +
    n*(2*access A n w) + (n+1)*access A n w

def execute (q b A k : ℕ) (ps : Code I) (j : I) (x : I → ℕ) (d : Bank) :=
  let n := ps.length+1
  let m := stage q b ps
  let u := load A k n m.1 d
  let z := rise I q A k n n (pack b x) u.1 (narrow (bits n) 0)
  let r := pack b (fun i => if i = j then 1 else 0)
  let y := lower I q A k n z.bank (n+1) z.pos r
  (y.1,z.bank,m.2+u.2+z.cost+y.2+2*Fintype.card I*transfer (addrBits I) b)

set_option maxHeartbeats 1500000 in
theorem execute_eq [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I)
    (ha : stop k (ps.length+1) (stride b (addrBits I)) < 2^A)
    (hd : stop k (ps.length+1) (stride b (addrBits I)) ≤ d.size)
    (j : I) (x : I → ℕ) :
    let z := execute q b A k ps j x d
    let y := StoredRam.execute q b ps j x
    z.1 = y.1 ∧ Window k (stop k (ps.length+1) (stride b (addrBits I))) d z.2.1 ∧
      z.2.2 ≤ y.2+extra A (ps.length+1) b (addrBits I) := by
  let n := ps.length+1
  let m := stage q b ps
  let t := load A k n m.1 d
  let z := rise I q A k n n (pack b x) t.1 (narrow (bits n) 0)
  let r := pack b (fun i => if i = j then 1 else 0)
  have hm : (stage q b ps).1.size = ps.length+1 := (stage_spec hq ps).1
  obtain ⟨hi,hw,hc⟩ := load_spec m.1 hm ha hd
  obtain ⟨_,hp,hv,hu,hr⟩ := rise_spec hi ha q n (pack b x) (narrow (bits n) 0)
  obtain ⟨he,hl⟩ := lower_spec hv ha q (n+1) z.pos r
  dsimp only [execute,StoredRam.execute,StoredRam.width,extra]
  rw [hm,← hp]
  refine ⟨he,hw.trans hu,?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add le_rfl hc.le) hr) hl) _).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
theorem execute_spec [Fact q.Prime] (hq : q ≤ 2^b) (ps : Code I) (hs : SimpleCode ps)
    (ha : stop k (ps.length+1) (stride b (addrBits I)) < 2^A)
    (hd : stop k (ps.length+1) (stride b (addrBits I)) ≤ d.size)
    (j : I) (x : I → ZMod q) :
    let z := execute q b A k ps j (Tape.Words.regs x) d
    Matches z.1 (stacked j ps x).2.1 ∧
      Window k (stop k (ps.length+1) (stride b (addrBits I))) d z.2.1 ∧
      z.2.2 ≤ fee b (addrBits I) ps.length (Fintype.card I) +
        extra A (ps.length+1) b (addrBits I) := by
  obtain ⟨he,hw,hc⟩ := execute_eq hq ps ha hd j (Tape.Words.regs x)
  obtain ⟨hr,ht⟩ := StoredRam.execute_spec hq ps hs j x
  exact ⟨he.symm ▸ hr,hw,hc.trans (Nat.add_le_add_right ht _)⟩

end DyadicRank.StoredBatch.Packed
