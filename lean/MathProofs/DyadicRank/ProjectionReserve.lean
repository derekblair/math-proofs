import MathProofs.DyadicRank.CountSizing
import MathProofs.DyadicRank.RamOpening

/-! Reserve a single reusable projection workspace before screening.
The size depends only on lengths already read by the count writer.
The stack plan and its peak appear only in the proof of sufficiency. -/
noncomputable section
namespace DyadicRank.Cache.Slots.Deferred.Direct
open Arena Route Sparse Finset
open BufferStack (peak)

variable {n d p r : ℕ} {h : Heap n} {N : Input n} {xs ys vs : List (Fin n)}

private theorem block_reservation (L start : ℕ) (t : Index h p (panel N xs ys).1)
    (hr : (cut (host N) xs.toFinset ys.toFinset).rank ≤ r) :
    let a := reference h p xs
    peak (frames (locate L start a)) ≤ 1+256*a.counts.size ∧ a.counts.size ≤ n*r := by
  let z := chosen h p xs
  have hx : (keys z.ids).card ≤ xs.toFinset.card := by
    simpa only [Fintype.card_coe] using card_le_univ (keys z.ids)
  have hn : xs.toFinset.card ≤ n := by simpa using card_le_univ xs.toFinset
  have he : (reference h p xs).counts.size = xs.toFinset.card*(keys z.ids).card :=
    counts_size h p xs z
  dsimp only
  rw [he,← mul_assoc]
  exact ⟨Shared.projection_peak hx,Nat.mul_le_mul hn (chosen_rank t hr)⟩

private theorem combine {p q a b c : ℕ}
    (ha : p ≤ 1+256*a ∧ a ≤ c) (hb : q ≤ 1+256*b ∧ b ≤ c) :
    max p q ≤ 1+256*max a b ∧ max a b ≤ c := by omega

theorem longest_spec (L start : ℕ) (t : Represents h d p (route N d vs).1)
    (hr : bounded (host N) r d vs) :
    let f := snapshot h d vs p
    peak (layout d vs (guide L d vs start f)).1 ≤ 1+256*longest d vs f ∧
      longest d vs f ≤ n*r := by
  induction d generalizing vs p start with
  | zero => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | succ d ih =>
    simp only [Represents,route] at t
    obtain ⟨hx,hy,hl,hu⟩ := split_bounds hr
    let a := h.read (p-1)
    let j := start + (flatten d (left vs) (snapshot h d (left vs) a.1)).length
    let k := j + (flatten d (right vs) (snapshot h d (right vs) a.2)).length
    let m := k + (reference h (h.read p).1 (left vs)).counts.toList.length
    have el := ih start t.2.1 hl
    have eu := ih j t.2.2.1 hu
    have ex := block_reservation L k t.2.2.2.1 hx
    have ey := block_reservation L m t.2.2.2.2 hy
    have e := combine (combine el eu) (combine ex ey)
    simp only [snapshot,guide,layout,peak,longest]
    exact e

/-- One comparison and selection per rectangle, one addition with
carry and one store of the reservation. The shift is fixed wiring. -/
def reservationFee (α L d : ℕ) :=
  directoryFee d*(2*(L+1)) + α + transfer α α

def reserveTape (α L d : ℕ) (vs : List (Fin n)) (f : Archive d vs) :=
  let s := sizeCounts L d vs f ⟨0,0,0⟩
  let z := Bits.adc α s.total (256*s.high) 1
  (writeWithCapacity α L d vs f s.total,narrow α z.1,s.extra+z.2+transfer α α)

theorem reserveTape_eq (α L : ℕ) (f : Archive d vs)
    (ht : (flatten d vs f).length < 2^L)
    (hs : (flatten d vs f).length + (1+256*longest d vs f) < 2^α) :
    reserveTape α L d vs f =
      (writeTape α L d vs f,narrow α ((flatten d vs f).length + (1+256*longest d vs f)),
        reservationFee α L d) := by
  have he := sizeCounts_spec (L := L) f ⟨0,0,0⟩ (by simpa using ht) (by change 0 < 2^L; positivity)
  have hm := measureCounts_spec (L := L) f 0 (by simpa using ht)
  have hz := Bits.adc_spec α (flatten d vs f).length (256*longest d vs f) 1
    (by omega) (by omega) (by decide)
  rw [add_assoc,add_comm (256*longest d vs f) 1] at hz
  simp only [reserveTape,he,zero_add,max_eq_right (Nat.zero_le _),hz,writeTape,hm,reservationFee]

theorem reserveTape_spec {o : Order (Fin n)} {v : Image n} (e : Ready o N v)
    (hr : bounded (host N) r (depth o) o.vertices) (α : ℕ) :
    let d := depth o
    let L := tapeWidth n d
    let addr := ramWidth n d α
    let f := snapshot v.mem d o.vertices v.root
    let u := writeTape addr L d o.vertices f
    let z := reserveTape addr L d o.vertices f
    z.1 = u ∧ z.2.2 = reservationFee addr L d ∧
      z.2.1.val = u.1.size + (1+256*longest d o.vertices f) ∧
      required u.1 u.2.1 ≤ z.2.1.val ∧ z.2.1.val ≤ d*n*r+Shared.capacity n r := by
  intro d L addr f u z
  have ht := snapshot_fits o v e
  have he : u.1.size = (flatten d o.vertices f).length :=
    (writeTape_spec addr f ht).1.symm.trans
      ((measureCounts_spec (L := L) f 0 (by simpa using ht)).trans (zero_add _))
  have hb (k : ℕ) (hk : bounded (host N) k d o.vertices) :
      (flatten d o.vertices f).length + (1+256*longest d o.vertices f) ≤
        d*n*k+Shared.capacity n k := by
    rw [← he,Shared.capacity,mul_assoc 256]
    exact Nat.add_le_add (answer_length e hk addr).1
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (longest_spec L 0 e.tree hk).2) _)
  have hw : d*n*n+Shared.capacity n n < 2^addressWidth n d :=
    Nat.le_pow_clog (by decide) (d*n*n+Shared.capacity n n+1)
  have hs := (hb n (host_bound N _ _)).trans_lt
    (hw.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right α _)))
  have hp : peak (layout d o.vertices u.2.1).1 ≤ 1+256*longest d o.vertices f := by
    have hg : u.2.1 = guide L d o.vertices 0 f := (writeTape_spec addr f ht).2.2.1
    rw [hg]
    exact (longest_spec L 0 e.tree hr).1
  have ez : z = (u,narrow addr ((flatten d o.vertices f).length +
      (1+256*longest d o.vertices f)),reservationFee addr L d) := reserveTape_eq addr L f ht hs
  have hv : z.2.1.val = (flatten d o.vertices f).length + (1+256*longest d o.vertices f) := by
    rw [ez]
    exact narrow_ok _ _ hs
  refine ⟨by rw [ez],by rw [ez],hv.trans ?_,(Nat.add_le_add he.le hp).trans_eq hv.symm,
    hv.trans_le (hb r hr)⟩
  rw [he]

/-- Count the stored size word as part of the retained payload. The
matrix total includes all slack, even when the directory is empty. -/
theorem reserved_space {o : Order (Fin n)} {N : Input n} {v : Image n} (e : Ready o N v)
    {r b q : ℕ} [Fact q.Prime] (hb : q ≤ 2^b) (α : ℕ)
    (hr : bounded (host N) r (depth o) o.vertices) :
    let d := depth o
    let addr := ramWidth n d α
    let B := MomentGrid.bits (side n) b
    let L := tapeWidth n d
    let f := snapshot v.mem d o.vertices v.root
    let s := reserveTape addr L d o.vertices f
    let a : Shared.Ram.Mem := Array.replicate s.2.1.val 0
    let z := (pass (engines n B q addr) B q addr s.1.1 d o.vertices s.1.2.1).run a
    let out := (packAnswers B addr L s.1.1.size z.1).1
    z.1.size = s.2.1.val ∧ out.size = s.1.1.size ∧ out.size ≤ d*n*r ∧
      z.1.size+out.size ≤ 2*(d*n*r)+Shared.capacity n r ∧
      z.1.size < 2^addr ∧ out.size < 2^addr ∧
      sizeBits (Arena.save (word n (Arena.entries N)) v) +
        (payloadTotal d o.vertices f + s.1.1.size*bits (limit (Fin n)) + directoryFee d*(2*L)) +
        out.size*B + addr ≤ retainedBits n (Arena.entries N) r d B + addr := by
  intro d addr B L f s
  obtain ⟨he,_,_,hl,hu⟩ := reserveTape_spec e hr α
  obtain ⟨hz,ho,ht,hs,hw,hc,hb'⟩ := answer_space_at e hb α hr s.2.1.val hl hu s.2.1.isLt
  have ha : s.1 = writeTape addr L d o.vertices f := he
  rw [ha]
  exact ⟨hz,ho,ht,hs,hw,hc,Nat.add_le_add_right hb' addr⟩

end DyadicRank.Cache.Slots.Deferred.Direct
