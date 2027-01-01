import MathProofs.DyadicRank.StoredArchiveAll
import MathProofs.DyadicRank.StoredDoubleStart

/-! Prepare the input once. The final bank can be used for
another prime without constructing either directory again. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Emit (Sent serial)
open Label (source)

def hostRun (p : Plan) (q src perm : ℕ) (b : Bank) : Sent :=
  let u := Label.prepare p.n src perm p.ids p.first p.tab p.placed p.idx p.w b
  Emit.extra u.2 (all p q u.1)

variable {p : Plan} {q r src perm : ℕ} [Fact q.Prime] {b : Bank}
  {G : Route.Input p.n} {o : Order (Fin p.n)}

theorem Plan.raw_stop (p : Plan) (r : ℕ) : p.raw ≤ p.stop r :=
  p.raw_le.trans (p.dir_le.trans (Nat.le_add_right ..))

theorem Plan.ids_raw (p : Plan) : p.ids ≤ p.raw :=
  (Nat.le_add_right ..).trans (p.ids_le.trans (Nat.le_add_right ..))

theorem host_spec (f : Fits p q) (hr : 1 ≤ r)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hv : Arena.entries G = p.e)
    (hu : Packed src p.w b (serial (source G) (List.range p.n)))
    (ho : Packed perm p.w b (pos o.vertices))
    (hs : src+p.w*(p.n+p.e) ≤ p.ids) (hd : perm+p.w*p.n ≤ p.ids) (he : p.stop r ≤ b.size) :
    let z := hostRun p q src perm b
    Window p.ids (p.stop r) b z.bank ∧ Stored p q r (Raw.positioned o G) z ∧
      z.probes ≤ p.w*(16*p.n+6*p.e) + p.charge r := by
  have hh : Label.Start G o src perm p.ids p.first p.tab p.placed p.idx p.w b := by
    refine ⟨hu,ho,by rwa [Double.source_size,hv],hd,f.wide,f.count.le,le_rfl,le_rfl,le_rfl,
      by rw [hv]; exact le_rfl,?_,(p.raw_stop r).trans he⟩
    exact (show p.idx ≤ p.raw from Nat.le_add_right ..).trans (p.raw_le.trans f.addresses)
  obtain ⟨hw,hp,hi,hc⟩ := Label.prepare_spec hh
  have h := all_spec f ⟨hp,hi,((Raw.positioned_volume o G).trans hv).le⟩ hr
    (Raw.positioned_bound o G hb) (he.trans_eq hw.size.symm)
  rw [hv] at hc
  exact ⟨(hw.widen le_rfl (p.raw_stop r)).trans (h.1.widen p.ids_raw le_rfl),
    ⟨h.2.1.ready,h.2.1.tape,h.2.1.count⟩,Nat.add_le_add hc h.2.2⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
