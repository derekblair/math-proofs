import MathProofs.DyadicRank.StoredRetainedCache

/-! A completed host call leaves the permutation below all its
writes. Take the bounded copy while the scratch is still available. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)
open Emit (serial)
open Label (source)

structure Output where
  data : Cache
  probes : ℕ

def capture (p : Plan) (q src orderAt : ℕ) (b : Bank) : Output :=
  let z := hostRun p q src orderAt b
  let t := cache p orderAt z.bank
  ⟨t,z.probes+t.probes⟩

def post (p : Plan) (r : ℕ) := p.charge r+(readBound p r+3*p.w*p.n)

variable {p : Plan} {q r src orderAt : ℕ} [Fact q.Prime] {b : Bank}
  {G : Route.Input p.n} {o : Order (Fin p.n)}

theorem capture_spec (f : Fits p q) (hr : 1 ≤ r) (hG : ∀ x, x ∉ G x)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hv : Arena.entries G = p.e)
    (hu : Packed src p.w b (serial (source G) (List.range p.n)))
    (ho : Packed orderAt p.w b (pos o.vertices))
    (hs : src+p.w*(p.n+p.e) ≤ p.ids) (hd : orderAt+p.w*p.n ≤ p.ids) (he : p.stop r ≤ b.size) :
    let t := capture p q src orderAt b
    Certified q r p o G t.data ∧ t.probes ≤ p.w*(16*p.n+6*p.e)+post p r := by
  obtain ⟨hw,hz,hc⟩ := host_spec f hr hb hv hu ho hs hd he
  have hp := ho.keep hw (.inl (by rw [pos,List.length_map,Arena.length_eq]; exact hd))
  have ht := p.ids_le.trans ((show p.idx ≤ p.raw from Nat.le_add_right ..).trans
    (p.raw_stop r))
  have hh := (cache_spec hp f.count.le (ht.trans (he.trans_eq hw.size.symm)) hG hb hz).1
  exact ⟨hh,(Nat.add_le_add hc hh.probes).trans_eq (Nat.add_assoc ..)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
