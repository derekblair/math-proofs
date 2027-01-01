import MathProofs.DyadicRank.StoredRetainedHost

/-! The complete front end from one packed original adjacency file
and permutation. The rank cap occurs only in the guarantee. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open Lookup (Packed)
open Emit (serial)
open Label (source)
open StoredPad (hostList)

def generate (n e a q base w : ℕ) (b : Bank) : Output :=
  let u := Double.build n a base (perm n e base w) (file n e base w) (seq n e base w) w b
  let v := capture (plan n e base w) q (file n e base w) (seq n e base w) u.1
  ⟨v.data,u.2+v.probes⟩

def budget (n e base w r : ℕ) := w*(52*n+8*e)+post (plan n e base w) r

variable {n e base w q r : ℕ} [Fact q.Prime] {G : Route.Input n} {o : Order (Fin n)} {b : Bank}

set_option maxHeartbeats 1500000 in
theorem generate_spec (a : Fin n) (hv : Arena.entries G = e) (f : Fits (plan n e base w) q)
    (hr : 1 ≤ r) (hG : ∀ x, x ∉ G x) (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hu : Packed base w b (serial (source G) (List.range n)))
    (ho : Packed (perm n e base w) w b (pos o.vertices))
    (he : (plan n e base w).stop r ≤ b.size) :
    let p := plan n e base w
    let t := generate n e a.val q base w b
    Certified q r p (StoredPad.order o) (hostList G a) t.data ∧
      t.probes ≤ budget n e base w r := by
  let p := plan n e base w
  have hj : seq n e base w ≤ p.ids := Nat.le_add_right ..
  have hs := p.ids_raw.trans (p.raw_stop r)
  have hf : e+2*n < 2^w := f.hits
  have ha := a.isLt
  have hh : Double.Input G o base (perm n e base w) (file n e base w) (seq n e base w) w b := by
    refine ⟨hu,ho,f.count.le,?_,by rw [hv]; exact Nat.le_add_right ..,le_rfl,
      by rw [hv]; exact le_rfl,hs.trans he⟩
    intro x
    have hx : (G x).length ≤ e := (Finset.single_le_sum (f := fun y => (G y).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans_eq hv
    omega
  obtain ⟨hw,hx,hy,hc⟩ := Double.build_spec hh a
  obtain ⟨ht,hp⟩ := capture_spec f hr (StoredPad.loopless a hG) (StoredPad.rank_bound o a hr hb)
    ((Double.entries G a o).trans (congrArg (· + 2*n) hv)) hx hy hj le_rfl
    (he.trans_eq hw.size.symm)
  rw [hv] at hc
  refine ⟨ht,(Nat.add_le_add hc.le hp).trans_eq ?_⟩
  simp only [budget,plan]
  ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive.Retained
