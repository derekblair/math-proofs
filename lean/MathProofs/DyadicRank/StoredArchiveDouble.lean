import MathProofs.DyadicRank.StoredArchiveHost

/-! A contiguous original input, supplied anchor and prime suffice.
No doubled file, selected names, split list or rank estimate is read. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)
open Emit (Sent serial)
open Label (source)
open StoredPad (hostList)

def perm (n e base w : ℕ) := base+w*(n+e)
def file (n e base w : ℕ) := perm n e base w+w*n
def seq (n e base w : ℕ) := file n e base w+w*(n+n+(e+2*n))
def plan (n e base w : ℕ) : Plan := ⟨n+n,e+2*n,w,seq n e base w+w*(n+n)⟩

def prepareDouble (n e a q base w : ℕ) (b : Bank) : Sent :=
  let u := Double.build n a base (perm n e base w) (file n e base w) (seq n e base w) w b
  Emit.extra u.2 (hostRun (plan n e base w) q (file n e base w) (seq n e base w) u.1)

variable {n e base w q r : ℕ} [Fact q.Prime] {G : Route.Input n} {o : Order (Fin n)} {b : Bank}

theorem plan_size (n e base w : ℕ) :
    (plan n e base w).top = base+w*(52*n+10*e+12*n^2) := by
  rw [Plan.size]
  simp only [plan,seq,file,perm]
  ring

theorem plan_dir (n e base w : ℕ) : (plan n e base w).dir = base+w*(30*n+6*e) := by
  simp only [Plan.dir,Plan.src,Plan.raw,Plan.idx,Plan.placed,Plan.tab,Plan.first,Raw.limit,
    plan,seq,file,perm]
  ring

set_option maxHeartbeats 1500000 in
theorem double_spec (a : Fin n) (hv : Arena.entries G = e) (f : Fits (plan n e base w) q)
    (hr : 1 ≤ r) (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices)
    (hu : Packed base w b (serial (source G) (List.range n)))
    (ho : Packed (perm n e base w) w b (pos o.vertices))
    (he : (plan n e base w).stop r ≤ b.size) :
    let p := plan n e base w
    let z := prepareDouble n e a.val q base w b
    Window (file n e base w) (p.stop r) b z.bank ∧ Stored p q r (Raw.expanded o G a) z ∧
      z.probes ≤ w*(52*n+8*e) + p.charge r := by
  let p := plan n e base w
  have hi : file n e base w ≤ seq n e base w := Nat.le_add_right ..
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
  have hz := host_spec f hr (StoredPad.rank_bound o a hr hb)
    ((Double.entries G a o).trans (congrArg (· + 2*n) hv)) hx hy hj le_rfl
    (he.trans_eq hw.size.symm)
  rw [hv] at hc
  refine ⟨(hw.widen le_rfl hs).trans (hz.1.widen (hi.trans hj) le_rfl),
    ⟨hz.2.1.ready,hz.2.1.tape,hz.2.1.count⟩,(Nat.add_le_add hc.le hz.2.2).trans_eq ?_⟩
  simp only [plan]
  ring

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
