import MathProofs.DyadicRank.StoredArchiveLayout

/-! Recover the factor frame solely from the three returned
counts. The caller can locate the coefficient array, and can
size its packet without predicting which rows will be selected. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

def issue (p : Plan) (q h : ℕ) (j : Job) (b : Bank) :=
  Label.call q p.n h p.ids p.idx j.first j.size p.raw p.src p.dir p.dst p.tmp p.out p.w j.target b

def locate (p : Plan) (z : Pool.Result) : Frame :=
  ⟨z.1,z.2.2.1,p.out+p.w*z.2.1,p.w⟩

structure Result (p : Plan) (q h r : ℕ) [Fact q.Prime] (N : Rows) (j : Job)
    (b : Bank) (z : Pool.Result) : Prop where
  window : Window p.raw p.top b z.2.2.2.1
  probes : z.2.2.2.2 ≤ j.price q p.w h N
  rank : (locate p z).a ≤ p.n
  hits : (locate p z).m ≤ p.e
  endPos : Project.line (locate p z) j.size ≤ p.top
  space : 2+(locate p z).m+(locate p z).a*j.size ≤ j.allow r N
  correct : Valid q p.n p.w N j (packet j.size (locate p z) z.2.2.2.1)

variable {p : Plan} {q h r : ℕ} [Fact q.Prime] {N : Rows} {j : Job} {b : Bank}

set_option maxHeartbeats 1800000 in
theorem issue_spec (f : Fits p q) (u : Ready p N b) (a : Safe p.n q h r N j)
    (hr : p.top ≤ b.size) : Result p q h r N j b (issue p q h j b) := by
  obtain ⟨hx,hv,he,hd,hl⟩ := u.bounds a
  let M := Raw.compact N
  let ys := (merge M (pick q) j.target h j.rows).chosen
  let l := Project.frame M j.target j.rows ys p.out p.w
  let z := issue p q h j b
  have hj : j.rows.length = j.size := List.length_range'
  have hn : j.rows.Nodup := List.nodup_range'
  obtain ⟨hy,hy'⟩ := merge_rank (q := q) hn (Raw.compact_simple N j.rows) a.edge h
  have hyx : ys.length ≤ j.size := (hy.distinct.length_le_of_subset hy.subset).trans_eq hj
  have hyr : ys.length ≤ r := hy.size.trans_le (hy'.symm.trans_le a.peak)
  have hky : (keys M j.target ys).length ≤ volume N j.rows :=
    (Pool.hits_le M j.target ys).trans ((Pool.volume_sub hn hy.distinct hy.subset).trans
      (Raw.compact_volume N j.rows))
  have hb := Pool.peak_le (out := p.out) (w := p.w) (N := M) hn hy.distinct hy.subset j.target
  have hp : Project.line l j.size ≤ p.top := by
    rw [← hj]
    refine (le_trans (le_max_right ..) (le_max_right ..)).trans (hb.trans ?_)
    rw [hj]
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Raw.compact_volume N j.rows)) _) _)) _) hl
  have hk := (Nat.mul_le_mul a.edge hx).trans f.keys
  obtain ⟨hz,hza,_,hm,hyz,hc,hb',hw,ht⟩ := Label.call_spec u.rows u.names a.inside p.ids_le
    (le_refl p.raw) (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) p.raw) hd f.addresses
    f.wide (le_refl p.dst) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hx) p.dst)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) p.tmp) hl hr a.edge f.prime hk h
  have hz' : locate p z = l := by
    exact congrArg₂ (fun d k => Frame.mk d k (p.out+p.w*z.2.1) p.w) hz hyz |>.trans
      (congrArg (fun m => Frame.mk ys.length (keys M j.target ys).length (p.out+p.w*m) p.w) hm)
  refine ⟨hw,ht,?_,?_,?_,?_,?_⟩
  · exact hz.trans_le (hyx.trans hx)
  · exact hyz.trans_le (hky.trans hv)
  · change Project.line (locate p z) j.size ≤ p.top
    rw [hz']; exact hp
  · exact Nat.add_le_add (Nat.add_le_add_left (hyz.trans_le hky) 2)
      (Nat.mul_le_mul_right _ (hz.trans_le hyr))
  · change Valid q p.n p.w N j (packet j.size (locate p z) z.2.2.2.1)
    rw [hz']
    exact valid (l := l) (j := j) (N := N) (hz.symm.trans hza) hb' hc

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
