import MathProofs.DyadicRank.StoredArchiveFormat

/-! Shared scratch is sized once from the host. The archive begins
above every possible local write, even on an input full of repeats. -/
noncomputable section
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Lookup (Packed)

structure Plan where
  n : ℕ
  e : ℕ
  w : ℕ
  ids : ℕ

namespace Plan
variable (p : Plan)
def first := p.ids+p.w*p.n
def tab := p.first+p.w*p.n
def placed := p.tab+p.w*p.n
def idx := p.placed+p.w*(p.n+p.e)
def raw := p.idx+p.w*p.n
def src := p.raw+p.w*(p.n+p.e)
def dir := Raw.limit p.src p.w p.n p.e
def dst := p.dir+p.w*p.n
def tmp := p.dst+p.w*p.n
def out := p.tmp+p.w*(p.n+p.e)
def top := Pool.ceiling p.out p.w p.n p.e

theorem ids_le : p.ids+p.w*p.n ≤ p.idx :=
  le_trans (show p.first ≤ p.tab from Nat.le_add_right ..)
    ((show p.tab ≤ p.placed from Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem raw_le : p.raw ≤ p.dir :=
  (show p.raw ≤ p.src from Nat.le_add_right ..).trans (Nat.le_add_right ..)

theorem dir_le : p.dir ≤ p.top :=
  le_trans (show p.dir ≤ p.dst from Nat.le_add_right ..)
    ((show p.dst ≤ p.tmp from Nat.le_add_right ..).trans
      ((show p.tmp ≤ p.out from Nat.le_add_right ..).trans (Nat.le_add_right ..)))

theorem size : p.top = p.ids+p.w*(14*p.n+8*p.e+3*p.n^2) := by
  unfold top out tmp dst dir src raw idx placed tab first Pool.ceiling Raw.limit
  ring

end Plan

structure Fits (p : Plan) (q : ℕ) : Prop where
  wide : 0 < p.w
  count : p.n < 2^p.w
  hits : p.e < 2^p.w
  prime : q ≤ 2^p.w
  keys : p.n*p.n ≤ 2^p.w
  addresses : p.dir ≤ 2^p.w

structure Ready (p : Plan) (N : Rows) (b : Bank) : Prop where
  names : Packed p.ids p.w b (List.range p.n)
  rows : Pool.Index N (List.range p.n) p.idx p.w p.raw b
  entries : volume N (List.range p.n) ≤ p.e

structure Safe (n q h r : ℕ) (N : Rows) (j : Job) : Prop where
  inside : j.first+j.size ≤ n
  edge : j.target.2 ≤ n
  peak : (merge (Raw.compact N) (pick q) j.target h j.rows).peak ≤ r

variable {p : Plan} {N : Rows} {b c : Bank} {hi : ℕ} {j : Job} {q h r : ℕ}

theorem Ready.keep (u : Ready p N b) (e : Window p.raw hi b c) : Ready p N c :=
  ⟨u.names.keep e (.inl (by rw [List.length_range]; exact p.ids_le.trans (Nat.le_add_right ..))),
    u.rows.keep e le_rfl,u.entries⟩

theorem Ready.bounds (u : Ready p N b) (a : Safe p.n q h r N j) :
    j.size ≤ p.n ∧ volume N j.rows ≤ p.e ∧
    (Emit.serial N j.rows).length ≤ p.n+p.e ∧
    Raw.limit p.src p.w j.size (volume N j.rows) ≤ p.dir ∧
    Pool.ceiling p.out p.w j.size (volume N j.rows) ≤ p.top := by
  have hi := a.inside
  have hs : j.rows ⊆ List.range p.n := by
    intro x hx
    rw [Job.rows,List.mem_range'_1] at hx
    exact List.mem_range.mpr (by omega)
  have hx : j.size ≤ p.n := by omega
  have hv : volume N j.rows ≤ p.e := (Pool.volume_sub List.nodup_range List.nodup_range' hs).trans u.entries
  refine ⟨hx,hv,?_,?_,?_⟩
  · rw [Emit.serial_length,Job.rows,List.length_range']
    exact Nat.add_le_add hx hv
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left p.w (Nat.add_le_add hx
      (Nat.mul_le_mul_left 2 hv))) _
  · have hh := Nat.pow_le_pow_left hx 2
    unfold Plan.top Pool.ceiling
    exact Nat.add_le_add_left (Nat.mul_le_mul_left p.w (by omega)) _

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Archive
