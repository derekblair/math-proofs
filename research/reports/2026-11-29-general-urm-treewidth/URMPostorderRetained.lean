import URMPostorderFoldDriver

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

open URMTreewidth Pins

/-- Keep the complete serialized job boundary, with a spare table,
during any prefix of an access. Allow even a different input table. -/
def JobSpace (s : Source) (v : ℕ) : Prop :=
  ∃ (n : ℕ) (u : Pending.File s.p s.t) (spare a : Pins.Slots s.p s.t)
      (m : Shuttle.Mode) (x : BitVec s.p) (xs ys : List Shuttle.Op) (z : Shuttle.State),
    Shuttle.pump s.td.nodeCount n (Pending.file (Pending.beginWith s.td s.t)) = some u ∧
    Shuttle.code s.p (s.t+1) = xs ++ ys ∧
    Shuttle.run m xs (Shuttle.start (Shuttle.file a) x) = some z ∧
    v = (Pending.snapshot u spare).length + (Shuttle.cells z + 3*ys.length)

/-- Retain the cache even during expansion. -/
def ExpansionSpace (s : Source) (v : ℕ) : Prop :=
  ∃ (r : Stream.Reg) (xs ys : List Stream.Op) (u : Stream.Port),
    Stream.program (s.t+1) s.td.nodeCount s.w = xs ++ ys ∧
    Stream.run xs (compactFile (s.t+1),[],r) = some u ∧
    v = cacheBits (s.t+1) + Stream.live ys u

variable {s : Source} {i v : ℕ}

theorem JobSpace.bound {G : SimpleGraph (BitVec s.p)}
    (ok : s.td.RootValid G s.t) (space : JobSpace s v) (len : (sourceBits s).length ≤ i) :
    v ≤ 9*i^3 + 15*i^2 := by
  obtain ⟨n,u,sp,a,m,x,xs,ys,z,e,cut,run,rfl⟩ := space
  obtain ⟨u',e',cap⟩ := Shuttle.combined_space ok n
  have same := Option.some.inj (e'.symm.trans e)
  subst u'
  refine (cap a sp m x xs ys z cut run).trans (Nat.add_le_add
    ((Pending.space_le s).trans (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left len 3))) ?_)
  have low := (source_lower s).trans len
  have b : s.t+1 ≤ i := by omega
  have table := Nat.mul_le_mul b (show 1+s.p ≤ i by omega)
  have ops := Nat.mul_le_mul b (show 4*s.p+6 ≤ 4*i by omega)
  rw [show i*(4*i) = 4*i^2 by ring] at ops
  rw [← sq] at table
  have sqr : i ≤ i^2 := by rw [sq]; exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  unfold Shuttle.workspace
  omega

theorem ExpansionSpace.bound (space : ExpansionSpace s v) (len : (sourceBits s).length ≤ i) :
    v ≤ coldBound s.t i + 3 := by
  obtain ⟨r,xs,ys,u,cut,run,rfl⟩ := space
  have lim := (Stream.expansion_budget (s.t+1) s.td.nodeCount s.w r).2 xs ys u cut run
  have cache := (cache_le (s.t+1)).trans (compactBits_le _ s.td.nodeCount s.w)
  have low := (source_lower s).trans len
  have room : s.td.nodeCount + s.w + 2 ≤ i := by omega
  have big := (resident_le (s.t+1) s.td.nodeCount s.w).trans
    (Nat.mul_le_mul_left (2^((attemptBits (s.t+1)+4)*40)) (Nat.pow_le_pow_left room 40))
  unfold coldBound
  omega

variable {g : Packet} {G : SimpleGraph (BitVec g.p)} {a : Input (BitVec g.p)}
  {r : Reading} {tail : List Bool}

theorem reading_peak (h : g.Exact G a) (run : driver (g.bits ++ tail) = some (r,tail)) :
    r.peak ≤ coldBound (prepare g).t (((prepare g).t+13)*g.bits.length) := by
  rw [driver_eq,Shuttle.driver_eq h,Packet.searchStack_eq h] at run
  simp only [Packet.search,Packet.read_bits,Option.bind_eq_bind,Option.bind_some,
    cold_eq h.optimal] at run
  have eq := Prod.mk.inj (Option.some.inj run)
  rw [prepare_eq,← eq.1]
  exact (Nat.le_add_left _ _).trans ((coldBound_le h.optimal).trans
    (coldBound_mono le_rfl h.linear_size))

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.JobSpace.bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.ExpansionSpace.bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Shape.Fold.reading_peak
