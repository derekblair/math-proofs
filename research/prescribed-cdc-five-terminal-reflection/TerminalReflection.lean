import LiteralRichReflection
import CutReflect

namespace MarkedTreeCut.FivePalette
open TripodTerminal TripodClosurePure

theorem word_bits_zero (x : UInt64) (h : ∀ i : Nat, i<64 → has64 x i.toUInt64=false) :
    x=0 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have z : (0 : UInt64).toNat.testBit i=false := by simp
  rw [z]
  by_cases hi : i<64
  · have hh := h i hi
    rw [has64_nat] at hh
    change x.toNat.testBit ((UInt64.ofNat i).toNat % 64)=false at hh
    rw [UInt64.toNat_ofNat'] at hh
    simpa only [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt (show i<2^64 by omega)] using hh
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))

theorem common_bits (x y : Flux) (i : Nat) :
    (commonAnd x y).contains i=(x.contains i && y.contains i) := by
  simp only [contains_def,wordAt,commonAnd]
  split <;> rename_i h
  · simpa [h] using has64_and x.a y.a ((i%64).toUInt64)
  · split <;> rename_i j
    · simpa [h,j] using has64_and x.b y.b ((i%64).toUInt64)
    · split <;> rename_i k
      · simpa [h,j,k] using has64_and x.c y.c ((i%64).toUInt64)
      · simpa [h,j,k] using has64_and x.d y.d ((i%64).toUInt64)

theorem literal_disjoint_of_no_common (x y : Flux)
    (h : ∀ i : Nat, i<256 → ¬(x.contains i=true ∧ y.contains i=true)) : disj x y=true := by
  have e (i : Nat) (hi : i<256) : (commonAnd x y).contains i=false := by
    rw [common_bits]
    apply Bool.eq_false_iff.mpr
    intro hv
    exact h i hi (Bool.and_eq_true_iff.mp hv)
  have a : x.a &&& y.a=0 := word_bits_zero _ (fun i hi => by
    simpa [contains_def,wordAt,commonAnd,hi,Nat.mod_eq_of_lt hi] using e i (by omega))
  have b : x.b &&& y.b=0 := word_bits_zero _ (fun i hi => by
    have hh : (64+i)%64=i := by omega
    simpa [contains_def,wordAt,commonAnd,show ¬64+i<64 by omega,show 64+i<128 by omega,hh]
      using e (64+i) (by omega))
  have c : x.c &&& y.c=0 := word_bits_zero _ (fun i hi => by
    have hh : (128+i)%64=i := by omega
    simpa [contains_def,wordAt,commonAnd,show ¬128+i<64 by omega,
      show ¬128+i<128 by omega,show 128+i<192 by omega,hh]
      using e (128+i) (by omega))
  have d : x.d &&& y.d=0 := word_bits_zero _ (fun i hi => by
    have hh : (192+i)%64=i := by omega
    simpa [contains_def,wordAt,commonAnd,show ¬192+i<64 by omega,
      show ¬192+i<128 by omega,show ¬192+i<192 by omega,hh]
      using e (192+i) (by omega))
  simp [disj,a,b,c,d]

theorem obstruction_disjoint {a b : Branch (Fin 5)} {f g : Flux}
    (ha : RealizesBits f a) (hb : RealizesBits g b) (h : Obstruction a b Color) :
    disj f g=true := by
  apply literal_disjoint_of_no_common
  intro i hi ⟨hf,hg⟩
  let p : Fin 256 := ⟨i,hi⟩
  have w := (zero_join_iff_packed_intersection a b).mpr ⟨p,(ha p).mp hf,(hb p).mp hg⟩
  exact h.2 ⟨sA,w⟩

set_option maxHeartbeats 2000000 in
theorem literal_good_iff {a b : Branch (Fin 5)} {f g : Flux}
    (ha : RealizesBits f a) (hb : RealizesBits g b) :
    good f g=true ↔
      ((¬rich a) ∧ rich b ∧ profileSize a ≤ 8 ∧ 248 ≤ profileSize b) ∨
      ((¬rich b) ∧ rich a ∧ profileSize b ≤ 8 ∧ 248 ≤ profileSize a) := by
  have hx : f.rich=false ↔ ¬rich a := Bool.eq_false_iff.trans (not_congr (literal_rich_iff f a ha))
  have hy : g.rich=false ↔ ¬rich b := Bool.eq_false_iff.trans (not_congr (literal_rich_iff g b hb))
  simp only [good,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    literal_rich_iff f a ha,literal_rich_iff g b hb,hx,hy,
    ←actual_terminal_size f a ha,←actual_terminal_size g b hb] <;> tauto

theorem terminal_sound_actual {left right : Array Group} {l r : Group}
    {a b : Branch (Fin 5)} {f g : Flux}
    (passed : check left right=true) (hl : l∈left) (hr : r∈right)
    (hfl : f∈l.fs) (hgr : g∈r.fs)
    (ha : RealizesBits f a) (hb : RealizesBits g b)
    (al : MarkedTreeCut.FivePackedCuts.modelsCut a l.s)
    (br : MarkedTreeCut.FivePackedCuts.modelsCut b r.s)
    (ob : Obstruction a b Color) :
      ((¬rich a) ∧ rich b ∧ profileSize a ≤ 8 ∧ 248 ≤ profileSize b) ∨
      ((¬rich b) ∧ rich a ∧ profileSize b ≤ 8 ∧ 248 ≤ profileSize a) :=
  (literal_good_iff ha hb).mp (sound passed hl hr hfl hgr
    (MarkedTreeCut.FivePackedCuts.actual_cut_implies_gate al br ob.1)
    (obstruction_disjoint ha hb ob))

theorem terminal_shard_sound_actual
    {lines : Array String} {rows : Array Row} {lo hi k : Nat}
    {a b : Branch (Fin 5)} {x y : Row}
    (read : readRows lines=some rows) (pass : shard lines lo hi=true)
    (hl : lo≤k) (hr : k<min 120 hi) (hmx : x∈rows) (hmy : y∈rows)
    (hx : RealizesBits x.f a)
    (hy : RealizesBits ((mkMove perms[k]!).flux y.f) b)
    (cx : MarkedTreeCut.FivePackedCuts.modelsCut a x.s)
    (cy : MarkedTreeCut.FivePackedCuts.modelsCut b (permSig (mkMove perms[k]!).pm y.s))
    (o : Obstruction a b Color) :
      ((¬rich a) ∧ rich b ∧ profileSize a ≤ 8 ∧ 248 ≤ profileSize b) ∨
      ((¬rich b) ∧ rich a ∧ profileSize b ≤ 8 ∧ 248 ≤ profileSize a) :=
  (literal_good_iff hx hy).mp (shard_sound read pass hl hr hmx hmy
    (MarkedTreeCut.FivePackedCuts.actual_cut_implies_gate cx cy o.1)
    (obstruction_disjoint hx hy o))

#print axioms terminal_shard_sound_actual
#print axioms terminal_sound_actual
#print axioms obstruction_disjoint
end MarkedTreeCut.FivePalette
