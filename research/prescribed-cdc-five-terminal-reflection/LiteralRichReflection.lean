import FiveTerminalBridge
import ActualPackedFork
import PackedCardinality
import CutReflect

namespace MarkedTreeCut.FivePalette
open TripodTerminal

theorem literal_coords (u v : Nibble) :
    (encodeCode (coords u v)).val =
      16*(encodeNibble u).val+(encodeNibble v).val := rfl

theorem literal_coords_member (f : Flux) (b : Branch (Fin 5))
    (h : RealizesBits f b) (u v : Nibble) :
    f.contains (16*(encodeNibble u).val+(encodeNibble v).val)=true ↔
    coords u v ∈ profile b := by
  rw [←literal_coords]
  have e := h (encodeCode (coords u v))
  change _ ↔ decodeCode (encodeCode (coords u v)) ∈ profile b at e
  simpa only [code_left] using e

theorem literal_vertical_iff (f : Flux) (b : Branch (Fin 5)) (h : RealizesBits f b) :
    f.vertical=true ↔ vRich b := by
  simp only [Flux.vertical,List.any_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨i,hi,hv⟩
    refine ⟨decodeNibble ⟨i,hi⟩,fun j => ?_⟩
    apply (literal_coords_member f b h _ _).mp
    rw [nibbleRight]
    exact hv _ (encodeNibble j).isLt
  · rintro ⟨u,hu⟩
    refine ⟨(encodeNibble u).val,(encodeNibble u).isLt,fun j hj => ?_⟩
    have hh := (literal_coords_member f b h u (decodeNibble ⟨j,hj⟩)).mpr (hu _)
    rwa [nibbleRight] at hh

theorem literal_horizontal_iff (f : Flux) (b : Branch (Fin 5)) (h : RealizesBits f b) :
    f.horizontal=true ↔ hRich b := by
  simp only [Flux.horizontal,List.any_eq_true,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨j,hj,hh⟩
    refine ⟨decodeNibble ⟨j,hj⟩,fun i => ?_⟩
    apply (literal_coords_member f b h _ _).mp
    rw [nibbleRight]
    exact hh _ (encodeNibble i).isLt
  · rintro ⟨v,hv⟩
    refine ⟨(encodeNibble v).val,(encodeNibble v).isLt,fun i hi => ?_⟩
    have hh := (literal_coords_member f b h (decodeNibble ⟨i,hi⟩) v).mpr (hv _)
    rwa [nibbleRight] at hh

theorem literal_rich_iff (f : Flux) (b : Branch (Fin 5)) (h : RealizesBits f b) :
    f.rich=true ↔ rich b := by
  rw [Flux.rich,Bool.or_eq_true,literal_vertical_iff f b h,literal_horizontal_iff f b h,rich,or_comm]

open TripodClosurePure in
theorem literal_count_iff (f : Flux) (b : Branch (Fin 5)) (h : RealizesBits f b) :
    profileSize b = countPoints f := by
  classical
  rw [countPoints_card,profileSize]
  refine Finset.card_bij (fun p _ => (encodeCode p).val) ?_ ?_ ?_
  · intro p hp
    have hh := (h (encodeCode p)).mpr (by
      change decodeCode (encodeCode p)∈profile b
      rw [code_left]
      exact (mem_profileFin _ _).mp hp)
    simp [pointSet,(encodeCode p).isLt,hh]
  · intro p hp q hq e
    have ee : encodeCode p=encodeCode q := Fin.ext e
    simpa only [code_left] using congrArg decodeCode ee
  · intro i hi
    simp only [pointSet,Finset.mem_filter,Finset.mem_range] at hi
    let j : Fin 256 := ⟨i,hi.1⟩
    refine ⟨decodeCode j,(mem_profileFin _ _).mpr ((h j).mp hi.2),?_⟩
    exact congrArg Fin.val (code_right j)

open TripodClosurePure in
theorem literal_words_count (f : Flux) : f.size = countPoints f := by
  have grid : List.range 256 =
      List.range 64 ++ ((List.range 64).map (64+·)) ++
      ((List.range 64).map (128+·)) ++ ((List.range 64).map (192+·)) := by decide +kernel
  have h0 (i : Nat) (hi : i∈List.range 64) :
      f.contains i = (((f.a >>> i.toUInt64) &&& 1)==1) := by
    have hi := List.mem_range.mp hi
    simp [Flux.contains,hi,Nat.mod_eq_of_lt hi]
  have h1 (i : Nat) (hi : i∈List.range 64) :
      f.contains (64+i) = (((f.b >>> i.toUInt64) &&& 1)==1) := by
    have ha := List.mem_range.mp hi
    have hm : (64+i)%64=i := by omega
    simp [Flux.contains,show ¬64+i<64 by omega,show 64+i<128 by omega,hm]
  have h2 (i : Nat) (hi : i∈List.range 64) :
      f.contains (128+i) = (((f.c >>> i.toUInt64) &&& 1)==1) := by
    have ha := List.mem_range.mp hi
    have hm : (128+i)%64=i := by omega
    simp [Flux.contains,show ¬128+i<64 by omega,show ¬128+i<128 by omega,
      show 128+i<192 by omega,hm]
  have h3 (i : Nat) (hi : i∈List.range 64) :
      f.contains (192+i) = (((f.d >>> i.toUInt64) &&& 1)==1) := by
    have ha := List.mem_range.mp hi
    have hm : (192+i)%64=i := by omega
    simp [Flux.contains,show ¬192+i<64 by omega,show ¬192+i<128 by omega,
      show ¬192+i<192 by omega,hm]
  unfold Flux.size wordSize countPoints
  rw [grid]
  simp only [List.countP_append,List.countP_map]
  congr 1

theorem actual_terminal_size (f : Flux) (b : Branch (Fin 5)) (h : RealizesBits f b) :
    profileSize b = f.size :=
  (literal_count_iff f b h).trans (literal_words_count f).symm

#print axioms literal_words_count
#print axioms actual_terminal_size
#print axioms literal_count_iff
#print axioms literal_rich_iff
end MarkedTreeCut.FivePalette
