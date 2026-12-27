import MathProofs.HasseJump.CountScoreCode
import MathProofs.HasseJump.CountWindowSparse
import MathProofs.HasseJump.CountTargetSpec

/-! # Computing the least window on binary input

The accumulator contains one code per distinct sum. The row list is
processed from the right, as in the finite set recurrence.
-/

namespace HasseJump.CountProgram.Window.Scores
open Finset HasseTreedepth Param
open Targets (number signed)

def options (x : Input) (i : ℕ) : List Pair :=
  ([],[]) :: (List.range x.1).map (readWeight x.2 i)

def advance (x : Input) (t : List Pair) (i : ℕ) : List Pair :=
  Distinct.keep equal ((options x i).flatMap fun a => t.map (plus a))

def scan (x : Input) (ix : List ℕ) :=
  ix.reverse.foldl (advance x) [([],[])]

def generate (x : Input) := scan x (List.range x.1)

def support (t : List Pair) : Finset ℤ := (t.map decode).toFinset

theorem mem_support (t : List Pair) (z : ℤ) :
    z ∈ support t ↔ ∃ a ∈ t, decode a = z := by
  rw [support,List.mem_toFinset,List.mem_map]

private theorem scan_cons (x : Input) (i : ℕ) (ix : List ℕ) :
    scan x (i :: ix) = advance x (scan x ix) i := by
  simp only [scan,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem scan_nodup (x : Input) (ix : List ℕ) : ((scan x ix).map decode).Nodup := by
  cases ix with
  | nil => simp [scan]
  | cons i ix =>
    rw [scan_cons,advance,Distinct.decode equal decode equal_iff]
    exact List.nodup_dedup _

theorem mem_advance (x : Input) (t : List Pair) (i : ℕ) (z : ℤ) :
    z ∈ support (advance x t i) ↔
      ∃ a ∈ support (options x i), ∃ b ∈ support t, a + b = z := by
  rw [support,advance,Distinct.decode equal decode equal_iff,List.mem_toFinset,List.mem_dedup]
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
    exact ⟨decode a,(mem_support _ _).mpr ⟨a,ha,rfl⟩,
      decode b,(mem_support _ _).mpr ⟨b,hb,rfl⟩,(decode_plus a b).symm⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (mem_support _ _).mp ha
    obtain ⟨v,hv,rfl⟩ := (mem_support _ _).mp hb
    exact List.mem_map.mpr ⟨plus u v,List.mem_flatMap.mpr
      ⟨u,hu,List.mem_map.mpr ⟨v,hv,rfl⟩⟩,decode_plus u v⟩

theorem advance_extends (x : Input) (t : List Pair) (i : ℕ) :
    support t ⊆ support (advance x t i) := by
  intro z h
  exact (mem_advance x t i z).mpr
    ⟨0,(mem_support _ _).mpr ⟨([],[]),List.mem_cons_self,rfl⟩,z,h,zero_add _⟩

variable (x : Input)

theorem options_eq (i : Fin x.1) :
    support (options x i.val) = choices (signed x.1 x.2) i := by
  apply Finset.ext
  intro z
  rw [mem_support,choices,mem_insert]
  constructor
  · rintro ⟨a,ha,rfl⟩
    rcases List.mem_cons.mp ha with rfl | h
    · exact .inl rfl
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    let y : Fin x.1 := ⟨j,List.mem_range.mp hj⟩
    exact .inr (mem_image.mpr ⟨y,mem_univ _,(decode_read x.2 i y).symm⟩)
  · rintro (rfl | h)
    · exact ⟨([],[]),List.mem_cons_self,rfl⟩
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩),decode_read x.2 i j⟩

theorem scan_eq (ix : List (Fin x.1)) :
    support (scan x (ix.map (number x.1))) = sums (signed x.1 x.2) ix := by
  induction ix with
  | nil => simp [support,scan,decode,Binary.value,sums]
  | cons i ix ih =>
    rw [List.map_cons,scan_cons,sums]
    apply Finset.ext
    intro z
    have opt : support (options x (number x.1 i)) = choices (signed x.1 x.2) i :=
      options_eq x i
    rw [mem_advance,ih,opt]
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,e⟩
    · intro h
      obtain ⟨⟨a,b⟩,m,e⟩ := mem_image.mp h
      exact ⟨a,(mem_product.mp m).1,b,(mem_product.mp m).2,e⟩

theorem generate_eq : support (generate x) = sparse (signed x.1 x.2) := by
  have h := scan_eq x (List.finRange x.1)
  rw [Targets.numbered] at h
  exact h

def count := (sparse (signed x.1 x.2)).card

theorem generate_length : (generate x).length = count x := by
  have h : ((generate x).map decode).Nodup := scan_nodup x _
  rw [count,← generate_eq,support,List.toFinset_card_of_nodup h,List.length_map]

end HasseJump.CountProgram.Window.Scores
