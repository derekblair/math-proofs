import MathProofs.HasseJump.BagLeafGenerateSize
import MathProofs.HasseJump.BagLeafMask

/-! # A bounded list for the interior closure

Enumerate bag and seen sets inside the local bag. Generate the
output with a shared edit budget. Equality holds for the entire
root set, and the transfer even preserves the derivation tree.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
open Finset Discovery

variable {n d μ : ℕ} {c : Config n} {pool : List (Cell n)}
  {s t : Target n} {v : Cell n} {w : Discovery.Tree (Cell n)}

def candidates (c : Config n) (s t : Target n) :=
  let sets := masks c.localBag
  let output := (heads c).dedup
  sets.flatMap fun B => sets.flatMap fun V =>
    (slots s).flatMap fun l => (slots t).flatMap fun r =>
      output.map fun h => Cell.mk B V l r h

def compact (c : Config n) (s t : Target n) :=
  (candidates c s t).filter fun v => decide (v.bag ⊆ v.seen ∧
    v.bag.card + load v.fst + load v.snd ≤ c.cap ∧ mask v.out = v.bag ∩ c.outgoing)

theorem length_bound (cheap : Cheap c μ) (s t : Target n) :
    (compact c s t).length ≤
      2^c.localBag.card * (2^c.localBag.card * ((slots s).length *
        ((slots t).length * base c.outgoing μ ^ budget c.outgoing))) := by
  apply (List.length_filter_le _ _).trans
  rw [← masks_length]
  apply flat_bound
  intro B _
  apply flat_bound
  intro V _
  apply flat_bound
  intro l _
  apply flat_bound
  intro r _
  rw [List.length_map]
  exact (List.dedup_sublist _).length_le.trans (heads_bound cheap)

theorem inside (h : Builds (system c pool) d v w) :
    v.seen ⊆ c.localBag ∧ v.bag.card + load v.fst + load v.snd ≤ c.cap := by
  induction h with
  | old _ ih => exact ih
  | tip _ m =>
    obtain ⟨⟨sub,eq,_⟩,_,fit,_⟩ := fired_test m
    exact ⟨by simpa [eq,left,right,blank] using sub,fit⟩
  | one _ m _ ih =>
    obtain ⟨⟨sub,eq,_⟩,_,fit,_⟩ := fired_test m
    rw [eq]
    exact ⟨union_subset sub (union_subset ih.1 (empty_subset _)),fit⟩
  | two _ m _ _ il ir =>
    obtain ⟨⟨sub,eq,_⟩,_,fit,_⟩ := fired_test m
    rw [eq]
    exact ⟨union_subset sub (union_subset il.1 ir.1),fit⟩

theorem included (h : Builds (system c pool) d v w)
    (l : Within s v.fst) (r : Within t v.snd) : v ∈ (system c (compact c s t)).pool := by
  obtain ⟨sub,face,_⟩ := bounded h
  obtain ⟨seen,fit⟩ := inside h
  refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,decide_eq_true ⟨sub,fit,face⟩⟩)
  exact List.mem_flatMap.mpr ⟨v.bag,mem_masks.mpr (sub.trans seen),
    List.mem_flatMap.mpr ⟨v.seen,mem_masks.mpr seen,List.mem_flatMap.mpr ⟨_,mem_slots l,
      List.mem_flatMap.mpr ⟨_,mem_slots r,List.mem_map.mpr
        ⟨_,List.mem_dedup.mpr (mem_heads h),rfl⟩⟩⟩⟩⟩

theorem transfer (h : Builds (system c pool) d v w)
    (l : Within s v.fst) (r : Within t v.snd) :
    Builds (system c (compact c s t)) d v w := by
  induction h with
  | old _ ih => exact .old (ih l r)
  | @tip j _ hv m =>
    exact .tip (included (.tip (d := j) hv m) l r)
      (List.mem_filter.mpr ⟨List.mem_cons_self,(List.mem_filter.mp m).2⟩)
  | one hv m g ih =>
    obtain ⟨_,_,_,p,q,_⟩ := fired_test m
    have a := ih (within_next l (port_follows p)).1 (within_next r (port_follows q)).1
    exact .one (included (.one hv m g) l r)
      (List.mem_filter.mpr ⟨one_option (state_mem a),(List.mem_filter.mp m).2⟩) a
  | two hv m g f il ir =>
    obtain ⟨_,_,_,p,q,_⟩ := fired_test m
    obtain ⟨ax,ay⟩ := within_next l (port_follows p)
    obtain ⟨bx,byr⟩ := within_next r (port_follows q)
    have a := il ax bx
    have b := ir ay byr
    exact .two (included (.two hv m g f) l r)
      (List.mem_filter.mpr ⟨two_option (state_mem a) (state_mem b),(List.mem_filter.mp m).2⟩) a b

def solve (c : Config n) (s t : Target n) := roots c (compact c s t) s t

theorem mem_solve : v ∈ solve c s t ↔ ∃ L, v ∈ roots c L s t := by
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨L,h⟩
  obtain ⟨⟨j,g,b⟩,eq,a,f⟩ := mem_roots.mp h
  have ls : Within s v.fst := a.symm ▸ within_self s
  have rt : Within t v.snd := f.symm ▸ within_self t
  exact mem_roots.mpr ⟨⟨j,g,transfer b ls rt⟩,eq,a,f⟩

theorem solve_eq (c : Config n) (s t : Target n) : solve c s t = Interior.solve c s t := by
  ext v
  rw [mem_solve,Interior.mem_solve]

end HasseJump.Frontier.Detour.Leaf.Port.Interior.Edit
