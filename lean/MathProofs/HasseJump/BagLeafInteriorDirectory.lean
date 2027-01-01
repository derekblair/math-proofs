import MathProofs.HasseJump.BagLeafInteriorAlphabet
import MathProofs.HasseJump.BagLeafInteriorLayer
import MathProofs.HasseJump.BagLeafInteriorSlots

/-! # A complete reference directory at an interior bag

For two prescribed input roots, this one finite list admits every
derivation over every finite list. This is an exhaustive construction.
It makes no efficiency claim for generating the Cartesian product.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Interior
open Finset Discovery

variable {n d : ℕ} {c : Config n} {pool : List (Cell n)}
  {s t : Target n} {v x y : Cell n} {w : Discovery.Tree (Cell n)}

def directory (c : Config n) (s t : Target n) :=
  let masks := areas n
  let heads := alphabet c (2*c.outgoing.card+1)
  masks.flatMap fun B => masks.flatMap fun V =>
    (slots s).flatMap fun l => (slots t).flatMap fun r =>
      heads.map fun h => Cell.mk B V l r h

theorem in_directory (h : Builds (system c pool) d v w)
    (l : Within s v.fst) (r : Within t v.snd) : v ∈ (system c (directory c s t)).pool := by
  have m := mem_alphabet ((bounded h).layer.mono (Nat.succ_le_succ (level_le c.outgoing v)))
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨v.bag,mem_areas _,
    List.mem_flatMap.mpr ⟨v.seen,mem_areas _,List.mem_flatMap.mpr ⟨_,mem_slots l,
      List.mem_flatMap.mpr ⟨_,mem_slots r,List.mem_map.mpr ⟨_,m,rfl⟩⟩⟩⟩⟩)

theorem state_mem (h : Builds (system c pool) d v w) : v ∈ pool :=
  List.mem_toFinset.mp (contained _ _ h.complete)

theorem one_option (m : x ∈ pool) : Kids.one x ∈ options pool :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))

theorem two_option (a : x ∈ pool) (b : y ∈ pool) : Kids.two x y ∈ options pool :=
  List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨_,b,rfl⟩⟩))

theorem transfer (h : Builds (system c pool) d v w)
    (l : Within s v.fst) (r : Within t v.snd) :
    Builds (system c (directory c s t)) d v w := by
  induction h with
  | old _ ih => exact .old (ih l r)
  | @tip j _ hv m =>
    exact .tip (in_directory (.tip (d := j) hv m) l r)
      (List.mem_filter.mpr ⟨List.mem_cons_self,(List.mem_filter.mp m).2⟩)
  | one hv m g ih =>
    obtain ⟨_,_,_,p,q,_⟩ := fired_test m
    have a := ih (within_next l (port_follows p)).1 (within_next r (port_follows q)).1
    exact .one (in_directory (.one hv m g) l r)
      (List.mem_filter.mpr ⟨one_option (state_mem a),(List.mem_filter.mp m).2⟩) a
  | two hv m g f il ir =>
    obtain ⟨_,_,_,p,q,_⟩ := fired_test m
    obtain ⟨ax,ay⟩ := within_next l (port_follows p)
    obtain ⟨bx,byr⟩ := within_next r (port_follows q)
    have a := il ax bx
    have b := ir ay byr
    exact .two (in_directory (.two hv m g f) l r)
      (List.mem_filter.mpr ⟨two_option (state_mem a) (state_mem b),(List.mem_filter.mp m).2⟩) a b

def solve (c : Config n) (s t : Target n) := roots c (directory c s t) s t

theorem mem_solve : v ∈ solve c s t ↔ ∃ L, v ∈ roots c L s t := by
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨L,h⟩
  obtain ⟨⟨j,g,b⟩,eq,a,f⟩ := mem_roots.mp h
  have ls : Within s v.fst := a.symm ▸ within_self s
  have rt : Within t v.snd := f.symm ▸ within_self t
  exact mem_roots.mpr ⟨⟨j,g,transfer b ls rt⟩,eq,a,f⟩

end HasseJump.Frontier.Detour.Leaf.Port.Interior
