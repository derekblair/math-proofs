import MathProofs.HasseJump.BagLeafManyVector
import MathProofs.HasseJump.BagLeafManyRead
import MathProofs.HasseJump.BagLeafInteriorSlots
import MathProofs.HasseJump.BagLeafMask

/-! # Completeness for all lists over a given output alphabet

The incoming slots need only range over the parts of the corresponding
input. Transfer preserves a derivation itself, not just its output.
The first successful read in the new directory can differ.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior Discovery

variable {m n d : ℕ} {c : Scan m n} {v : Label m n}
  {s : Fin m → Target n} {out : List (Target n)}
  {pool : List (Label m n)} {w : Discovery.Tree (Label m n)}

def directory (U : Area n) (out : List (Target n)) (s : Fin m → Target n) :=
  (masks U).flatMap fun B => (masks U).flatMap fun V =>
    out.flatMap fun z => (vectors m (fun i => slots (s i))).map fun a => Label.mk B V a z

theorem directory_length (U : Area n) (out : List (Target n)) (s : Fin m → Target n) :
    (directory U out s).length = (masks U).length * (masks U).length * out.length *
      ∏ i, (slots (s i)).length := by
  unfold directory
  simp only [Nat.mul_assoc]
  apply flat_size
  intro B
  apply flat_size
  intro V
  apply flat_size
  intro z
  rw [List.length_map,vectors_length]

def Listed (pool : List (Label m n)) (out : List (Target n)) :=
  ∀ v ∈ pool, v.target ∈ out

theorem directory_listed (U : Area n) (out : List (Target n)) (s : Fin m → Target n) :
    Listed (directory U out s) out := by
  intro v h
  obtain ⟨_,_,a⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,b⟩ := List.mem_flatMap.mp a
  obtain ⟨_,m,e⟩ := List.mem_flatMap.mp b
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
  exact m

theorem in_list (h : Builds (system c pool) d v w) : v ∈ pool :=
  List.mem_toFinset.mp (contained _ _ h.complete)

theorem included (h : Builds (system c pool) d v w) (ok : Listed pool out)
    (a : ∀ i, Within (s i) (v.slot i)) :
    v ∈ (system c (directory c.site.area out s)).pool := by
  have p := (arm h).valid
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_,mem_masks.mpr (p.bag.trans p.seen),
    List.mem_flatMap.mpr ⟨_,mem_masks.mpr p.seen,List.mem_flatMap.mpr ⟨_,ok v (in_list h),
      List.mem_map.mpr ⟨v.slot,mem_vectors.mpr (fun i => mem_slots (a i)),rfl⟩⟩⟩⟩)

theorem transfer (h : Builds (system c pool) d v w) (ok : Listed pool out)
    (a : ∀ i, Within (s i) (v.slot i)) :
    Builds (system c (directory c.site.area out s)) d v w := by
  induction h with
  | old _ ih => exact .old (ih a)
  | @tip j _ hv r =>
    exact .tip (included (.tip (d := j) hv r) ok a)
      (List.mem_filter.mpr ⟨List.mem_cons_self,passed r⟩)
  | one hv r l ih =>
    have b := ih (fun i => (within_next (a i) ((rule (passed r)).1.read i)).1)
    exact .one (included (.one hv r l) ok a)
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.mpr ⟨_,in_list b,rfl⟩)),passed r⟩) b
  | two hv r l q il ir =>
    have p := fun i => within_next (a i) ((rule (passed r)).1.read i)
    have b := il (fun i => (p i).1)
    have e := ir (fun i => (p i).2)
    exact .two (included (.two hv r l q) ok a)
      (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨_,in_list b,List.mem_map.mpr ⟨_,in_list e,rfl⟩⟩)),passed r⟩) b e

def solve (c : Scan m n) (out : List (Target n)) (s : Fin m → Target n) :=
  roots c (directory c.site.area out s) s

theorem mem_solve : v ∈ solve c out s ↔ ∃ L, Listed L out ∧ v ∈ roots c L s := by
  constructor
  · exact fun hit => ⟨_,directory_listed _ _ _,hit⟩
  rintro ⟨_,ok,hit⟩
  obtain ⟨⟨j,t,b⟩,eq,a⟩ := mem_roots.mp hit
  have sub : ∀ i, Within (s i) (v.slot i) := fun i => by rw [a i]; exact within_self _
  exact mem_roots.mpr ⟨⟨j,t,transfer b ok sub⟩,eq,a⟩

end HasseJump.Frontier.Detour.Leaf.Port.Many
