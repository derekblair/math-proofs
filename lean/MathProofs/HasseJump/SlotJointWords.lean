import MathProofs.HasseJump.SlotOrdering
import MathProofs.HasseJump.SlotSorting

/-! # Enumerating joint weak orders without assigning flags

Read one dense word on the union of the two token sets. Compression
connects those words to the signed integral. An exact permutation
allows different orders to contribute the same pair of names.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Extrema.Program CountProgram CountProgram.Builder
open Finset URMTreewidth Sheets SignedBags
open scoped Classical
noncomputable section

def jointWords (X : Pins) :=
  (catalogue 1 X.card).map fun l => compress X (lookup (tokens X) l)

private theorem ranks_one (l : List ℕ) : ranks 1 l = l := by
  have e : (fun x : ℕ => x / 1) = id := funext fun x => Nat.div_one x
  rw [ranks,e,List.map_id]

theorem jointWords_codes (X : Pins) :
    (jointWords X).map (fun w => (tokens X).map (rank w)) = catalogue 1 X.card := by
  rw [jointWords,List.map_map]
  refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
  intro l hl
  obtain ⟨⟨len,_⟩,ok⟩ := catalogue_mem.mp hl
  rw [ranks_one] at ok
  exact dense_lookup (token_set X) (token_nd X) (len.trans (token_length X).symm) ok

theorem jointWords_perm (X : Pins) :
    (jointWords X).Perm (univ : Finset (WeakOrder X)).toList := by
  have nd : ((jointWords X).map fun w => (tokens X).map (rank w)).Nodup := by
    rw [jointWords_codes]
    exact catalogue_nd _ _
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ nd) (nodup_toList _)).mpr
  intro w
  rw [jointWords,List.mem_map,mem_toList]
  refine ⟨fun _ => mem_univ _,fun _ => ⟨(tokens X).map (rank w),?_,?_⟩⟩
  · refine catalogue_mem.mpr ⟨⟨?_,?_⟩,?_⟩
    · rw [List.length_map,token_length]
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      rw [one_mul]
      exact rank_lt_size w (token_mem.mp hi)
    · rw [ranks_one]
      exact dense_rank (token_set X) w
  · apply (compress_eq w).mpr
    intro i hi j hj
    rw [lookup_map (token_mem.mpr hi) (rank w),lookup_map (token_mem.mpr hj) (rank w)]

def fromWords (X Y : Pins) (xs ys : List Row) (i j : Row → Names) (k : Extrema.Test Colour) : Line :=
  xs.flatMap fun u => ys.flatMap fun v => (jointWords (X ∪ Y)).flatMap fun w =>
    signedPair (i u) (j v) (Sheets.charge w * jointTest X Y k u v (rank w))

private theorem across_rows (xs : List Row) {f g : Row → Line}
    (h : ∀ x, (f x).Perm (g x)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact List.Perm.append (h x) ih

theorem fromWords_eq (X Y : Pins) (xs ys : List Row) (i j : Row → Names) (k : Extrema.Test Colour) :
    sortedLine (fromWords X Y xs ys i j k) = sortedLine (jointLine X Y xs ys i j k) := by
  apply sortedLine_congr
  unfold fromWords jointLine orderLine
  refine across_rows xs fun u => across_rows ys fun v => ?_
  exact (jointWords_perm (X ∪ Y)).flatMap_right fun w =>
    signedPair (i u) (j v) (Sheets.charge w * jointTest X Y k u v (rank w))

end
end HasseJump.Clique.Slots.Syntax.Compiler
