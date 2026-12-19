import MathProofs.PolyspacePoset.MatrixSplit
import MathProofs.PolyspacePoset.PhysicalPrice
import MathProofs.PolyspacePoset.RecoveryEnd

/-! The selector emits a one-bit branch tag. For A it
regenerates the comparison matrix in reverse order so a single
pass restores the original orientation. The other routes
receive the split and the matrix flags in field order. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

theorem Span.bit_source {X : Type} {W : Scope X} {u : X → Strip}
    (s : Span W (fun x => (u x).map Bool.toNat)) : Marked W u := by
  apply (s.len.loop (fun x i => if 0 < nth ((u x).map Bool.toNat) i
      then [Mark.bit true] else [Mark.bit false]) (fun b hb =>
    (s.read (binding hb _) (s.len.index b) (fun y => y.2.isLt)).printIf
      (PrintsAt.fixed _ _) (PrintsAt.fixed _ _))).eq
  intro x
  have e := congrArg (fun r : List ℕ => r.flatMap (fun i => if 0 < i then
    [Mark.bit true] else [Mark.bit false])) (recover_list ((u x).map Bool.toNat))
  simp only [List.flatMap_map] at e
  apply e.trans
  induction u x with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

theorem match_flags : Span matchingScope matrixFlags := by
  have m := match_dimension
  have t := AtField.beginAt match_mounted
  have l := (read_bundles (s := id) m t).2
  have r := (read_groups (s := id) m l).2
  unfold firstTape passTape at r
  have a := (read_table m r).2
  exact (AtField.labels (l := matrixFlags) (r := fun _ => [])
    ((m.mul m).eq (fun x => (matrixFlags_length _).symm)) (a.eq (by simp [flagTape]))).1

def chooseA (s : Sample) := Serial.same (methodIndex (select (points s))) 1

theorem choose_A (s : Sample) : chooseA s = true ↔ select (points s) = .A := by
  rw [chooseA,same_iff]
  exact method_injective.eq_iff (b := .A)

def streamFields (s : Sample) := splitBits s++flagTape s

def dispatchBits (s : Sample) : Strip :=
  if chooseA s then true::(matrixBits s).reverse else false::streamFields s

theorem dispatch_bits : Marked matchingScope dispatchBits := by
  have a : Marked matchingScope (fun s => (matrixBits s).reverse) := by
    apply Span.bit_source
    simp only [List.map_reverse]
    exact match_flags.reverse
  have b : Marked matchingScope flagTape := by
    apply (match_flags.len.loop (fun s i => address (nth (matrixFlags s) i+1)) (fun j hj =>
      (match_flags.read (binding hj _) (match_flags.len.index j) (fun y => y.2.isLt)).succ.address)).eq
    intro s
    have e := congrArg (fun r : List ℕ => r.flatMap (fun i => address (i+1)))
      (recover_list (matrixFlags s))
    simp only [List.flatMap_map] at e
    simp only [flagTape,fieldsOf,List.flatMap_map,List.map_flatMap]
    exact e
  have flag : Knows matchingScope chooseA :=
    (select_from_matches (s := id) match_dimension (.beginAt match_mounted)).matchesNat (.const _ 1)
  apply (Makes.printIf flag (a.cons true) ((split_fields.cat b).cons false)).eq
  intro s
  simp [dispatchBits,streamFields,Bool.toNat,apply_ite]

end PolyspacePoset.Store.Physical.Builder
