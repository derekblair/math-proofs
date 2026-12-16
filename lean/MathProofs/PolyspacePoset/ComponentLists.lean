import MathProofs.PolyspacePoset.ComponentSpan

/-! Decode the core and residual list operations directly
on component keys, preserving the specified order of labels. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume

variable {α : Type}

theorem slot_members (e : Keying α) (cs : List (Component α)) :
    (twoSlots (cs.map e.up.code)).filter (fun i => decide (0 < i)) =
      (cs.flatMap members).map e.code := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change List.filter _ (sideL (e.up.code c)::sideR (e.up.code c)::
      twoSlots (cs.map e.up.code)) = _
    rw [List.filter_cons,List.filter_cons,ih]
    cases c <;> simp [Keying.up,recordOf,e.pos,members]

theorem slot_hit (e : Keying α) (cs : List (Component α)) :
    twoSlots ((cs.map e.up.code).filter pairedKey) = (Volume.hit cs).map e.code := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filter_cons,paired_key]
    cases c with
    | single => exact ih
    | pair x y =>
      change sideL (joint (e.code x) (e.code y))::sideR (joint (e.code x) (e.code y))::
        twoSlots _ = _
      rw [left_joint,right_joint,ih]; rfl

theorem slot_remain (e : Keying α) (cs : List (Component α)) :
    ((cs.map e.up.code).filter (fun i => !pairedKey i)).map sideL = (remain cs).map e.code := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filter_cons,paired_key]
    cases c with
    | single x =>
      change sideL (joint (e.code x) 0)::List.map _ _ = _
      rw [left_joint,ih]; rfl
    | pair => exact ih

theorem slot_others (e : Keying α) (cs : List (Component α)) :
    ((cs.map e.up.code).filter pairedKey).map sideR = (others cs).map e.code := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.filter_cons,paired_key]
    cases c with
    | single => exact ih
    | pair x y =>
      change sideR (joint (e.code x) (e.code y))::List.map _ _ = _
      rw [right_joint,ih]; rfl

theorem slot_first (e : Keying α) (cs : List (Component α)) :
    (cs.map e.up.code).map sideL = (cs.map first).map e.code := by
  rw [List.map_map,List.map_map]
  congr 1
  funext c
  cases c <;> simp [Keying.up,recordOf,first]

end PolyspacePoset.Store.Physical.Builder
