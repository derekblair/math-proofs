import HassePackedGuard
import HasseAffineLog

/-! Follow a proposed base-five word in the instruction tree without
reading a source tape. This only proposes a path. The final check
requires the exact word, the right actions on its own prefixes and
the guard on the actual file. -/
namespace HasseCounting.Stack.Replay.Batch
open Actions

private def unpackWord (z : ℕ) : List (Fin 5) :=
  if z < 5 then [] else ⟨z%5,Nat.mod_lt _ (by decide)⟩ :: unpackWord (z/5)
termination_by z
decreasing_by omega

private theorem unpack_number (ds : List (Fin 5)) :
    unpackWord (number ds) = ds ∧ 0 < number ds := by
  induction ds with
  | nil => rw [number,unpackWord]; exact ⟨rfl,by decide⟩
  | cons d ds ih =>
    rw [number]
    have ge : ¬ 5 * number ds + d.val < 5 := by omega
    have div : (5 * number ds + d.val)/5 = number ds := by omega
    have digit : (⟨(5 * number ds + d.val)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5) = d :=
      Fin.ext (by change (5 * number ds + d.val)%5 = d.val; omega)
    rw [unpackWord,ite_eq_right ge,div,digit,ih.1]
    exact ⟨rfl,by omega⟩

private def choiceBit (d : Fin 5) : Option Bool :=
  if d = 1 then some false else if d = 2 then some true else none

private theorem choice_pop (o : Option Bool) : choiceBit (popDigit o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

variable {K L : Type}

private def address : Code K L → List (Fin 5) → Path K
  | .jump _, _ | .halt, _ => []
  | .take _ _, [] | .put _ _ _, [] => []
  | .put k _ q, d :: ds => (k,d) :: address q ds
  | .take k f, d :: ds => (k,d) :: address (f (choiceBit d)) ds

def wordPath (c : Code K L) (z : ℕ) : Path K :=
  address c (unpackWord z).reverse

variable [DecidableEq K]

theorem word_path (c : Code K L) (s : Store K) :
    wordPath c (stamp c s) = actions c s := by
  rw [wordPath,stamp,(unpack_number _).1,List.reverse_reverse]
  induction c generalizing s with
  | jump | halt => rfl
  | put k b q ih =>
    rw [actions,List.map_cons,address,ih]
  | take k f ih =>
    rw [actions,List.map_cons,address,choice_pop,ih]

def checkedPath (c : Code K L) (v : File K) (z : ℕ) : Option (Path K) :=
  let ds := wordPath c z
  if word ds = z ∧ acceptsPath c v ds = true then some ds else none

theorem checked_path (c : Code K L) (v : File K) (z : ℕ) :
    checkedPath c v z =
      if z = stamp c (memory v 0) then some (actions c (memory v 0)) else none := by
  by_cases eq : z = stamp c (memory v 0)
  · subst z
    rw [ite_eq_left rfl,checkedPath,word_path]
    exact ite_eq_left ⟨rfl,(accepts_path _ _ _).mpr rfl⟩
  · rw [ite_eq_right eq]
    have bad : ¬ (word (wordPath c z) = z ∧ acceptsPath c v (wordPath c z) = true) := by
      rintro ⟨numbered,ok⟩
      rw [← (accepts_path _ _ _).mp ok] at numbered
      exact eq numbered.symm
    exact ite_eq_right bad

end HasseCounting.Stack.Replay.Batch
