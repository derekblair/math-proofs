import OfflineBarrier

set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace TokushigeTwoTail
abbrev Hue := Fin 3
abbrev Word6 := Fin 6 → Hue
abbrev Center4 := Fin 4 → Word6

def tup {n : Nat} (l : List Hue) (i : Fin n) : Hue := l[i.val]!

def col6 (j : Fin 6) : Fin 4 → Hue :=
  if j=0 then tup [0,0,0,0] else if j=1 then tup [0,0,0,1] else
  if j=2 then tup [0,0,0,2] else if j=3 then tup [0,0,1,0] else
  if j=4 then tup [0,1,0,0] else tup [0,2,2,0]

def center4 (i : Fin 4) (j : Fin 6) : Hue := col6 j i
def mark6 : Word6 := tup [0,1,0,2,2,1]
def histCount (w v : Word6) (h : Hue) : Nat :=
  (List.finRange 6).countP (fun j => decide (w j - v j = h))

def clean4 (w : Word6) : Prop := ∀ (i : Fin 4) (h : Hue), histCount w (center4 i) h=2
instance (w : Word6) : Decidable (clean4 w) := by unfold clean4; infer_instance

def rot (w : Word6) (t : Hue) : Word6 := fun j => w j-t

def q6 (a b c d e f : Hue) : Bool :=
  let w : Word6 := tup [a,b,c,d,e,f]
  (!decide (clean4 w)) ||
    (List.finRange 3).any (fun t => (List.finRange 6).all (fun j => decide (w j=rot mark6 t j)))

def sixInputs (q : Hue→Hue→Hue→Hue→Hue→Hue→Bool) : Bool :=
  let vals := List.finRange 3
  vals.all (fun a => vals.all (fun b => vals.all (fun c =>
    vals.all (fun d => vals.all (fun e => vals.all (fun f => q a b c d e f))))))

theorem six_inputs : sixInputs q6 = true := by decide

theorem six_inputs_at (a b c d e f : Hue) : q6 a b c d e f = true := by
  have all := List.all_eq_true.mp six_inputs a (by simp)
  have all := List.all_eq_true.mp all b (by simp)
  have all := List.all_eq_true.mp all c (by simp)
  have all := List.all_eq_true.mp all d (by simp)
  have all := List.all_eq_true.mp all e (by simp)
  exact List.all_eq_true.mp all f (by simp)

theorem four_rigidity :
    (∀ t : Hue, clean4 (rot mark6 t)) ∧
    (∀ w : Word6, clean4 w → ∃ t : Hue, ∀ j, w j=rot mark6 t j) := by
  refine ⟨by decide, ?_⟩
  have hh (a b c d e f : Hue) :
       let w : Word6 := tup [a,b,c,d,e,f]
       clean4 w → ∃ t : Hue, ∀ j, w j=rot mark6 t j := by
    dsimp
    intro hw
    have hb := six_inputs_at a b c d e f
    rw [q6] at hb
    simp only [hw, decide_true, Bool.not_true, Bool.false_or] at hb
    obtain ⟨t,_,ht⟩ := List.any_eq_true.mp hb
    exact ⟨t,fun j => of_decide_eq_true (List.all_eq_true.mp ht j (by simp))⟩
  intro w hw
  let wf : Word6 := tup [w 0,w 1,w 2,w 3,w 4,w 5]
  have e : wf=w := by
    funext j
    have hs : ∀ j : Fin 6, j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by decide
    rcases hs j with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact e ▸ hh (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (e.symm ▸ hw)

def hist3 (w c : Word6) : Triple :=
  (histCount w c 0,histCount w c 1,histCount w c 2)

def constantHueCenter (v : Hue) : Word6 := fun j => mark6 j-v
def realA (w : Word6) : Block :=
  (2,(hist3 w (constantHueCenter 1),hist3 w (constantHueCenter 2)))
def realB (w : Word6) : Block :=
  (2,(hist3 w (constantHueCenter 2),hist3 w (constantHueCenter 2)))

theorem realA_rotate (t : Hue) (s : TwoRows) :
    next s (realA (rot mark6 t)) 0 = next s firstFixed t := by
  have hh : ∀ t : Hue,
      (realA (rot mark6 t)).2 = (Shift t firstFixed.2.1, Shift t firstFixed.2.2) := by decide
  unfold next
  have h := hh t
  rw [show (realA (rot mark6 t)).1=firstFixed.1 from rfl]
  simp only [Shift]
  exact congrArg (fun z : TwoRows => (plus s.1 z.1 firstFixed.1, plus s.2 z.2 firstFixed.1)) h

theorem realB_rotate (t : Hue) (s : TwoRows) :
    next s (realB (rot mark6 t)) 0 = next s secondFixed t := by
  have hh : ∀ t : Hue,
      (realB (rot mark6 t)).2 = (Shift t secondFixed.2.1, Shift t secondFixed.2.2) := by decide
  unfold next
  rw [show (realB (rot mark6 t)).1=secondFixed.1 from rfl]
  simp only [Shift]
  exact congrArg (fun z : TwoRows => (plus s.1 z.1 secondFixed.1, plus s.2 z.2 secondFixed.1)) (hh t)

/-- The two-block obstruction persists if every internally balanced
marking of each fixed block is allowed; the start is still fixed. -/
theorem rigid_blocks_no_offline_lift (w₁ w₂ : Word6)
    (h₁ : clean4 w₁) (h₂ : clean4 w₂) :
    good (next (next shiftedStart (realA w₁) 0) (realB w₂) 0) = false := by
  obtain ⟨t₁, ht₁⟩ := four_rigidity.2 w₁ h₁
  obtain ⟨t₂, ht₂⟩ := four_rigidity.2 w₂ h₂
  rw [funext ht₁, funext ht₂, realA_rotate, realB_rotate]
  exact two_block_fixed_barrier.2.2.2 t₁ t₂

#print axioms four_rigidity
#print axioms rigid_blocks_no_offline_lift
end TokushigeTwoTail
