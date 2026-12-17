import MathProofs.PolyspacePoset.StackTranslate

/-! Redirect emitted bits into a fresh stack. An instruction
may update arbitrarily many unobserved cells in the source
semantics, so the replacement at the reserved cell takes priority. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def unpackMark : Mark → Bool
  | .bit b => b
  | _ => false

def stash (j : ℕ) (z : Source) (s : File) : File :=
  {s with bank := fun i => if i = j then s.out.map unpackMark else s.bank i, out := z}

def divert (j : ℕ) (c : Change) : Change :=
  {c with update := fun i => if i = j then
    (c.put.map fun m => Edit.push (unpackMark m)).getD .keep else c.update i, put := none}

def redirect (j : ℕ) (z : Source) : Adapter j where
  file := stash j z
  pin := id
  edit := divert j
  sense := by
    intro s p h
    cases p with
    | input | dim => rfl
    | cell i =>
      change i+1 ≤ j at h
      simp only [id,Pin.sense,stash,ite_eq_right (by omega : i ≠ j)]
  act := by
    intro s c
    simp only [divert,stash,Change.act,Option.toList_none,List.nil_append]
    congr 1
    funext i
    by_cases e : i = j
    · cases c.put <;> simp [e,Edit.apply]
    · simp only [ite_eq_right e]

def loaded (tape : Strip) (s : Reg) (z : Source) (j : ℕ) (u : Strip) : File :=
  {layout tape s z with bank := fun i => if i = j then u else bankAt tape s i}

theorem loaded_value (tape : Strip) (s : Reg) (z : Source) {j : ℕ} (hj : 0 < j) (v : ℕ) :
    loaded tape s z j (dimension v) = layout tape (write s j v) z := by
  simp only [loaded,layout,read_other (by omega : 0 ≠ j)]
  congr 1
  funext i
  by_cases e : i = j
  · simp [bankAt,e,hj.ne']
  · simp [bankAt,e]

theorem redirect_fixed (j : ℕ) (z : Source) (p : Prog) :
    (redirect j z).program p = (redirect j []).program p := by
  induction p with
  | atom => rfl
  | seq _ _ l r => rw [Adapter.program,Adapter.program,l,r]
  | cond _ _ _ l r => rw [Adapter.program,Adapter.program,l,r]; rfl
  | loop _ _ l => rw [Adapter.program,Adapter.program,l]; rfl

theorem Runs.redirect_bits {tape u : Strip} {s : Reg} {p : Prog} {t j : ℕ}
    (h : Runs p (layout tape s []) (layout tape s (u.map Mark.bit)) t)
    (a : p.width ≤ j) (hj : 0 < j) (zero : s j = 0) (z : Source) :
    Runs ((redirect j []).program p) (layout tape s z) (loaded tape s z j u) t := by
  have r := h.translate (redirect j z) a
  have e : (redirect j z).file (layout tape s []) = layout tape s z := by
    change loaded tape s z j (dimension 0) = _
    rw [loaded_value _ _ _ hj,same s j _ zero]
  rw [redirect_fixed,e] at r
  have f : (u.map Mark.bit).map unpackMark = u := by simp [List.map_map,Function.comp_def,unpackMark]
  change Runs _ _ (loaded tape s z j ((u.map Mark.bit).map unpackMark)) _ at r
  rwa [f] at r

end PolyspacePoset.Store.Physical.Builder
