import LiteralWordRuns
namespace LiteralPathTransport
open LiteralWordRuns GlobalGapWords
variable {Q Alphabet : Type*}

def leftPos (u v : List Alphabet) (i : Fin (u.length+1)) :
    Fin ((u++v).length+1) := ⟨i.val, by simp only [List.length_append]; omega⟩

def rightPos (u v : List Alphabet) (i : Fin (v.length+1)) :
    Fin ((u++v).length+1) := ⟨u.length+i.val, by simp only [List.length_append]; omega⟩

def splitState (u v : List Alphabet) (r : Fin ((u++v).length+1) → Q) :=
  r (leftPos u v (Fin.last u.length))

def leftRestriction (A : Alphabet → Matrix Q Q ℕ) (u v : List Alphabet)
    (s t : Q) (r : ValidStates A (u++v) s t) :
    ValidStates A u s (splitState u v r.val) := by
  refine ⟨r.val ∘ leftPos u v,?_,rfl,?_⟩
  · exact r.property.1
  · intro i
    let j : Fin ((u++v).length) := ⟨i.val,by simp only [List.length_append]; omega⟩
    have h := r.property.2.2 j
    have e : (u++v).get j = u.get i := List.getElem_append_left i.isLt
    rw [e] at h
    exact h

def rightRestriction (A : Alphabet → Matrix Q Q ℕ) (u v : List Alphabet)
    (s t : Q) (r : ValidStates A (u++v) s t) :
    ValidStates A v (splitState u v r.val) t := by
  refine ⟨r.val ∘ rightPos u v,?_,?_,?_⟩
  · have eq : rightPos u v 0 = leftPos u v (Fin.last u.length) := by apply Fin.ext; simp [rightPos,leftPos]
    simp only [Function.comp_apply,eq,splitState]
  · have eq : rightPos u v (Fin.last v.length) = Fin.last (u++v).length := by
      apply Fin.ext; simp [rightPos]
    simpa only [Function.comp_apply,eq] using r.property.2.1
  · intro i
    let j : Fin ((u++v).length) := ⟨u.length+i.val,by simp only [List.length_append]; omega⟩
    have h := r.property.2.2 j
    have e : (u++v).get j = v.get i := by
      change (u++v)[u.length+i.val] = v[i.val]
      rw [List.getElem_append_right (by omega)]
      simp
    rw [e] at h
    exact h

/-- Restrict to any specified contiguous middle factor. -/
def slice (A : Alphabet → Matrix Q Q ℕ) (u v w : List Alphabet) (s t : Q)
    (r : ValidStates A ((u++v)++w) s t) :=
  rightRestriction A u v _ _ (leftRestriction A (u++v) w s t r)

def glueStates (u v : List Alphabet)
    (r : Fin (u.length+1) → Q) (s : Fin (v.length+1) → Q) :
    Fin ((u++v).length+1) → Q :=
  fun i => if h : i.val < u.length then r ⟨i.val, by omega⟩
    else s ⟨i.val-u.length,by have := i.isLt; simp only [List.length_append] at *; omega⟩

theorem glue_left (u v : List Alphabet) (r : Fin (u.length+1) → Q)
    (s : Fin (v.length+1) → Q) (he : r (Fin.last u.length)=s 0)
    (i : Fin (u.length+1)) : glueStates u v r s (leftPos u v i) = r i := by
  unfold glueStates
  split
  · rfl
  · rename_i h
    have hi : i.val = u.length := by have := i.isLt; simp [leftPos] at h; omega
    have hi' : i = Fin.last u.length := Fin.ext hi
    subst i
    change s ⟨u.length-u.length,_⟩ = r (Fin.last u.length)
    simpa using he.symm

theorem glue_right (u v : List Alphabet) (r : Fin (u.length+1) → Q)
    (s : Fin (v.length+1) → Q) (i : Fin (v.length+1)) :
    glueStates u v r s (rightPos u v i) = s i := by
  unfold glueStates
  split
  · rename_i h
    simp [rightPos] at h
  · congr 1
    apply Fin.ext
    simp [rightPos]

def glue (A : Alphabet → Matrix Q Q ℕ) (u v : List Alphabet)
    (s mid t : Q) (p : ValidStates A u s mid) (q : ValidStates A v mid t) :
    ValidStates A (u++v) s t := by
  have he := p.property.2.1.trans q.property.1.symm
  refine ⟨glueStates u v p.val q.val,?_,?_,?_⟩
  · have e : leftPos u v 0 = 0 := rfl
    rw [← e, glue_left u v p.val q.val he 0]
    exact p.property.1
  · have e : rightPos u v (Fin.last v.length) = Fin.last (u++v).length := by
      apply Fin.ext; simp [rightPos]
    rw [← e,glue_right]
    exact q.property.2.1
  · intro i
    by_cases hi : i.val < u.length
    · let j : Fin u.length := ⟨i.val,hi⟩
      have e : (u++v).get i = u.get j := List.getElem_append_left hi
      have ea : leftPos u v j.castSucc = i.castSucc := rfl
      have eb : leftPos u v j.succ = i.succ := rfl
      rw [e, ← ea, ← eb, glue_left _ _ _ _ he, glue_left _ _ _ _ he]
      exact p.property.2.2 j
    · let j : Fin v.length := ⟨i.val-u.length, by have := i.isLt; simp only [List.length_append] at *; omega⟩
      have e : (u++v).get i = v.get j := List.getElem_append_right (by omega)
      have ea : rightPos u v j.castSucc = i.castSucc := by
        apply Fin.ext
        change u.length + (i.val-u.length)=i.val
        omega
      have eb : rightPos u v j.succ = i.succ := by
        apply Fin.ext
        change u.length + ((i.val-u.length)+1)=i.val+1
        omega
      rw [e, ← ea, ← eb, glue_right, glue_right]
      exact q.property.2.2 j

/-- Segment paths through a prescribed ordered list of interior seams. The
list includes the terminal of every piece (including the last). -/
inductive Trace (A : Alphabet → Matrix Q Q ℕ) : List (List Alphabet) → Q → List Q → Q → Type _
  | nil (s) : Trace A [] s [] s
  | cons {u us s b bs t} : ValidStates A u s b → Trace A us b bs t →
      Trace A (u::us) s (b::bs) t

def traceFrom (A : Alphabet → Matrix Q Q ℕ) :
    (pieces : List (List Alphabet)) → (s t : Q) →
    ValidStates A pieces.flatten s t → Σ bs : List Q, Trace A pieces s bs t
  | [], s, t, r => by
    have e : s=t := r.property.1.symm.trans r.property.2.1
    subst t
    exact ⟨[],Trace.nil s⟩
  | u::us, s, t, r => by
    let p := leftRestriction A u us.flatten s t r
    let q := rightRestriction A u us.flatten s t r
    obtain ⟨bs,tr⟩ := traceFrom A us _ t q
    exact ⟨_::bs,Trace.cons p tr⟩

def traceTo (A : Alphabet → Matrix Q Q ℕ) :
    {pieces : List (List Alphabet)} → {s : Q} → {bs : List Q} → {t : Q} →
    Trace A pieces s bs t → ValidStates A pieces.flatten s t
  | [], _, _, _, .nil s => ⟨fun _ => s,rfl,rfl,fun i => Fin.elim0 i⟩
  | u::us, s, _, t, .cons p q => glue A u us.flatten s _ t p (traceTo A q)

/-- The seam states observed directly in a literal path at cumulative
piece lengths. -/
def observedSeams : (xs : List (List Alphabet)) →
    (Fin (xs.flatten.length+1) → Q) → List Q
  | [], _ => []
  | u::us, r => splitState u us.flatten r ::
      observedSeams us (r ∘ rightPos u us.flatten)

theorem traceFrom_observed (A : Alphabet → Matrix Q Q ℕ)
    (xs : List (List Alphabet)) (s t : Q) (r : ValidStates A xs.flatten s t) :
    (traceFrom A xs s t r).1 = observedSeams xs r.val := by
  induction xs generalizing s with
  | nil =>
    have eq : s=t := r.property.1.symm.trans r.property.2.1
    subst t
    rfl
  | cons u us ih =>
    simp only [traceFrom,observedSeams]
    generalize ht : traceFrom A us _ t (rightRestriction A u us.flatten s t r) = tr
    rcases tr with ⟨bs,p⟩
    have h := ih _ (rightRestriction A u us.flatten s t r)
    rw [ht] at h
    exact congrArg (_ :: ·) h

theorem traceTo_observed (A : Alphabet → Matrix Q Q ℕ)
    {xs : List (List Alphabet)} {s t : Q} {bs : List Q} (tr : Trace A xs s bs t) :
    observedSeams xs (traceTo A tr).val = bs := by
  induction tr with
  | nil => rfl
  | @cons u us s b bs t p q ih =>
    change splitState u us.flatten (glueStates u us.flatten p.val (traceTo A q).val) ::
      observedSeams us (glueStates u us.flatten p.val (traceTo A q).val ∘ rightPos u us.flatten) = b :: bs
    have he := p.property.2.1.trans (traceTo A q).property.1.symm
    have h₁ : splitState u us.flatten (glueStates u us.flatten p.val (traceTo A q).val) = b := by
      unfold splitState
      rw [glue_left _ _ _ _ he]
      exact p.property.2.1
    have h₂ : glueStates u us.flatten p.val (traceTo A q).val ∘ rightPos u us.flatten =
        (traceTo A q).val := by
      funext i
      exact glue_right _ _ _ _ i
    rw [h₁,h₂,ih]

def SameSupport [Fintype Q] [DecidableEq Q] (A : Alphabet → Matrix Q Q ℕ)
    (u v : List Alphabet) : Prop :=
  ∀ s t, 0 < word A u s t ↔ 0 < word A v s t

theorem trace_transport [Fintype Q] [DecidableEq Q] (A : Alphabet → Matrix Q Q ℕ)
    (hBool : ∀ l s t, A l s t ≤ 1)
    {xs ys : List (List Alphabet)} {s t : Q} {bs : List Q}
    (tr : Trace A xs s bs t) (h : List.Forall₂ (SameSupport A) xs ys) :
    Nonempty (Trace A ys s bs t) := by
  induction tr generalizing ys with
  | nil s =>
    cases h
    exact ⟨Trace.nil s⟩
  | @cons u us s b bs t p tr ih =>
    cases h with
    | @cons _ v _ vs huv hrest =>
      have hp := (positive_iff_literal A hBool u s b).mpr ⟨p⟩
      have hp' := (positive_iff_literal A hBool v s b).mp ((huv s b).mp hp)
      obtain ⟨p'⟩ := hp'
      obtain ⟨tr'⟩ := ih hrest
      exact ⟨Trace.cons p' tr'⟩

/-- Transport of the literal path's exact ordered seam-state trace. -/
theorem transport [Fintype Q] [DecidableEq Q] (A : Alphabet → Matrix Q Q ℕ)
    (hBool : ∀ l s t, A l s t ≤ 1)
    {xs ys : List (List Alphabet)} (s t : Q)
    (r : ValidStates A xs.flatten s t) (h : List.Forall₂ (SameSupport A) xs ys) :
    Nonempty (Trace A ys s (traceFrom A xs s t r).1 t) :=
  trace_transport A hBool (traceFrom A xs s t r).2 h

/-- The transported path is a literal accepting path, and both seam lists
are obtained by reading their respective cumulative piece lengths. -/
theorem transport_observed [Fintype Q] [DecidableEq Q] (A : Alphabet → Matrix Q Q ℕ)
    (hBool : ∀ l s t, A l s t ≤ 1)
    {xs ys : List (List Alphabet)} (s t : Q)
    (r : ValidStates A xs.flatten s t) (h : List.Forall₂ (SameSupport A) xs ys) :
    ∃ r' : ValidStates A ys.flatten s t,
      observedSeams ys r'.val = observedSeams xs r.val := by
  obtain ⟨tr⟩ := transport A hBool s t r h
  exact ⟨traceTo A tr,(traceTo_observed A tr).trans (traceFrom_observed A xs s t r)⟩

#print axioms transport_observed
#print axioms transport
#print axioms traceTo
#print axioms slice
#print axioms glue
end LiteralPathTransport
