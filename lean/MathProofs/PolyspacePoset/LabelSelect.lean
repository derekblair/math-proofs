import MathProofs.PolyspacePoset.LabelCount

/-! Select the j-th survivor by summing over positions of
the original list. Only one position can pass both tests. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial

def selectTerm (l : List ℕ) (p : ℕ → Bool) (j k : ℕ) :=
  if p (nth l k) then
    if Serial.same ((l.take k).filter p).length j then nth l k else 0
  else 0

theorem select_rule (l : List ℕ) (p : ℕ → Bool) (j : ℕ) :
    total l.length (selectTerm l p j) = nth (l.filter p) j := by
  induction l generalizing j with
  | nil => simp [total,nth]
  | cons a l ih =>
    rw [List.length_cons,total_cons,List.filter_cons]
    cases e : p a
    · have h : (fun k => selectTerm (a::l) p j (k+1)) = selectTerm l p j := by
        funext k
        simp [selectTerm,nth,List.take_succ_cons,e]
        rfl
      rw [h,ih]
      simp [selectTerm,nth,e]
    cases j with
    | zero =>
      have h : (fun k => selectTerm (a::l) p 0 (k+1)) = fun _ => 0 := by
        funext k
        simp [selectTerm,List.take_succ_cons,e,same_iff]
      rw [h]
      simp [selectTerm,nth,e,total,same_iff]
    | succ j =>
      have h : (fun k => selectTerm (a::l) p (j+1) (k+1)) = selectTerm l p j := by
        funext k
        simp [selectTerm,nth,List.take_succ_cons,e,same_iff]
      rw [h,ih]
      simp [selectTerm,nth,e,same_iff]

variable {X : Type} {W : Scope X} {l r : X → List ℕ} {p : X → ℕ → Bool}

theorem Span.filter (s : Span W l) (h : Tests W p) :
    Span W (fun x => (l x).filter (p x)) := by
  refine ⟨s.count (p := p) h,?_⟩
  intro Y V e a j m _
  simp only [← select_rule]
  apply (s.len.pull a).sum
  intro b hb
  have d := binding hb (fun y => (l (e y)).length)
  have f := a.thenOn d
  have k := (s.len.pull a).index b
  have v := s.read f k (fun z => z.2.isLt)
  have rank := ((s.pull f).take k (fun z => z.2.isLt.le)).count
    (p := fun z => p (e z.1)) (h.pull f)
  exact (h f v).cond ((rank.matchesNat (m.pull d)).cond v (Makes.zero _)) (Makes.zero _)

theorem has_ids {n : ℕ} {p : Machine.Matrix n} (l : DomainList p) (x : Point p) :
    hasLabel (ids l) x.index.val = contains (labels p) l x := by
  simp [hasLabel,ids,contains,labels,Function.comp_def]

theorem minus_ids {n : ℕ} {p : Machine.Matrix n} (q l : DomainList p) :
    ids (minus (labels p) q l) = (ids q).filter (fun i => !(hasLabel (ids l) i)) := by
  induction q with
  | nil => rfl
  | cons x q ih =>
    unfold minus at *
    rw [List.filter_cons,ids_cons,List.filter_cons,has_ids]
    split <;> simp [ih]

theorem Span.minus {n : X → ℕ} {q l : ∀ x, DomainList (shape (n x))}
    (s : Span W (fun x => ids (q x))) (t : Span W (fun x => ids (l x))) :
    Span W (fun x => ids (Serial.minus (labels _) (q x) (l x))) := by
  simp only [minus_ids]
  apply s.filter
  exact Tests.neg (p := fun x => hasLabel (ids (l x))) t.has

end PolyspacePoset.Store.Physical.Builder
