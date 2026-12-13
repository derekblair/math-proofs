import Mathproofs.MatrixExponent.AdjacentAcceptance

/-! The adjacent-checker wiring: every sorted bit is copied to its two
possible adjacent comparisons. The two unused end copies terminate
at one-slot all-ones tables. -/

namespace Mathproofs.MatrixExponent.Network

def checkerRoute (t : ℕ) : Bool → (Unit ⊕ Fin t) ≃ Fin (t+1)
  | false => {
    toFun := Sum.elim (fun _ => Fin.last t) Fin.castSucc
    invFun := Fin.lastCases (.inl ()) Sum.inr
    left_inv := by
      rintro (⟨⟩ | j) <;> simp
    right_inv := by
      intro j
      refine Fin.lastCases ?_ (fun e => ?_) j <;> simp }
  | true => {
    toFun := Sum.elim (fun _ => 0) Fin.succ
    invFun := Fin.cases (.inl ()) Sum.inr
    left_inv := by
      rintro (⟨⟩ | j) <;> simp
    right_inv := by
      intro j
      refine Fin.cases ?_ (fun e => ?_) j <;> simp }

abbrev CheckerPiece (t n : ℕ) :=
  MidWire (t+1) n ⊕ (Fin t ⊕ (Bool × Fin n))

abbrev checkerPorts (t n : ℕ) : CheckerPiece t n → Type
  | .inl _ => Unit ⊕ Bool
  | .inr (.inl _) => Bool × Fin n
  | .inr (.inr _) => Fin 1

instance (t n : ℕ) (j : CheckerPiece t n) : Fintype (checkerPorts t n j) := by
  rcases j with j | (j | j) <;> unfold checkerPorts <;> infer_instance

abbrev CheckerCopy (t n : ℕ) := MidWire (t+1) n × Bool

def checkerLayout (t n : ℕ) : (Σ j : CheckerPiece t n, checkerPorts t n j) ≃
    MidWire (t+1) n ⊕ (CheckerCopy t n × Bool) where
  toFun
    | ⟨.inl j,.inl ()⟩ => .inl j
    | ⟨.inl j,.inr b⟩ => .inr ((j,b),false)
    | ⟨.inr (.inl e),(b,i)⟩ =>
      .inr ((((checkerRoute t b) (.inr e),i),b),true)
    | ⟨.inr (.inr (b,i)),_⟩ =>
      .inr ((((checkerRoute t b) (.inl ()),i),b),true)
  invFun
    | .inl j => ⟨.inl j,.inl ()⟩
    | .inr ((j,b),false) => ⟨.inl j,.inr b⟩
    | .inr (((j,i),b),true) =>
      match (checkerRoute t b).symm j with
      | .inl _ => (⟨.inr (.inr (b,i)),0⟩ : (Σ j : CheckerPiece t n, checkerPorts t n j))
      | .inr e => (⟨.inr (.inl e),(b,i)⟩ : (Σ j : CheckerPiece t n, checkerPorts t n j))
  left_inv := by
    rintro ⟨j,p⟩
    rcases j with j | (e | ⟨b,i⟩)
    · rcases p with (⟨⟩ | b) <;> rfl
    · rcases p with ⟨b,i⟩
      change (match (checkerRoute t b).symm ((checkerRoute t b) (.inr e)) with
        | .inl _ => (⟨.inr (.inr (b,i)),0⟩ : (Σ j : CheckerPiece t n, checkerPorts t n j))
        | .inr e => (⟨.inr (.inl e),(b,i)⟩ : (Σ j : CheckerPiece t n, checkerPorts t n j))) = _
      simp
    · have hp : p = (0 : Fin 1) := Subsingleton.elim _ _
      subst p
      change (match (checkerRoute t b).symm ((checkerRoute t b) (.inl ())) with
        | .inl _ => (⟨.inr (.inr (b,i)),0⟩ : (Σ j : CheckerPiece t n, checkerPorts t n j))
        | .inr e => (⟨.inr (.inl e),(b,i)⟩ : (Σ j : CheckerPiece t n, checkerPorts t n j))) = _
      simp
  right_inv := by
    rintro (j | ⟨⟨⟨j,i⟩,b⟩,v⟩)
    · rfl
    · cases v
      · rfl
      · cases h : (checkerRoute t b).symm j with
        | inl u =>
          cases u
          have hp := (checkerRoute t b).apply_symm_apply j
          rw [h] at hp
          simp [h,hp]
        | inr e =>
          have hp := (checkerRoute t b).apply_symm_apply j
          rw [h] at hp
          simp [h,hp]

def checkerSplitPorts : Fin 3 ≃ Unit ⊕ Bool where
  toFun := ![.inl (),.inr false,.inr true]
  invFun
    | .inl _ => 0
    | .inr false => 1
    | .inr true => 2
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by
    rintro (⟨⟩ | b)
    · rfl
    · cases b <;> rfl

def checkerEnd {R : Type*} [CommSemiring R] : Network R (Fin 1) :=
  singleGate 1 (fun _ => 1)

noncomputable def checkerPieces {R : Type*} [CommSemiring R] (t n : ℕ) :
    (j : CheckerPiece t n) → Network R (checkerPorts t n j)
  | .inl _ => splitter.relabel checkerSplitPorts
  | .inr (.inl _) => strictWord n
  | .inr (.inr _) => checkerEnd

noncomputable def checker {R : Type*} [CommSemiring R] (t n : ℕ) :
    Network R (MidWire (t+1) n) :=
  (parallel (checkerPieces t n)).glue (checkerLayout t n)

end Mathproofs.MatrixExponent.Network

#print axioms Mathproofs.MatrixExponent.Network.checker

namespace Mathproofs.MatrixExponent.Network

theorem eval_checker_split {R : Type*} [CommSemiring R] (t n : ℕ)
    (u : MidWire (t+1) n → Bool) (v : CheckerCopy t n → Bool) (j : MidWire (t+1) n) :
    (checkerPieces (R := R) t n (.inl j)).eval
      (fun p => gluedExterior (checkerLayout t n) u v ⟨.inl j,p⟩) =
    if v (j,false) = u j ∧ v (j,true) = u j then 1 else 0 := by
  simp only [checkerPieces, eval_relabel, eval_splitter]
  rfl

theorem eval_checker_compare {R : Type*} [CommSemiring R] (t n : ℕ)
    (u : MidWire (t+1) n → Bool) (v : CheckerCopy t n → Bool) (e : Fin t) :
    (checkerPieces (R := R) t n (.inr (.inl e))).eval
      (fun p => gluedExterior (checkerLayout t n) u v ⟨.inr (.inl e),p⟩) =
    if WordComparator.value n (fun i => v ((e.castSucc,i),false)) <
       WordComparator.value n (fun i => v ((e.succ,i),true)) then 1 else 0 := by
  simp only [checkerPieces, eval_strictWord]
  rfl

theorem eval_checker_end {R : Type*} [CommSemiring R] (t n : ℕ)
    (u : MidWire (t+1) n → Bool) (v : CheckerCopy t n → Bool) (j : Bool × Fin n) :
    (checkerPieces (R := R) t n (.inr (.inr j))).eval
      (fun p => gluedExterior (checkerLayout t n) u v ⟨.inr (.inr j),p⟩) = 1 := by
  rw [checkerPieces, checkerEnd, eval_singleGate]

open Classical in
theorem eval_checker {R : Type*} [CommSemiring R] (t n : ℕ) (u : MidWire (t+1) n → Bool) :
    (checker (R := R) t n).eval u =
    ∏ e : Fin t, if WordComparator.value n (fun i => u (e.castSucc,i)) <
       WordComparator.value n (fun i => u (e.succ,i)) then 1 else 0 := by
  rw [checker, eval_glue]
  let p : CheckerCopy t n → Bool := fun x => u x.1
  rw [Finset.sum_eq_single p]
  · rw [eval_parallel, Fintype.prod_sum_type, Fintype.prod_sum_type]
    have hs : (∏ j : MidWire (t+1) n,
        (checkerPieces (R := R) t n (.inl j)).eval
          (fun q => gluedExterior (checkerLayout t n) u p ⟨.inl j,q⟩)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      rw [eval_checker_split]
      simp [p]
    have he : (∏ j : Bool × Fin n,
        (checkerPieces (R := R) t n (.inr (.inr j))).eval
          (fun q => gluedExterior (checkerLayout t n) u p ⟨.inr (.inr j),q⟩)) = 1 := by
      apply Finset.prod_eq_one
      intro j _
      exact eval_checker_end t n u p j
    rw [hs,he,one_mul,mul_one]
    apply Finset.prod_congr rfl
    intro e _
    exact eval_checker_compare t n u p e
  · intro v _ hv
    have bad : ∃ x : CheckerCopy t n, v x ≠ p x := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨⟨j,b⟩,h⟩ := bad
    rw [eval_parallel]
    apply Finset.prod_eq_zero (Finset.mem_univ (.inl j))
    rw [eval_checker_split]
    cases b
    · exact ite_eq_right (fun hc => h hc.1)
    · exact ite_eq_right (fun hc => h hc.2)
  · simp

theorem volume_checkerEnd {R : Type*} [CommSemiring R] :
    (checkerEnd (R := R)).volume = 2 := by
  exact volume_singleGate (R := R) (1 : Fin 4) (fun _ => 1)

theorem volume_checker {R : Type*} [CommSemiring R] (t n : ℕ) :
    (checker (R := R) t n).volume = t*(3+18*n)+2*(t+1)*n+4*n := by
  have h := volume_glue (parallel (checkerPieces (R := R) t n)) (checkerLayout t n)
  simp only [volume_parallel, Fintype.sum_sum_type, checkerPieces, volume_relabel_eq,
    volume_splitter, volume_strictWord, volume_checkerEnd,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool] at h
  change (checker (R := R) t n).volume + ((t+1)*n)*2 = _ at h
  simp at h
  ring_nf at h ⊢
  omega

end Mathproofs.MatrixExponent.Network

#print axioms Mathproofs.MatrixExponent.Network.eval_checker
#print axioms Mathproofs.MatrixExponent.Network.volume_checker
