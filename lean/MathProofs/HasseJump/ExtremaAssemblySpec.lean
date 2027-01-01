import MathProofs.HasseJump.ExtremaAssembly

/-! # Each pair of names denotes the coefficient and its negative

No validity hypothesis is needed to compile the recurrence. Validity
enters separately when interpreting the result as a histogram.
-/
namespace HasseJump.Extrema.Program
open Clique CountProgram CountProgram.Builder
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq K]

theorem paint_unit [Nonempty K] (A : Finset V) (c : V → Ink K)
    (q : Ink K → Ink K) (u : Key (Ink K)) : UnitTest (paintTest A c q u) :=
  fun s n => test_unit u (paint (pins A c) (pins A (q ∘ c)) q s) n

variable [DecidableEq V]

theorem link_unit (t : Term V K) (F : Later K) (b : Bool) (i j : K) (u : Key (Ink K)) :
    UnitTest (linkTest t F b i j u) := by
  unfold linkTest
  split
  · exact test_unit u
  · exact connect_unit _ _ _ (test_unit u)

variable [Fintype V] [Nonempty V]

theorem initial_spec {p : Plan} (base : Keeps [] p) (t : Term V K) (F : Later K)
    (b : Bool) (u : Key (Ink K)) :
    Denotes p (initial t F b u) (total t.verts (ink t b) (active t F) (test u)) := by
  let f := fun z => entry t.verts (ink t b) (active t F) z (test u)
  have ok (z) : IsSign (f z) := by
    unfold f entry
    split
    · apply IsSign.scale (test_unit u _ _)
      simp only [Sheets.polarity,abs_pow,abs_neg,abs_one,one_pow]
    · exact Or.inl rfl
  have h := orderLine_spec (constant base) (constant base) t.verts f ok
  rw [one_mul,one_mul] at h
  exact h

variable [Nonempty K]

def coeff (t : Term V K) (F : Later K) (b : Bool) (u : Key (Ink K)) : ℤ :=
  build t F b (test u)

theorem table_rows (t : Term V K) (F : Later K) (b : Bool) :
    table t F b = rowsOf (layout t b) (coeff t F b) := rfl

theorem assemble_spec (t : Term V K) (F : Later K) (b : Bool) (p : Plan) (base : Keeps [] p) :
    Keeps p (assemble t F b p).1 ∧
      ∀ u ∈ layout t b, Signed (assemble t F b p).1 ((assemble t F b p).2 u) (coeff t F b u) := by
  induction t generalizing F b p with
  | empty i =>
    rw [assemble]
    refine ⟨keep_batch _ _ _,batch_spec base _ _ _ ?_⟩
    intro u
    rw [coeff,build]
    exact initial_spec base _ _ _ _
  | leaf x i =>
    rw [assemble]
    refine ⟨keep_batch _ _ _,batch_spec base _ _ _ ?_⟩
    intro u
    rw [coeff,build]
    exact initial_spec base _ _ _ _
  | fork l r il ir =>
    let left := assemble l F false p
    let right := assemble r F true left.1
    obtain ⟨kl,hl⟩ := il F false p base
    obtain ⟨kr,hr⟩ := ir F true left.1 (base.trans kl)
    have keep : Keeps p right.1 := kl.trans kr
    simp only [assemble]
    refine ⟨keep.trans (keep_batch _ _ _),batch_spec (base.trans keep) _ _ _ ?_⟩
    intro u
    rw [coeff,build]
    exact jointLine_spec (pins l.verts (ink l false)) (pins r.verts (ink r true))
      (layout l false) (layout r true) left.2 right.2 (coeff l F false) (coeff r F true)
      (fun v hv => (hl v hv).keep kr) hr
      (paint_unit (l.verts ∪ r.verts) (banks l r) (shift b) u)
  | paint i j t ih =>
    let G := pull F (Term.recode i j)
    let child := assemble t G b p
    obtain ⟨keep,h⟩ := ih G b p base
    simp only [assemble]
    refine ⟨keep.trans (keep_batch _ _ _),batch_spec (base.trans keep) _ _ _ ?_⟩
    intro u
    rw [coeff,build]
    exact unaryLine_spec (base.trans keep) (layout t b) child.2 (coeff t G b) h
      (paint_unit t.verts (ink t b) (rename i j) u)
  | link i j t ih =>
    let G := shadow F i j
    let child := assemble t G b p
    obtain ⟨keep,h⟩ := ih G b p base
    simp only [assemble]
    refine ⟨keep.trans (keep_batch _ _ _),batch_spec (base.trans keep) _ _ _ ?_⟩
    intro u
    have step := unaryLine_spec (base.trans keep) (layout t b) child.2 (coeff t G b) h
      (link_unit t F b i j u)
    rw [coeff,build]
    by_cases z : F i j
    · simp only [linkTest,ite_eq_left z] at step ⊢
      exact step
    · simp only [linkTest,ite_eq_right z] at step ⊢
      exact step

end
end HasseJump.Extrema.Program
