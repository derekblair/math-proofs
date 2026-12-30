import URMPostorderValues

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w : ℕ}

abbrev Address (b : ℕ) := BitVec (stateBits b)
abbrev Payload (b d w : ℕ) := Data d w (coeffBits b d)
abbrev Item (b d w : ℕ) := Address b × Payload b d w
abbrev Batch (b d w : ℕ) := List (Item b d w)

/-- Used by the compiler only. The evaluator needs just the initial
address and the branch banks. Unused addresses can name any good key. -/
structure Book (b : ℕ) where
  addr : State b → Address b
  source : Address b → State b
  good : ∀ i, Good (source i)
  recover : ∀ u, Good u → source (addr u) = u

theorem book_exists (b : ℕ) : Nonempty (Book b) := by
  classical
  have bound : Fintype.card (Candidates b) ≤ Fintype.card (Fin (2^stateBits b)) := by
    rw [Fintype.card_fin]
    exact (candidates_bound b).trans (states_power b)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let narrow : ∀ u : State b, Good u → Candidates b := fun u h =>
    ⟨⟨u.1,Nat.lt_succ_of_le h.2.1⟩,⟨u.2.1,Nat.lt_succ_of_le h.2.2.1⟩,u.2.2⟩
  let f : State b → Address b := fun u =>
    if h : Good u then BitVec.ofFin (e (narrow u h)) else 0
  have inj (u v : State b) (hu : Good u) (hv : Good v) (eq : f u = f v) : u = v := by
    simp only [f,dite_eq_left hu,dite_eq_left hv] at eq
    exact congrArg forgetBounds (e.injective (congrArg BitVec.toFin eq))
  let g : Address b → State b := fun i =>
    if h : ∃ u, Good u ∧ f u = i then h.choose else key (initial b)
  refine ⟨f,g,fun i => ?_,fun u hu => ?_⟩
  · unfold g
    split
    next h => exact h.choose_spec.1
    next => exact initial_good b
  · have h : ∃ v, Good v ∧ f v = f u := ⟨u,hu,rfl⟩
    rw [show g (f u) = h.choose from dite_eq_left h]
    exact inj _ _ h.choose_spec.1 hu h.choose_spec.2

variable (e : Book b)

theorem same_addr {u v : State b} (hu : Good u) (hv : Good v) :
    (same (e.addr u) (e.addr v)).bits = true ↔ u = v := by
  rw [same_bits]
  refine ⟨fun h => ?_, congrArg e.addr⟩
  rw [← e.recover u hu, h, e.recover v hv]

noncomputable def encode (d w : ℕ) (x : Entry b) : Item b d w :=
  (e.addr x.1, load d w (coeffBits b d) x.2)

noncomputable def batch (d w : ℕ) (xs : File b) : Batch b d w :=
  xs.map (encode e d w)

inductive Mode where
  | start | one | two (rightFirst : Bool)

abbrev Inst (b : ℕ) := Postorder.Op (State b) Poly

structure Bank (b d w : ℕ) where
  mode : Mode
  rows : Address b → Address b → Batch b d w

noncomputable def bank (d w : ℕ) : Inst b → Bank b d w
  | .start xs => ⟨.start,fun _ _ => batch e d w xs⟩
  | .one g => ⟨.one,fun i _ => batch e d w (g (e.source i))⟩
  | .two side g => ⟨.two side,fun i j => batch e d w (g (e.source i) (e.source j))⟩

def Short (z : Bank b d w) := ∀ i j, (z.rows i j).length ≤ branches b

theorem banks_short (d w : ℕ) (t : Tree b) :
    ∀ z ∈ (Postorder.script (compile (Polynomial.X : Poly) t)).map (bank e d w), Short z := by
  induction t with
  | empty =>
    simp only [compile, Postorder.script, List.map_singleton, List.mem_singleton]
    rintro z rfl i j
    exact le_trans (by decide : 1 ≤ 2) (two_branches b)
  | add x t ih =>
    simp only [compile, Postorder.script, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton]
    rintro z (hz|rfl)
    · exact ih z hz
    · intro i j
      simp only [bank,batch,List.length_map]
      exact intro_length _ _ (e.good i)
  | drop x t ih =>
    simp only [compile, Postorder.script, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton]
    rintro z (hz|rfl)
    · exact ih z hz
    · intro i j
      simp only [bank,batch,List.length_map]
      exact drop_length _ _
  | edge x y r a v t ih =>
    simp only [compile, Postorder.script, List.map_append, List.map_singleton, List.mem_append,
      List.mem_singleton]
    rintro z (hz|rfl)
    · exact ih z hz
    · intro i j
      simp only [bank,batch,List.length_map]
      exact edge_length _ _ _ _ _ _ _
  | join l r hl hr =>
    rw [compile,Postorder.script]
    split <;> simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton]
    · rintro z ((hz|hz)|rfl)
      · exact hl z hz
      · exact hr z hz
      · intro i j
        simp only [bank,batch,List.length_map]
        exact join_length _ _ (e.good i) (e.good j)
    · rintro z ((hz|hz)|rfl)
      · exact hr z hz
      · exact hl z hz
      · intro i j
        simp only [bank,batch,List.length_map]
        exact join_length _ _ (e.good i) (e.good j)

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.book_exists
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.same_addr
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.banks_short
