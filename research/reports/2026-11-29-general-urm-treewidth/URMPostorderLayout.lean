import URMPostorderDispatch

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
/-- A fixed layout, built by concatenation and indexing. -/
structure Layout (α : Type) (n : ℕ) where
  write : α → List Bool
  fixed : ∀ x, (write x).length = n
  inj : Function.Injective write

namespace Layout
variable {α β : Type} {m n : ℕ}

def flag : Layout Bool 1 :=
  ⟨fun a => [a],fun _ => rfl,by intro x y h; simpa using h⟩

def word (n : ℕ) : Layout (BitVec n) n where
  write x := List.ofFn fun i : Fin n => x.getLsbD i.val
  fixed _ := List.length_ofFn
  inj := by
    intro x y h
    exact BitVec.eq_of_getLsbD_eq fun i hi => congrFun (List.ofFn_injective h) ⟨i,hi⟩

def both (a : Layout α m) (b : Layout β n) : Layout (α × β) (m+n) where
  write p := a.write p.1 ++ b.write p.2
  fixed p := by rw [List.length_append,a.fixed,b.fixed]
  inj := by
    intro x y h
    obtain ⟨l,r⟩ := List.append_inj h ((a.fixed x.1).trans (a.fixed y.1).symm)
    exact Prod.ext (a.inj l) (b.inj r)

def optional (a : Layout α n) : Layout (Option α) (n+1) where
  write x := x.isSome :: x.elim (List.replicate n false) a.write
  fixed x := by cases x <;> simp [a.fixed]
  inj := by
    intro x y h
    cases x <;> cases y <;> simp_all [a.inj.eq_iff]

def vector (n : ℕ) (a : Layout α m) : Layout (Fin n → α) (n*m) := by
  induction n with
  | zero =>
    exact ⟨fun _ => [],fun _ => (zero_mul m).symm,
      fun _ _ _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    have e : (n+1)*m = m+n*m := by rw [Nat.succ_mul,add_comm]
    rw [e]
    let z := a.both ih
    exact ⟨fun f => z.write (f 0,fun i => f i.succ),fun _ => z.fixed _,by
      intro f g h
      have h' := z.inj h
      funext i
      exact Fin.cases (congrArg Prod.fst h') (fun j => congrFun (congrArg Prod.snd h') j) i⟩

def byIndex (e : β ≃ Fin n) (a : Layout α m) : Layout (β → α) (n*m) :=
  ⟨fun f => (vector n a).write (f ∘ e.symm),fun _ => (vector n a).fixed _,by
    intro f g h
    funext i
    simpa using congrFun ((vector n a).inj h) (e i)⟩

def addressed (n : ℕ) (a : Layout α m) : Layout (BitVec n → α) (2^n*m) :=
  byIndex ⟨BitVec.toFin,BitVec.ofFin,fun _ => rfl,fun _ => rfl⟩ a

noncomputable def indexed (b : ℕ) (a : Layout α m) :
    Layout (Kind b → α) (kinds b * m) :=
  byIndex ((Fintype.equivFin (Kind b)).trans (finCongr (kinds_eq b))) a

def resize (a : Layout α m) (h : m = n) : Layout α n := h ▸ a

end Layout

open Layout
variable (b d w : ℕ)

def slotLayout : Layout (Slot b d w) (rowBits b d w) :=
  optional ((word (stateBits b)).both ((word (w+1)).both
    ((vector (d+1) (word (coeffBits b d+1))).resize (mul_comm _ _))))

def imageLayout : Layout (Image b d w) (bankBits b d w) :=
  (flag.both flag).both (addressed (stateBits b) (addressed (stateBits b)
    (vector (branches b) (slotLayout b d w))))

def resident (b d w : ℕ) := stateBits b + kinds b * bankBits b d w + d * cmdBits b w

theorem layouts :
    Nonempty (Layout ((Address b × Library b d w) × (Fin d → Command b w)) (resident b d w)) ∧
    Nonempty (Layout (Fin (states b) → Slot b d w) (Frame b d w)) ∧
    Nonempty (Layout (Fin (attempts b) → Slot b d w) (Raw b d w)) := by
  let command : Layout (Command b w) (cmdBits b w) :=
    ((indexed b flag).both (flag.both (word (w+1)))).resize (by unfold cmdBits; omega)
  exact ⟨⟨((word (stateBits b)).both (indexed b (imageLayout b d w))).both (vector d command)⟩,
    ⟨vector _ (slotLayout b d w)⟩,⟨vector _ (slotLayout b d w)⟩⟩

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Layout.word
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Layout.both
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Layout.optional
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Layout.vector
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Layout.byIndex
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.slotLayout
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.imageLayout
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.layouts
