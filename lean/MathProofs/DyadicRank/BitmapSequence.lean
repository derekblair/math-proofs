import MathProofs.DyadicRank.BitmapAllocate
import MathProofs.DyadicRank.BitmapTrace

/-! Commands carry no proposed slot on allocation. A suspended
ticket cannot be chosen by the selector. Clients need only avoid
releasing that particular index. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap
open Route (Input)
variable {n p i : ℕ} {a : Heap n} {P : Plan} {t : Ticket n} {N : Input n}

inductive Command (n : ℕ) where
  | put (rows : Input n) (arity : ℕ)
  | drop (index : ℕ)

def Command.allowed (P : Plan) : Command n → Prop
  | .put rows q => Within P rows q
  | .drop _ => True

def runOne (a : Heap n) : Command n → Heap n
  | .put rows q => (allocate a rows q).heap
  | .drop j => (release a j).2

theorem runOne_spec (ha : Ready P a) {op : Command n} (ho : Command.allowed P op) :
    Ready P (runOne a op) ∧
      ∀ i t, slot a i = some t → op ≠ .drop i → Keeps a (runOne a op) i := by
  cases op with
  | put rows q =>
    by_cases hf : Full a
    · rw [runOne,allocate_full hf]
      exact ⟨ha,fun _ _ _ _ => Keeps.refl _ _⟩
    · change Within P rows q at ho
      obtain ⟨j,b,s,he,hp⟩ := allocate_spec ha ho hf
      rw [runOne,he]
      refine ⟨hp.ready,?_⟩
      intro i t ht _
      apply hp.placed.others
      intro e
      subst i
      simp [slot,hp.available.1] at ht
  | drop j =>
    refine ⟨ha.release j,?_⟩
    intro i t _ h
    have hi : i ≠ j := by
      intro e
      subst i
      exact h rfl
    exact (next_spec ha.valid (.drop j) hi).2

theorem run_spec (ha : Ready P a) (ops : List (Command n))
    (ho : ∀ op ∈ ops, Command.allowed P op) :
    Ready P (ops.foldl runOne a) ∧
      ∀ i t, slot a i = some t → Command.drop i ∉ ops → Keeps a (ops.foldl runOne a) i := by
  induction ops generalizing a with
  | nil => exact ⟨ha,fun _ _ _ _ => Keeps.refl _ _⟩
  | cons op ops ih =>
    obtain ⟨hb,hk⟩ := runOne_spec ha (ho op (by simp))
    obtain ⟨hc,hl⟩ := ih hb (fun q hq => ho q (List.mem_cons_of_mem _ hq))
    refine ⟨hc,?_⟩
    intro i t ht h
    have he := hk i t ht (fun e => h (List.mem_cons.mpr (Or.inl e.symm)))
    exact he.trans (hl i t (he.same.trans ht) (fun hm => h (List.mem_cons_of_mem _ hm)))

theorem Resident.survives (ht : Resident a i t N p) (ha : Ready P a) (ops : List (Command n))
    (ho : ∀ op ∈ ops, Command.allowed P op) (hi : Command.drop i ∉ ops) :
    Resident (ops.foldl runOne a) i t N p :=
  ht.keep ((run_spec ha ops ho).2 i t ht.ticket hi)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap
