import HasseAffineStep

/-! Select instructions by their action words. Keep the absolute position
of every match, counting even the instructions that fail the test. -/
namespace HasseCounting.Stack.Replay.Batch

abbrev Events := List (ℕ × ℕ)

def marked (keep : ℕ → Bool) : ℕ → List ℕ → Events
  | _, [] => []
  | i, z :: zs =>
    if keep z then (i,z) :: marked keep (i+1) zs else marked keep (i+1) zs

theorem marked_append (keep : ℕ → Bool) (i : ℕ) (xs ys : List ℕ) :
    marked keep i (xs ++ ys) = marked keep i xs ++ marked keep (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,List.length_cons,marked,marked,ih,
      show i+1+xs.length = i+(xs.length+1) by omega]
    cases keep x <;> rfl

private theorem lower {keep : ℕ → Bool} {i k z : ℕ} {xs : List ℕ}
    (h : (k,z) ∈ marked keep i xs) : i ≤ k := by
  induction xs generalizing i with
  | nil => simp [marked] at h
  | cons x xs ih =>
    rw [marked] at h
    split at h
    · rcases List.mem_cons.mp h with eq | mem
      · exact le_of_eq (congrArg Prod.fst eq).symm
      · exact Nat.le_of_succ_le (ih mem)
    · exact Nat.le_of_succ_le (ih h)

theorem marked_nodup (keep : ℕ → Bool) (i : ℕ) (xs : List ℕ) :
    (marked keep i xs).Nodup := by
  induction xs generalizing i with
  | nil => exact List.nodup_nil
  | cons z zs ih =>
    rw [marked]
    split
    · exact List.nodup_cons.mpr ⟨fun h => Nat.not_succ_le_self i (lower h),ih (i+1)⟩
    · exact ih (i+1)

theorem mem_marked (keep : ℕ → Bool) (i j z : ℕ) (xs : List ℕ) :
    (i+j,z) ∈ marked keep i xs ↔ xs[j]? = some z ∧ keep z = true := by
  induction xs generalizing i j with
  | nil => simp [marked]
  | cons x xs ih =>
    cases j with
    | zero =>
      have absent : (i,z) ∉ marked keep (i+1) xs :=
        fun h => Nat.not_succ_le_self i (lower h)
      change (i,z) ∈ marked keep i (x :: xs) ↔ some x = some z ∧ keep z = true
      rw [marked,Option.some.injEq]
      split
      · rename_i hit
        rw [List.mem_cons,or_iff_left absent]
        constructor
        · intro eq
          have same : z = x := congrArg Prod.snd eq
          exact ⟨same.symm,same.symm ▸ hit⟩
        · rintro ⟨rfl,_⟩
          rfl
      · rename_i miss
        exact iff_of_false absent (by rintro ⟨rfl,h⟩; exact miss h)
    | succ j =>
      have ne : i+j.succ ≠ i := by omega
      have eq := ih (i+1) j
      rw [show i+1+j = i+j.succ by omega] at eq
      rw [marked,List.getElem?_cons_succ]
      split
      · rw [List.mem_cons]
        have different : (i+j.succ,z) ≠ (i,x) := fun h => ne (congrArg Prod.fst h)
        exact (or_iff_right different).trans eq
      · exact eq

/-- Inspect every band, including those strictly inside a repeated row.
A zero-length band with a selected word can only disable a jump. -/
def Tile.quiet (t : Tile) (keep : ℕ → Bool) : Bool :=
  t.runs.all fun b => keep b.2 == false

theorem Tile.quiet_spec (t : Tile) (keep : ℕ → Bool) (h : t.quiet keep = true) (i : ℕ) :
    marked keep i t.expand = [] := by
  have miss (z : ℕ) (mem : z ∈ t.expand) : keep z = false := by
    unfold Tile.expand at mem
    obtain ⟨j,_,row⟩ := List.mem_flatMap.mp mem
    unfold Batch.expand at row
    obtain ⟨b,hb,rep⟩ := List.mem_flatMap.mp row
    have eq : z = b.2 := (List.mem_replicate.mp rep).2
    rw [eq]
    exact beq_iff_eq.mp (List.all_eq_true.mp h b hb)
  suffices ∀ xs : List ℕ, (∀ z ∈ xs, keep z = false) → marked keep i xs = [] from
    this t.expand miss
  intro xs
  induction xs generalizing i with
  | nil => intro; rfl
  | cons z zs ih =>
    intro all
    rw [marked,all z List.mem_cons_self,ite_eq_right (by decide)]
    exact ih _ fun y hy => all y (List.mem_cons_of_mem _ hy)

end HasseCounting.Stack.Replay.Batch
