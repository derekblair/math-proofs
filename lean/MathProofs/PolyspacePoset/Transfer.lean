import MathProofs.PolyspacePoset.Memory

/-! Contiguous blocks. Transfers copy from the low end. They allow
either direction between disjoint blocks, including a downward return
to a caller's reserved output area. -/
namespace PolyspacePoset.Store

def Holds (m : Memory) (a : ℕ) (xs : List Bool) :=
  ∀ i (h : i < xs.length), m (a+i) = xs[i]

def Apart (a k b l : ℕ) := a+k ≤ b ∨ b+l ≤ a

def Stable (m r : Memory) (a k : ℕ) :=
  ∀ i, (i < a ∨ a+k ≤ i) → r i = m i

variable {a b c i k l : ℕ} {m r s : Memory} {xs ys : List Bool}

theorem Holds.agree (hx : Holds m a xs) (e : Agree k m r) (h : a+xs.length ≤ k) :
    Holds r a xs := fun j hj => (e _ (by omega)).symm.trans (hx j hj)

theorem Holds.stable (hx : Holds m a xs) (e : Stable m r b k) (h : Apart a xs.length b k) :
    Holds r a xs := by
  intro j hj
  unfold Apart at h
  exact (e _ (by omega)).trans (hx j hj)

theorem Holds.append (hx : Holds m a xs) (hy : Holds m (a+xs.length) ys) :
    Holds m a (xs++ys) := by
  intro j hj
  by_cases h : j < xs.length
  · rw [List.getElem_append_left h]
    exact hx j h
  · rw [List.getElem_append_right (by omega : xs.length ≤ j)]
    rw [List.length_append] at hj
    rw [show a+j = a+xs.length+(j-xs.length) by omega]
    exact hy _ (by omega)

theorem Holds.cons {x : Bool} : Holds m a (x::xs) ↔ m a = x ∧ Holds m (a+1) xs := by
  constructor
  · intro h
    refine ⟨h 0 (Nat.zero_lt_succ _),?_⟩
    intro j hj
    rw [show a+1+j = a+(j+1) by omega]
    exact h (j+1) (Nat.succ_lt_succ hj)
  · rintro ⟨h,g⟩ j hj
    cases j with
    | zero => exact h
    | succ j =>
      rw [show a+j.succ = a+1+j by omega]
      exact g j (Nat.lt_of_succ_lt_succ hj)

theorem Stable.prefix (h : Stable m r a k) : Agree a m r :=
  fun j hj => (h j (.inl hj)).symm

theorem Stable.concat (h : Stable m r a k) (g : Stable r s (a+k) l) :
    Stable m s a (k+l) := by
  intro j hj
  exact (g j (by omega)).trans (h j (by omega))

def transfer (src dst : ℕ) : ℕ → Code
  | 0 => .done
  | n+1 => .seq (.set dst (.load src)) (transfer (src+1) (dst+1) n)

structure Moved (m : Memory) (a b k : ℕ) (r : Report) : Prop where
  ticks : r.ticks = k
  top : r.top ≤ max (a+k) (b+k)
  stable : Stable m r.mem b k
  copied : ∀ i, i < k → r.mem (b+i) = m (a+i)

theorem transfer_spec (m : Memory) (h : Apart a k b k) :
    Moved m a b k (run (transfer a b k) m) := by
  induction k generalizing m a b with
  | zero => exact ⟨rfl,Nat.zero_le _,fun _ _ => rfl,fun _ h => False.elim (by omega)⟩
  | succ k ih =>
    let m' := store m b (m a)
    have d : Apart (a+1) k (b+1) k := by unfold Apart at *; omega
    obtain ⟨t,p,e,g⟩ := ih m' d
    let r := run (transfer (a+1) (b+1) k) m'
    have w : Stable m m' b 1 := by
      intro j hj
      exact ite_eq_right (by omega : j ≠ b)
    change r.ticks = k at t
    change r.top ≤ _ at p
    have z : Moved m a b (k+1) ⟨r.mem,1+r.ticks,max (max (b+1) (a+1)) r.top⟩ := by
      refine ⟨by dsimp; omega,by dsimp; omega,?_,?_⟩
      · rw [Nat.add_comm k 1]
        exact w.concat e
      · intro j hj
        cases j with
        | zero =>
          change r.mem b = m a
          exact (e b (.inl (Nat.lt_succ_self _))).trans (ite_eq_left rfl)
        | succ j =>
          rw [show b+j.succ = b+1+j by omega,show a+j.succ = a+1+j by omega]
          have u := g j (Nat.lt_of_succ_lt_succ hj)
          exact u.trans (w _ (by unfold Apart at h; omega))
    exact z

theorem transfer_holds (hx : Holds m a xs) (d : Apart a xs.length b xs.length) :
    Holds (run (transfer a b xs.length) m).mem b xs :=
  fun j hj => ((transfer_spec m d).copied j hj).trans (hx j hj)

end PolyspacePoset.Store
