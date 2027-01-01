import MathProofs.HasseJump.BagGuideFlow

/-! # The residual search returns the least minimum shore

Every zero cut containing the search starts also contains every discovery.
Across augmentations the capacities of all source shores drop together.
This resolves ties for the existing search without any further flow calls.
-/

namespace HasseJump.Frontier.Detour.Guide.Flow
open Finset

variable {V : Type} [DecidableEq V] {s d : V} {S T U : Finset V}
  {es : List (V × V)} {k : ℕ}

theorem walk_least (sub : S ⊆ T) (zero : cap T es = 0)
    (out : (walk d k S es).1 = .inl U) : U ⊆ T := by
  induction k generalizing S es with
  | zero =>
    by_cases h : d ∈ S
    · simp [walk,h] at out
    simp [walk,h] at out
    exact out ▸ sub
  | succ k ih =>
    by_cases h : d ∈ S
    · simp [walk,h] at out
    rw [walk, ite_eq_right h] at out
    have spec := (scan_spec S es).1
    cases e : scan S es with
    | mk hit i =>
      rw [e] at spec out
      cases hit with
      | none =>
        change (Sum.inl S : Step V) = .inl U at out
        have eq : S = U := Sum.inl.inj out
        exact eq ▸ sub
      | some p =>
        obtain ⟨x,y,r⟩ := p
        change Found S es (some (x,y,r)) at spec
        obtain ⟨hx,_,_,all⟩ := spec
        rw [all T, cap, Nat.add_eq_zero_iff] at zero
        have hy : y ∈ T := by
          by_contra off
          have j := zero.1
          simp [sub hx,off] at j
        have ok : insert y S ⊆ T := insert_subset hy sub
        cases w : walk d k (insert y S) r with
        | mk step j =>
          change restore x y (walk d k (insert y S) r).1 = .inl U at out
          rw [w] at out
          cases step with
          | inl A =>
            change (Sum.inl A : Step V) = .inl U at out
            have eq : A = U := Sum.inl.inj out
            subst A
            exact ih ok zero.2 (by rw [w])
          | inr q =>
            obtain ⟨a,l⟩ := q
            by_cases b : a = y <;> simp [restore,b] at out

/-- This is a subset guarantee for every tying cut, in addition to
the capacity guarantee of `run_spec`. -/
theorem run_least [Fintype V] (start : s ∈ T) (finish : d ∉ T)
    (out : (run s d k es).1 = some U) (low : cap T es ≤ cap U es) : U ⊆ T := by
  induction k generalizing es with
  | zero => simp [run] at out
  | succ k ih =>
    have ok := (run_spec s d (k+1) es).1
    rw [out] at ok
    obtain ⟨us,ud,_,_⟩ := ok
    have spec := (walk_spec d (Fintype.card V - 1) {s} es
      (by rw [card_singleton]; omega)).1
    rw [run] at out
    cases step : walk d (Fintype.card V - 1) {s} es with
    | mk hit i =>
      rw [step] at spec out
      cases hit with
      | inl A =>
        have eq : A = U := Option.some.inj out
        subst A
        obtain ⟨_,_,zero⟩ := spec
        exact walk_least (k := Fintype.card V - 1) (d := d) (singleton_subset_iff.mpr start)
          (Nat.eq_zero_of_le_zero (low.trans zero.le)) (by rw [step])
      | inr p =>
        obtain ⟨a,r⟩ := p
        obtain ⟨ha,_,all⟩ := spec
        have drop (W : Finset V) (hs : s ∈ W) (hd : d ∉ W) :
            cap W es = cap W r + 1 := by
          simpa [mem_singleton.mp ha,hs,hd] using all W
        rw [drop T start finish, drop U us ud] at low
        exact ih (es := r) out (Nat.le_of_succ_le_succ low)

end HasseJump.Frontier.Detour.Guide.Flow
