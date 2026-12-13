import MathProofs.IdealRefresh.Cells

/-! # Upper bounds for arbitrary one-copy decision trees

Fixing the four endpoint bits turns the two outer queries into constants.
The adaptive argument allows either order for the two remaining queries.
In the fixed case the decoder can know both row flips, but the tables
themselves are chosen before either flip is seen.
-/
namespace IdealRefresh
open Site

private theorem endpoints {P : Rule} {S : Finset Site} {g : World → Key}
    (h : Local P S g) (d : Grant) (hl : left ∉ S) (hr : right ∉ S) :
    ∃ k, ∀ e, g (restore d e) = k := by
  induction h with
  | stop k => exact ⟨k, fun _ => rfl⟩
  | @ask S s f hs _ g _ ih =>
    have a := fun b => ih b (fun h => hl (Finset.mem_of_mem_erase h))
      (fun h => hr (Finset.mem_of_mem_erase h))
    cases s with
    | start => simpa only [first_view] using a (f d.1 d.2.2.1)
    | finish => simpa only [last_view] using a (f d.2.1 d.2.2.2)
    | left => exact (hl hs).elim
    | right => exact (hr hs).elim

private theorem oneView {P : Rule} {S : Finset Site} {g : World → Key}
    (h : Local P S g) (d : Grant) (t : Site)
    (ho : ∀ s ∈ S, s ≠ start → s ≠ finish → s = t) :
    ∃ (f : Table) (a : Bool → Key), ∀ e, g (restore d e) = a (answer t f (restore d e)) := by
  induction h with
  | stop k => exact ⟨fun _ _ => false, fun _ => k, fun _ => rfl⟩
  | @ask S s f hs _ g next ih =>
    have a := fun b => ih b fun u hu => ho u (Finset.mem_of_mem_erase hu)
    by_cases h₀ : s = start
    · subst s
      simpa only [first_view] using a (f d.1 d.2.2.1)
    by_cases h₃ : s = finish
    · subst s
      simpa only [last_view] using a (f d.2.1 d.2.2.2)
    have eq := ho s hs h₀ h₃
    subst t
    have gone : ∀ u, u ≠ start → u ≠ finish → u ∉ S.erase s := by
      intro u h₁ h₂ h
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
      exact ne (ho u mem h₁ h₂)
    have c := fun b => endpoints (next b) d (gone left (by decide) (by decide))
      (gone right (by decide) (by decide))
    choose k hk using c
    exact ⟨f,k,fun e => hk _ e⟩

private def swapYZ : Core ≃ Core where
  toFun e := (e.1, xor e.2 e.1.2)
  invFun e := (e.1, xor e.2 e.1.2)
  left_inv := by rintro ⟨⟨x,t⟩,y⟩; cases t <;> cases y <;> rfl
  right_inv := by rintro ⟨⟨x,t⟩,y⟩; cases t <;> cases y <;> rfl

private theorem otherOrder (f : Table) (g : Bool → Table) (a : Bool → Bool → Key) :
    coreScore (fun e => a (rbit f e) (lbit (g (rbit f e)) e)) ≤ 5 := by
  have r : ∀ e, rbit f (swapYZ e) = lbit f e := by
    rintro ⟨⟨x,t⟩,y⟩
    cases t <;> cases y <;> rfl
  unfold coreScore
  rw [← Equiv.sum_comp swapYZ]
  simp only [r]
  exact adaptive_core f g a

theorem conditional_le {P : Rule} {S : Finset Site} {g : World → Key}
    (h : Local P S g) (d : Grant) : coreScore (fun e => g (restore d e)) ≤ 5 := by
  induction h with
  | stop k =>
    exact adaptive_core (fun _ _ => false) (fun _ _ _ => false) (fun _ _ => k)
  | @ask S s f hs _ g next ih =>
    cases s with
    | start => simpa only [first_view] using ih (f d.1 d.2.2.1)
    | finish => simpa only [last_view] using ih (f d.2.1 d.2.2.2)
    | left =>
      have h := fun b => oneView (next b) d right (by
        intro u h h₀ h₃
        have := (Finset.mem_erase.mp h).1
        cases u <;> simp_all)
      choose t a e using h
      simp only [e, left_view, right_view]
      exact adaptive_core (flipRow f d.1) (fun b => flipRow (t b) d.2.1) a
    | right =>
      have h := fun b => oneView (next b) d left (by
        intro u h h₀ h₃
        have := (Finset.mem_erase.mp h).1
        cases u <;> simp_all)
      choose t a e using h
      simp only [e, left_view, right_view]
      exact otherOrder (flipRow f d.2.1) (fun b => flipRow (t b) d.1) a

theorem adaptive_le {P : Rule} {S : Finset Site} {g : World → Key}
    (h : Local P S g) : score g ≤ 80 := by
  rw [score_eq]
  refine (Finset.sum_le_sum fun d _ => conditional_le h d).trans ?_
  simp [Grant, Fintype.card_prod]

private theorem decodeFixed {t : Site → Table} {S : Finset Site} {g : World → Key}
    (h : Local (fixed t) S g) (d : Grant) :
    ∃ a : Bool → Bool → Key, ∀ e, g (restore d e) =
      a (lbit (flipRow (t left) d.1) e) (rbit (flipRow (t right) d.2.1) e) := by
  induction h with
  | stop k => exact ⟨fun _ _ => k, fun _ => rfl⟩
  | ask s f _ hf g _ ih =>
    change f = t s at hf
    subst f
    choose a ha using ih
    cases s with
    | start => exact ⟨a (t start d.1 d.2.2.1), fun e => by simp only [first_view, ha]⟩
    | finish => exact ⟨a (t finish d.2.1 d.2.2.2), fun e => by simp only [last_view, ha]⟩
    | left => exact ⟨fun x y => a x x y, fun e => by simp only [left_view, ha]⟩
    | right => exact ⟨fun x y => a y x y, fun e => by simp only [right_view, ha]⟩

theorem fixed_le {t : Site → Table} {S : Finset Site} {g : World → Key}
    (h : Local (fixed t) S g) : score g ≤ 64 := by
  let f := t left
  let j := t right
  have a (d : Grant) : coreScore (fun e => g (restore d e)) ≤
      total (flipRow f d.1) (flipRow j d.2.1) := by
    obtain ⟨k,hk⟩ := decodeFixed h d
    simp only [hk]
    exact decode_le (flipRow f d.1) (fun _ => flipRow j d.2.1) k
  rw [score_eq]
  refine (Finset.sum_le_sum fun d _ => a d).trans ?_
  simp only [Grant, Fintype.sum_prod_type, Fintype.sum_bool]
  have he := (row_bounds f j).2.2.2
  unfold averageFour at he
  dsimp only at he
  omega

end IdealRefresh
