import MathProofs.PolyspacePoset.DescentBound

/-! A multiplier on elapsed time, with no multiplier on addresses.
This allows a polynomial length reduction to evaluate expensive
continuations without charging a separate heap for each visit. -/
namespace PolyspacePoset.Store
open Machine Serial

variable {n a b t u w : ℕ} {m r : Memory} {p q : Segment} {xs ys : List Bool} {x y : Word n}

def Scaled (m : Memory) (a w : ℕ) (p : Segment) (xs : List Bool) (t : ℕ) :=
  ∀ ⦃r b⦄, Agree a m r → a ≤ b → Returns r b xs (t*w) t (run (p b) r)

abbrev Costs (m : Memory) (a w : ℕ) (p : Segment) (x : Word n) := Scaled m a w p (bits x)

theorem Scaled.start (h : Scaled m a w p xs t) :
    Returns m a xs (t*w) t (run (p a) m) := h (Agree.refl a m) le_rfl

theorem Scaled.more (h : Scaled m a w p xs t) (k : t ≤ u) :
    Scaled m a w p xs u := fun {_ _} e f => (h e f).weaken (Nat.mul_le_mul_right w k) k

theorem Scaled.shift (h : Scaled m a w p xs t) (e : Agree a m r) (k : a ≤ b) :
    Scaled r b w p xs t := fun {_ _} g l => h (e.trans (g.less k)) (k.trans l)

theorem Builds.scale (h : Builds m a p xs t) (pos : 0 < w) :
    Scaled m a w p xs t := fun {_ _} e f => (h e f).weaken (Nat.le_mul_of_pos_right _ pos) le_rfl

theorem Gives.scale (h : Gives m a p x t) (pos : 0 < w) : Costs m a w p x t :=
  Builds.scale h pos

theorem Scaled.cat (h : Scaled m a w p xs t) (g : Scaled m a w q ys u) {k : ℕ}
    (len : xs.length = k) : Scaled m a w (Store.cat k p q) (xs++ys) (t+u) := by
  subst k
  intro r b e l
  have z := h e l
  have v := g (e.trans (z.pre.less l)) (l.trans (Nat.le_add_right b xs.length))
  have := z.size
  exact (z.pair v).weaken (Nat.add_mul ..).symm.le (by omega)

theorem Scaled.scope (h : Scaled m a w p xs t) (pos : 0 < w)
    {k d : ℕ} {q : ℕ → Segment} (len : ys.length = d) (fit : d ≤ k)
    (g : ∀ {r b}, Agree a m r → a ≤ b → Holds r b xs →
      Scaled r (b+k) w (q b) ys u) :
    Scaled m a w (fun b => Store.scope k d p (q b) b) ys (t+k+u+d) := by
  subst d
  intro r b e f
  have v := h e f
  have y := g (e.trans (v.pre.less f)) f v.out
  have bound := Nat.le_mul_of_pos_right ys.length pos
  exact (v.next (y.start.pull (b := b) (k := k) fit)).weaken
    (by simp only [Nat.add_mul]; omega) (by omega)

theorem combine_scaled (pos : 0 < w) (mul : Bool) (h : Costs m a w p x t)
    (g : Costs m a w q y u) :
    Costs m a w (combine mul n p q) (if mul then x*y else x+y) (t+u+overhead n) := by
  have z := Scaled.cat h g (bits_length x)
  have e := z.scope pos (q := operation mul n) (k := digits n+digits n)
    (ys := bits (if mul then x*y else x+y)) (u := opFee n) (bits_length _) (by omega)
    (fun _ _ hold => (operation_ok mul hold).scale pos)
  exact e.more (by unfold overhead; omega)

theorem total_scaled {α : Type} (pos : 0 < w) (l : List α) {f : α → Segment} {g : α → Line n}
    (h : ∀ i ∈ l, Costs m a w (f i) (g i).out t) :
    Costs m a w (sumWords n f l) (total l g).out (sumBudget n t l.length) := by
  induction l with
  | nil => exact ((zero_ok n).scale pos).more (by simp [sumBudget])
  | cons i l ih =>
    have z := combine_scaled pos false (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    have e : (total (i::l) g).out = (g i).out + (total l g).out := addBits_out ..
    rw [sumWords,e,List.length_cons]
    exact z.more (by unfold sumBudget; rw [Nat.succ_mul l.length]; omega)

theorem select_scaled {f : Formula} {k : ℕ} (pos : 0 < w) (h : Bus a k f)
    (g : Costs m a w (if f.eval m then p else q) x t) :
    Costs m a w (selectCode f p q) x (k+1+t) := by
  intro r b e l
  have d := dispatch_ok (m := r) (f := f) (x := p b) (y := q b) (s := k+1+t)
    (t := t*w) (xs := bits x) (show Bus b k f from ⟨h.1.trans l,h.2⟩) le_rfl (by omega)
    (fun s h' => by
      rw [← f.agrees e h.1]
      have y := g (e.trans (h'.less l)) l
      cases hh : f.eval m <;> rw [hh] at y <;> exact y.weaken le_rfl (by omega))
  have := Nat.le_mul_of_pos_right (k+1) pos
  exact d.weaken (by rw [Nat.add_mul]; omega) le_rfl

end PolyspacePoset.Store
