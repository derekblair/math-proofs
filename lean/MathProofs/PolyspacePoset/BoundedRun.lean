import MathProofs.PolyspacePoset.WritePacket

/-! Composition of bounded simulations. A state predicate
restricts the inputs offered to any remaining external operation.
Space is checked at both ends of every transition. -/
namespace PolyspacePoset.Store.Physical
open Machine Serial

structure System (σ : Type) where
  step : σ → σ
  size : σ → ℕ
  legal : σ → Prop

variable {σ τ : Type} {s : System σ} {w a b k : ℕ} {x y z : σ}

def Flight (s : System σ) (w a : ℕ) (x y : σ) :=
  ∃ i ≤ a, s.step^[i] x = y ∧ (∀ j ≤ i, s.size (s.step^[j] x) ≤ w) ∧
    ∀ j < i, s.legal (s.step^[j] x)

theorem Flight.more (h : Flight s w a x y) (g : a ≤ b) : Flight s w b x y := by
  obtain ⟨i,t,d⟩ := h
  exact ⟨i,t.trans g,d⟩

theorem Flight.done (g : s.size x ≤ w) : Flight s w a x x := by
  refine ⟨0,Nat.zero_le _,rfl,?_,by intro j hj; omega⟩
  intro j hj
  rw [Nat.eq_zero_of_le_zero hj]
  exact g

theorem Flight.one (g : s.size x ≤ w) (p : s.legal x) (e : s.step x = y)
    (h : s.size y ≤ w) : Flight s w 1 x y := by
  refine ⟨1,le_rfl,e,?_,?_⟩
  · rintro (_|j) hj
    · exact g
    rw [show j = 0 by omega,Function.iterate_succ_apply,e]
    exact h
  · intro j hj
    rw [show j = 0 by omega]
    exact p

theorem Flight.trans (h : Flight s w a x y) (g : Flight s w b y z) :
    Flight s w (a+b) x z := by
  obtain ⟨i,t,rfl,c,d⟩ := h
  obtain ⟨u,v,rfl,e,f⟩ := g
  refine ⟨u+i,by omega,Function.iterate_add_apply ..,?_,?_⟩
  · intro j hj
    by_cases l : j ≤ i
    · exact c j l
    rw [← Nat.sub_add_cancel (show i ≤ j by omega),Function.iterate_add_apply]
    exact e _ (by omega)
  · intro j hj
    by_cases l : j < i
    · exact d j l
    rw [← Nat.sub_add_cancel (show i ≤ j by omega),Function.iterate_add_apply]
    exact f _ (by omega)

theorem Flight.lift {r : System τ} {l : ℕ} (h : Flight s w a x y) (embed : σ → τ)
    (size : ∀ q, s.size q ≤ w → r.size (embed q) ≤ l)
    (step : ∀ q, s.size q ≤ w → s.legal q → s.size (s.step q) ≤ w →
      Flight r l k (embed q) (embed (s.step q))) :
    Flight r l (a*k) (embed x) (embed y) := by
  obtain ⟨i,t,rfl,c,d⟩ := h
  suffices u : Flight r l (i*k) (embed x) (embed (s.step^[i] x)) from
    u.more (Nat.mul_le_mul_right _ t)
  clear t
  induction i with
  | zero => exact Flight.done (size _ (c 0 le_rfl))
  | succ i ih =>
    have z := ih (fun j hj => c j (by omega)) (fun j hj => d j (by omega))
    have y := c (i+1) le_rfl
    rw [Function.iterate_succ_apply'] at y
    rw [Nat.succ_mul,Function.iterate_succ_apply']
    exact z.trans (step _ (c _ (Nat.le_succ i)) (d _ (Nat.lt_succ_self i)) y)

end PolyspacePoset.Store.Physical
