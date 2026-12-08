import Haar319CycleBridge

namespace Haar319.GraphBridge
variable {S : Type} (step : S → Fin 3 → S)

def nextFin {n : Nat} (pos : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ pos⟩

theorem nextFin_inj {n : Nat} (pos : 0 < n) (a b : Fin n)
    (eq : nextFin pos a = nextFin pos b) : a = b := by
  have e := congrArg Fin.val eq
  change (a.val+1)%n = (b.val+1)%n at e
  by_cases ha : a.val+1 = n <;> by_cases hb : b.val+1 = n
  · apply Fin.ext; omega
  · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (show b.val+1 < n by omega)] at e
    omega
  · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (show a.val+1 < n by omega)] at e
    omega
  · rw [Nat.mod_eq_of_lt (show a.val+1 < n by omega),
        Nat.mod_eq_of_lt (show b.val+1 < n by omega)] at e
    apply Fin.ext
    omega

theorem cycle_even (side : S → Bool)
    (toggle : ∀ u i, side (step u i) = !(side u))
    {n : Nat} (pos : 0 < n) (v : Fin n → S)
    (edge : ∀ i, ∃ c, step (v i) c = v (nextFin pos i)) : n % 2 = 0 := by
  let f : Nat → S := fun j => v ⟨j % n, Nat.mod_lt _ pos⟩
  have ends : f n = f 0 := by simp [f]
  have sides (j : Nat) (h : j ≤ n) :
      side (f j) = if j % 2 = 0 then side (f 0) else !(side (f 0)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have lj : j < n := by omega
      obtain ⟨c,hc⟩ := edge ⟨j,lj⟩
      have hstep : step (f j) c = f (j+1) := by
        simpa only [f, nextFin, Nat.mod_eq_of_lt lj] using hc
      rw [← hstep, toggle, ih (by omega)]
      by_cases hm : j % 2 = 0
      · have hv : (j+1)%2 ≠ 0 := by omega
        simp [hm,hv]
      · have hv : (j+1)%2 = 0 := by omega
        simp [hm,hv]
  have hn := sides n (by omega)
  rw [ends] at hn
  by_cases he : n % 2 = 0
  · exact he
  · rw [ite_eq_right he] at hn
    cases hs : side (f 0) <;> simp [hs] at hn

/-- No indexed simple cycle of length 4 through 2h in a bipartite port graph,
provided all side-zero vertices can be taken to the checked root. -/
theorem no_short_bipartite_cycle
    (inv : ∀ (u : S) (i : Fin 3), step (step u i) i = u)
    (side : S → Bool) (toggle : ∀ u i, side (step u i) = !(side u))
    (start : S) (height n : Nat) (ge : 4 ≤ n) (le : n ≤ 2*height)
    (normalize : ∀ u, side u = false →
      ∃ f : S → S, (∀ z i, f (step z i) = step (f z) i) ∧ f u = start)
    (uniq : ∀ A B : List (Fin 3), A.length = height → B.length = height →
      Haar319.nonbacktracking A = true → Haar319.nonbacktracking B = true →
      A.foldl step start = B.foldl step start → A = B)
    (v : Fin n → S) (simple : ∀ a b, v a = v b → a = b)
    (edge : ∀ i, ∃ c, step (v i) c = v (nextFin (by omega) i)) : False := by
  have even := cycle_even step side toggle (by omega) v edge
  obtain ⟨k, rfl⟩ : ∃ k, n = 2*k := ⟨n/2, by omega⟩
  have pos : 0 < 2*k := by omega
  let z : Fin (2*k) := ⟨0,pos⟩
  cases h : side (v z) with
  | false =>
    obtain ⟨f,cf,root⟩ := normalize (v z) h
    exact no_short_even_cycle step inv start height k (by omega) (by omega)
      uniq v simple edge f cf root
  | true =>
    let w : Fin (2*k) → S := fun i => v (nextFin pos i)
    have h0 : side (w z) = false := by
      obtain ⟨c,hc⟩ := edge z
      change step (v z) c = w z at hc
      rw [← hc,toggle,h]
      rfl
    obtain ⟨f,cf,root⟩ := normalize (w z) h0
    have wi (a b : Fin (2*k)) (e : w a = w b) : a = b :=
      nextFin_inj pos _ _ (simple _ _ e)
    have we (i : Fin (2*k)) : ∃ c, step (w i) c = w (nextFin pos i) :=
      edge (nextFin pos i)
    exact no_short_even_cycle step inv start height k (by omega) (by omega)
      uniq w wi we f cf root

#print axioms cycle_even
#print axioms no_short_bipartite_cycle
end Haar319.GraphBridge
