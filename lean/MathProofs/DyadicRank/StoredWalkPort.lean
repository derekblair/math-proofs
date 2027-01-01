import MathProofs.DyadicRank.StoredWalkAssign

/-! The two constant slots and every odd word below the first record
have a scalar value independent of the chosen pin. Marking a site is
equivalent to marking just its address. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

def scalar (w : Site p n → Int) (j : Nat) := (load (fun a => (w a, 0)) j).1
def port (i : Site p n) := addr i.1 i.2

theorem port_fit (i : Site p n) : input (base p n) (port i) := addr_fit _ _

theorem port_inj {i k : Site p n} (h : port i = port k) : i = k := by
  obtain ⟨h₁,h₂⟩ := (addr_eq _ _ _ _).mp h
  exact Prod.ext h₁ h₂

theorem input_cases {j : Nat} (h : input (base p n) j) :
    j = 1 ∨ j = 3 ∨ ∃ i : Site p n, j = port i := by
  unfold input base at h
  by_cases h₀ : j < 5
  · omega
  right
  right
  let k := (j-5)/2
  have hk : k < (p+2)*n := by unfold k; omega
  have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hk
  have hi := (Nat.div_lt_iff_lt_mul hn).mpr hk
  refine ⟨(⟨k/n, hi⟩, ⟨k%n, Nat.mod_lt _ hn⟩), ?_⟩
  change j = 5 + 2 * (k/n * n + k%n)
  rw [Nat.div_add_mod' k n]
  unfold k
  omega

theorem load_mark (w : Site p n → Int) (i : Site p n) {j : Nat}
    (hj : input (base p n) j) :
    load (Jet.mark w i) j = (scalar w j, if j = port i then scalar w j else 0) := by
  have hi : 5 ≤ port i := Nat.le_add_right _ _
  rcases input_cases hj with rfl | rfl | ⟨k,rfl⟩
  · rw [ite_eq_right (by omega)]
    rfl
  · rw [ite_eq_right (by omega)]
    rfl
  · have he : port k = port i ↔ k = i := ⟨port_inj, congrArg port⟩
    simp only [he]
    unfold scalar port
    rw [load_site, load_site]
    rfl

end DyadicRank.StoredWalk
