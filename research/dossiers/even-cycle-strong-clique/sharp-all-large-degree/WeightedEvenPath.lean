import Mathlib

namespace StrongCliqueWeighted

variable {V : Type*}

def pathWeight (w : V → V → ℕ) : List V → ℕ
  | a :: b :: tail => w a b + pathWeight w (b :: tail)
  | _ => 0

@[simp] theorem pathWeight_nil (w : V → V → ℕ) : pathWeight w [] = 0 := rfl
@[simp] theorem pathWeight_single (w : V → V → ℕ) (a : V) :
    pathWeight w [a] = 0 := rfl

theorem pathWeight_cons₂ (w : V → V → ℕ) (a b : V) (l : List V) :
    pathWeight w (a :: b :: l) = w a b + pathWeight w (b :: l) := rfl

theorem length_le_weight_succ (w : V → V → ℕ) (hw : ∀ a b, 1 ≤ w a b) :
    ∀ l, l.length ≤ pathWeight w l + 1
  | [] => by simp
  | [_] => by simp
  | a :: b :: tail => by
      have h := length_le_weight_succ w hw (b :: tail)
      have h1 := hw a b
      simp only [List.length_cons, pathWeight_cons₂] at *
      omega

theorem weight_snoc (w : V → V → ℕ) (z : V) :
    ∀ (l : List V) (hn : l ≠ []),
      pathWeight w (l ++ [z]) = pathWeight w l + w (l.getLast hn) z
  | [a], hn => by simp [pathWeight_cons₂]
  | a :: b :: tail, hn => by
      have h := weight_snoc w z (b :: tail) (by simp)
      simp only [List.cons_append, pathWeight_cons₂, List.getLast_cons_cons] at *
      rw [h]
      omega

theorem odd_has_light (w : V → V → ℕ) (hw : ∀ a b, w a b = 1 ∨ w a b = 2) :
    ∀ l, pathWeight w l % 2 = 1 →
      ∃ p a b t, l = p ++ a :: b :: t ∧ w a b = 1
  | [], h => by simp at h
  | [_], h => by simp at h
  | a :: b :: tail, h => by
      rcases hw a b with h1 | h2
      · exact ⟨[], a, b, tail, rfl, h1⟩
      · have h' : pathWeight w (b :: tail) % 2 = 1 := by
          rw [pathWeight_cons₂, h2] at h
          omega
        obtain ⟨p, x, y, t, he, hxy⟩ := odd_has_light w hw (b :: tail) h'
        exact ⟨a :: p, x, y, t, congrArg (a :: ·) he, hxy⟩

theorem nodup_snoc {l : List V} {z : V} (hn : l.Nodup) (hz : z ∉ l) :
    (l ++ [z]).Nodup := by
  refine List.nodup_append.mpr ⟨hn, by simp, ?_⟩
  intro a ha b hb heq
  have hb' : b = z := by simpa using hb
  exact hz (heq.trans hb' ▸ ha)

/-- For a finite pool with more than s vertices, there is a simple path
of any positive even weight s in a complete 1/2-weight system. The diagonal
weights are not used. -/
theorem exists_even_path (w : V → V → ℕ)
    (hw : ∀ a b, w a b = 1 ∨ w a b = 2)
    (s : ℕ) (hs : 0 < s) (heven : s % 2 = 0)
    (hfree : ∀ l : List V, l.length ≤ s → ∃ x, x ∉ l) :
    ∃ l : List V, l.Nodup ∧ pathWeight w l = s := by
  by_contra h
  push Not at h
  have hlo : ∀ a b, 1 ≤ w a b := by
    intro a b
    rcases hw a b with h1 | h2 <;> omega
  have htwo : ∀ (l : List V) (hne : l ≠ []) (z : V),
      l.Nodup → pathWeight w l = s - 1 → z ∉ l →
      w (l.getLast hne) z = 2 := by
    intro l hne z hn hW hz
    rcases hw (l.getLast hne) z with h1 | h2
    · have hd : (l ++ [z]).Nodup := nodup_snoc hn hz
      have hh := h (l ++ [z]) hd
      rw [weight_snoc w z l hne, hW, h1] at hh
      omega
    · exact h2
  have hex : ∃ l : List V, l.Nodup ∧ pathWeight w l = s - 1 := by
    have step : ∀ d (l : List V), l ≠ [] → l.Nodup →
        pathWeight w l + d = s → ∃ p : List V, p.Nodup ∧ pathWeight w p = s - 1 := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro l hne hn he
        by_cases h1 : d = 1
        · exact ⟨l, hn, by omega⟩
        · have hd : d ≠ 0 := by
            intro h0
            exact h l hn (by omega)
          have hb := length_le_weight_succ w hlo l
          obtain ⟨z, hz⟩ := hfree l (by omega)
          have hzd : (l ++ [z]).Nodup := nodup_snoc hn hz
          have hw1 := hlo (l.getLast hne) z
          have hw2 : w (l.getLast hne) z ≤ 2 := by
            rcases hw (l.getLast hne) z with h1 | h2 <;> omega
          apply ih (d - w (l.getLast hne) z) (by omega) (l ++ [z]) (by simp) hzd
          rw [weight_snoc w z l hne]
          omega
    obtain ⟨x, hx⟩ := hfree [] (by simp)
    apply step s [x] (by simp) (by simp)
    simp
  have exclude : ∀ (p : List V) (a b : V) (t : List V),
      (p ++ a :: b :: t).Nodup → pathWeight w (p ++ a :: b :: t) = s - 1 →
      w a b = 1 → False := by
    intro p
    induction p with
    | nil =>
      intro a b t hn hW h1
      simp only [List.nil_append] at hn hW
      have hl := length_le_weight_succ w hlo (a :: b :: t)
      obtain ⟨z, hz⟩ := hfree (a :: b :: t) (by omega)
      have he := htwo (a :: b :: t) (by simp) z hn hW hz
      have hd : ((b :: t) ++ [z]).Nodup := by
        have htail : (b :: t).Nodup := (List.nodup_cons.mp hn).2
        have hzn : z ∉ b :: t := fun hm => hz (by simp [hm])
        exact nodup_snoc htail hzn
      have bad := h ((b :: t) ++ [z]) hd
      rw [weight_snoc w z (b :: t) (by simp)] at bad
      rw [pathWeight_cons₂, h1] at hW
      rw [List.getLast_cons_cons] at he
      omega
    | cons c p ih =>
      intro a b t hn hW hab
      let tail := p ++ a :: b :: t
      have ht : tail ≠ [] := by simp [tail]
      have hn' : (c :: tail).Nodup := hn
      have hW' : pathWeight w (c :: tail) = s - 1 := hW
      have hl := length_le_weight_succ w hlo (c :: tail)
      obtain ⟨z, hz⟩ := hfree (c :: tail) (by omega)
      have he := htwo (c :: tail) (by simp) z hn' hW' hz
      have htN : tail.Nodup := (List.nodup_cons.mp hn').2
      have hzt : z ∉ tail := fun hm => hz (by simp [hm])
      have hzd : (tail ++ [z]).Nodup := nodup_snoc htN hzt
      rcases List.exists_cons_of_ne_nil ht with ⟨d, tail', htail⟩
      have hWtail : pathWeight w (tail ++ [z]) =
          pathWeight w (c :: tail) - w c d + 2 := by
        rw [weight_snoc w z tail ht]
        rw [List.getLast_cons ht] at he
        have hwEq : pathWeight w (c :: tail) = w c d + pathWeight w tail := by
          rw [htail, pathWeight_cons₂]
        omega
      rcases hw c d with h1 | h2
      · exact h (tail ++ [z]) hzd (by omega)
      · apply ih a b (t ++ [z])
        · simpa [tail, List.append_assoc] using hzd
        · have hwt : pathWeight w (tail ++ [z]) = s - 1 := by
            have hge : 2 ≤ pathWeight w (c :: tail) := by
              rw [htail, pathWeight_cons₂, h2]
              omega
            omega
          simpa [tail, List.append_assoc] using hwt
        · exact hab
  obtain ⟨p, hn, hp⟩ := hex
  obtain ⟨pre, a, b, t, rfl, hab⟩ := odd_has_light w hw p (by omega)
  exact exclude pre a b t hn hp hab

theorem unused_of_length_lt_card [Fintype V] (l : List V)
    (hl : l.length < Fintype.card V) : ∃ x, x ∉ l := by
  classical
  by_contra hn
  push Not at hn
  have hs : (Finset.univ : Finset V) ⊆ l.toFinset := by
    intro x _
    exact List.mem_toFinset.mpr (hn x)
  have hc := Finset.card_le_card hs
  rw [Finset.card_univ] at hc
  exact (not_le_of_gt hl) (hc.trans l.toFinset_card_le)

theorem exists_even_path_fintype [Fintype V] (w : V → V → ℕ)
    (hw : ∀ a b, w a b = 1 ∨ w a b = 2)
    (s : ℕ) (hs : 0 < s) (heven : s % 2 = 0) (hsV : s < Fintype.card V) :
    ∃ l : List V, l.Nodup ∧ pathWeight w l = s :=
  exists_even_path w hw s hs heven (fun l hl ↦ unused_of_length_lt_card l (hl.trans_lt hsV))

#print axioms exists_even_path
#print axioms exists_even_path_fintype

end StrongCliqueWeighted
