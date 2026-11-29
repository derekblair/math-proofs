import WeightedEvenPath

namespace StrongCliqueWeighted

variable {V : Type*}

def Red (w : V → V → ℕ) (l : List V) : Prop :=
  l.IsChain (fun a b ↦ w a b = 2)

theorem red_weight (w : V → V → ℕ) : ∀ (l : List V), Red w l →
    pathWeight w l = 2 * (l.length - 1)
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: t, hr => by
      have h := List.isChain_cons_cons.mp hr
      have ht := red_weight w (b :: t) h.2
      rw [pathWeight_cons₂, h.1, ht]
      simp only [List.length_cons]
      omega

theorem weight_append_cons (w : V → V → ℕ) (a : V) (t : List V) :
    ∀ (p : List V) (hn : p ≠ []),
      pathWeight w (p ++ a :: t) =
        pathWeight w p + w (p.getLast hn) a + pathWeight w (a :: t)
  | [b], _ => by simp [pathWeight_cons₂]
  | b :: c :: l, hn => by
      have h := weight_append_cons w a t (c :: l) (by simp)
      simp only [List.cons_append, pathWeight_cons₂, List.getLast_cons_cons] at *
      rw [h]
      omega

theorem red_prefix_snoc {w : V → V → ℕ} {l : List V} {a : V}
    (h : Red w (l ++ [a])) : Red w l :=
  (List.isChain_append.mp h).1

theorem red_snoc {w : V → V → ℕ} {l : List V} {a : V}
    (hl : l ≠ []) (h : Red w l) (he : w (l.getLast hl) a = 2) :
    Red w (l ++ [a]) := by
  refine List.IsChain.append h (by simp) ?_
  simp [List.getLast?_eq_some_getLast hl, he]

/-- A doubled simple path can be extended to k vertices or to one whose
two endpoints have only light edges to every unused vertex. -/
theorem red_extend (w : V → V → ℕ) (hsym : ∀ x y, w x y = w y x)
    (hw : ∀ x y, w x y = 1 ∨ w x y = 2) (k : ℕ) :
    ∀ (d : ℕ) (a : V) (t : List V), (a :: t).Nodup → Red w (a :: t) →
      (a :: t).length + d = k →
      ∃ (b : V) (l : List V), (b :: l).Nodup ∧ Red w (b :: l) ∧
        (a :: t).length ≤ (b :: l).length ∧ (b :: l).length ≤ k ∧
        ((b :: l).length = k ∨
          ∀ x ∉ b :: l, w b x = 1 ∧ w ((b :: l).getLast (by simp)) x = 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a t hn hr hlen
    by_cases hd : d = 0
    · exact ⟨a, t, hn, hr, le_rfl, by omega, Or.inl (by omega)⟩
    · by_cases he : ∃ x ∉ a :: t,
          w a x = 2 ∨ w ((a :: t).getLast (by simp)) x = 2
      · obtain ⟨x, hx, he | he⟩ := he
        · have hN : (x :: a :: t).Nodup := List.nodup_cons.mpr ⟨hx, hn⟩
          have hR : Red w (x :: a :: t) :=
            List.isChain_cons_cons.mpr ⟨(hsym x a).trans he, hr⟩
          obtain ⟨b, l, hN', hR', hL, hU, hEnd⟩ :=
            ih (d-1) (by omega) x (a :: t) hN hR (by simp at *; omega)
          exact ⟨b, l, hN', hR', by simp at *; omega, hU, hEnd⟩
        · have hN : (a :: (t ++ [x])).Nodup := nodup_snoc hn hx
          have hR : Red w (a :: (t ++ [x])) := red_snoc (by simp) hr he
          obtain ⟨b, l, hN', hR', hL, hU, hEnd⟩ :=
            ih (d-1) (by omega) a (t ++ [x]) hN hR (by simp at *; omega)
          exact ⟨b, l, hN', hR', by simp at *; omega, hU, hEnd⟩
      · refine ⟨a, t, hn, hr, le_rfl, by omega, Or.inr ?_⟩
        intro x hx
        have hL : w a x ≠ 2 := fun hh ↦ he ⟨x, hx, Or.inl hh⟩
        have hR : w ((a :: t).getLast (by simp)) x ≠ 2 :=
          fun hh ↦ he ⟨x, hx, Or.inr hh⟩
        exact ⟨(hw a x).resolve_right hL, (hw _ x).resolve_right hR⟩

/-- The insertion location where weights from x to consecutive vertices differ,
or a proof that all its incident weights on the path are equal. -/
theorem adjacent_change_or_constant {A B : Type*} (f : A → B) (a : A) :
    ∀ l : List A, (∃ pre u v post, a :: l = pre ++ u :: v :: post ∧ f u ≠ f v) ∨
      (∀ x ∈ a :: l, f x = f a)
  | [] => by simp
  | b :: t => by
      by_cases hab : f a = f b
      · rcases adjacent_change_or_constant f b t with h | h
        · obtain ⟨p, u, v, s, hp, hne⟩ := h
          exact Or.inl ⟨a :: p, u, v, s, congrArg (a :: ·) hp, hne⟩
        · right
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · rfl
          · exact (h x hx).trans hab.symm
      · exact Or.inl ⟨[], a, b, t, rfl, hab⟩

#print axioms red_extend
#print axioms adjacent_change_or_constant

end StrongCliqueWeighted
