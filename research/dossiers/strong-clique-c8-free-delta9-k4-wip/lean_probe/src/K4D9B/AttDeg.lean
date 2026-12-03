module

public import K4D9B.Att

/-!
K4D9B.AttDeg — soundness of the `.deg v` attachment certificate (Neon L2 review, MINOR L2-m2; core Lean; native, Neon review
pending). `K4D10S.CS.deg` counts `w` with `has A v w` without excluding `w = v`; for a loopless `g ⊇ A` (as every bridge graph
coming from a `SimpleGraph` is) this count is at most the number of `g`-neighbours `w ≠ v`, so `attOK … (.deg v)` gives a vertex of
`g`-degree > 9 on `0..n`.
-/

@[expose] public section
namespace K4D9B
open K4D10S.CS

theorem filter_len_mono {l : List Nat} {p q : Nat → Bool} (h : ∀ a ∈ l, p a = true → q a = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    by_cases hp : p a = true
    · have hq := h a (by simp) hp
      simp only [List.filter_cons, hp, hq, if_true, List.length_cons]
      omega
    · by_cases hq : q a = true
      · simp only [List.filter_cons, hp, hq, if_true, List.length_cons]
        simp only [Bool.not_eq_true] at hp
        simp only [Bool.false_eq_true, if_false]
        omega
      · simp only [Bool.not_eq_true] at hp hq
        simp only [List.filter_cons, hp, hq, Bool.false_eq_true, if_false]
        omega

theorem deg_sound {n A v d : Nat} {g : Nat → Nat → Bool} (hn : n ≤ 16) (hI : Inv g A 0)
    (hloop : ∀ x, g x x = false) (hv : v < n) (h : d < deg n A v) :
    d < ((List.range n).filter (fun w => w != v && g v w)).length := by
  refine Nat.lt_of_lt_of_le h (filter_len_mono ?_)
  intro w hw hh
  have hw' : w < n := List.mem_range.1 hw
  have hg := (hI v w (by omega) (by omega)).1 hh
  have hne : w ≠ v := by
    rintro rfl
    rw [hloop] at hg
    exact Bool.false_ne_true hg
  simp [hne, hg]

/-- an `.deg v` attachment certificate yields a vertex `v ≤ n` with more than 9 `g`-neighbours `w ≠ v` in `0..n`, for every
loopless `g ⊇ child n P Nb` (n + 1 ≤ 16) -/
theorem attDeg_sound {n P v : Nat} {Nb : List Nat} {g : Nat → Nat → Bool} (hn : n + 1 ≤ 16)
    (hI : Inv g (child n P Nb) 0) (hloop : ∀ x, g x x = false) (h : attOK n P Nb (.deg v) = true) :
    v < n + 1 ∧ 9 < ((List.range (n + 1)).filter (fun w => w != v && g v w)).length := by
  simp only [attOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, deg_sound hn hI hloop h.1 h.2⟩

end K4D9B
end
