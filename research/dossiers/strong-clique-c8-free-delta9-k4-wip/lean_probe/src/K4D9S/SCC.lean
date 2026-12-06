module

public import K4D10S.ChordSound

/-!
K4D9S.SCC — SCCyc(L) certificate trees with a soundness proof (core Lean, no Mathlib; native, Neon review pending).
Setting: a Bool graph `g` on 0…L−1 (L ≤ 16), symmetric, C8-free (`K4D10S.CS.C8free L g`), containing the cycle
0,1,…,L−1, and satisfying the strong-clique clauses `SCcl L g`: for cycle edges (i, i+1), (j, j+1) with four distinct ends,
one of the four cross pairs is an edge. `scc_of_chk`: a passing certificate excludes every such g.
Tree nodes: `forb c t` (an 8-path in the known edges forbids its closing pair), `split v w t1 t2`, `clash a b`
(a pair both known and forbidden), `empty i j` (every cross pair of the clause (i, j) is forbidden).
-/

@[expose] public section

namespace K4D9S.SCC
open K4D10S.CS

/-- the four ends of the cycle edges (i, i+1) and (j, j+1) are distinct -/
def dist4 (L i j : Nat) : Bool :=
  i != (i + 1) % L && i != j && i != (j + 1) % L && (i + 1) % L != j && (i + 1) % L != (j + 1) % L && j != (j + 1) % L

/-- strong-clique clauses on the cycle edges -/
def SCcl (L : Nat) (g : Nat → Nat → Bool) : Prop :=
  ∀ i j, i < L → j < L → dist4 L i j = true →
    g i j = true ∨ g i ((j + 1) % L) = true ∨ g ((i + 1) % L) j = true ∨ g ((i + 1) % L) ((j + 1) % L) = true

inductive T
  | forb (c : List Nat) (t : T)
  | split (v w : Nat) (t1 t2 : T)
  | clash (a b : Nat)
  | empty (i j : Nat)

def chk (L : Nat) : T → Nat → Nat → Bool
  | .forb c t, A, F => witOK L A c && chk L t A (add F (c.getD 0 0) (c.getD 1 0))
  | .split v w t1 t2, A, F => decide (v < L) && decide (w < L) && chk L t1 (add A v w) F && chk L t2 A (add F v w)
  | .clash a b, A, F => decide (a < L) && decide (b < L) && has A a b && has F a b
  | .empty i j, _, F => decide (i < L) && decide (j < L) && dist4 L i j && has F i j && has F i ((j + 1) % L) &&
      has F ((i + 1) % L) j && has F ((i + 1) % L) ((j + 1) % L)

theorem chk_sound (L : Nat) (hL : L ≤ 16) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hfree : C8free L g) (hsc : SCcl L g) : ∀ (t : T) (A F : Nat), Inv g A F → chk L t A F = true → False := by
  intro t
  induction t with
  | forb c t ih =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true] at h
    obtain ⟨hw, ht⟩ := h
    simp only [witOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.mem_range] at hw
    obtain ⟨⟨⟨hl, hnd⟩, hlt⟩, hpath⟩ := hw
    have hn0 : 0 < L := by
      have : c ≠ [] := by intro e; simp [e] at hl
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil c this
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hlt x hx)
    have hv : ∀ i, c.getD i 0 < 16 := fun i => Nat.lt_of_lt_of_le (getD_lt hlt hn0 i) hL
    have hne : g (c.getD 0 0) (c.getD 1 0) = false := by
      cases hg : g (c.getD 0 0) (c.getD 1 0) with
      | false => rfl
      | true =>
        exfalso
        refine hfree c hl hnd hlt ?_
        intro i hi
        match i, hi with
        | 0, _ => simpa using hg
        | k + 1, hk =>
          have := hpath k (by omega)
          exact (hI _ _ (hv _) (hv _)).1 this
    refine ih A _ ?_ ht
    intro x y hx hy
    refine ⟨(hI x y hx hy).1, ?_⟩
    intro hF
    rcases (has_add (hv 0) (hv 1) hx hy).1 hF with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hI x y hx hy).2 h
    · exact hne
    · rw [hsym]; exact hne
  | split v w t1 t2 ih1 ih2 =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hvn, hwn⟩, h1⟩, h2⟩ := h
    exact split_comb g hsym (by omega) (by omega) (fun hI' => ih1 _ _ hI' h1) (fun hI' => ih2 _ _ hI' h2) hI
  | clash a b =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hA⟩, hF⟩ := h
    have h1 := (hI a b (by omega) (by omega)).1 hA
    have h2 := (hI a b (by omega) (by omega)).2 hF
    rw [h1] at h2; exact absurd h2 (by decide)
  | empty i j =>
    intro A F hI h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hi, hj⟩, hd⟩, f1⟩, f2⟩, f3⟩, f4⟩ := h
    have hi1 : (i + 1) % L < 16 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hL
    have hj1 : (j + 1) % L < 16 := Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hL
    have g1 := (hI _ _ (by omega) (by omega)).2 f1
    have g2 := (hI _ _ (by omega) hj1).2 f2
    have g3 := (hI _ _ hi1 (by omega)).2 f3
    have g4 := (hI _ _ hi1 hj1).2 f4
    rcases hsc i j hi hj hd with e | e | e | e
    · rw [g1] at e; exact absurd e (by decide)
    · rw [g2] at e; exact absurd e (by decide)
    · rw [g3] at e; exact absurd e (by decide)
    · rw [g4] at e; exact absurd e (by decide)

/-- SCCyc, certificate form -/
theorem scc_of_chk (L : Nat) (hL : L ≤ 16) (t : T) (hchk : chk L t (cyc L) 0 = true)
    (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a) (hfree : C8free L g) (hsc : SCcl L g)
    (hc : ∀ i, i < L → g i ((i + 1) % L) = true) : False :=
  chk_sound L hL g hsym hfree hsc t (cyc L) 0 (cyc_inv g hsym L hL hc) hchk

end K4D9S.SCC

end
