import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic

/-!
# Odd-modulus obstruction for three-terminal graph gadgets

Port of `research/erdos-gyarfas/modular-covers/terminal-residues/TerminalResidues.lean`
to the repository Lean 4.35 / Mathlib pin, together with the longest-path chorded-cycle
obstruction for finite simple graphs of minimum degree at least three.

The algebraic lemmas (`three_arcs`, `theta_same_arc`, `theta_distinct_arcs`) prove that
when multiplication by `2` is injective on a commutative ring `R` (in particular,
`R = ZMod m` for odd `m > 1`), the path-residue congruences force all arc residues to
vanish. The graph lemma (`exists_theta_cycles_of_minDegree_ge_three`) proves that every
finite simple graph of minimum degree at least three contains three simple cycles of
lengths `a + b`, `a + 1`, and `b + 1`, whose lengths cannot all vanish modulo any odd
`m > 1` (`exists_simple_cycle_not_dvd_of_minDegree_ge_three`).

The 2-fan Menger's theorem reduction from general 2-connected graphs with three
degree-2 terminals to one of the three configurations (cycle or theta) is not formalized
here.
-/

namespace EGTerminalResidues

section Algebra

variable {R : Type*} [CommRing R]

/-- Multiplication by `2` is injective in `ZMod m` for every odd `m`. -/
theorem two_mul_eq_zero_zmod {m : ℕ} (hm : Odd m) (x : ZMod m) (hx : 2 * x = 0) :
    x = 0 := by
  rcases hm with ⟨k, rfl⟩
  have h1 : (2 * k + 1 : ZMod (2 * k + 1)) = 0 := by
    exact_mod_cast ZMod.natCast_self (2 * k + 1)
  have h2 : (2 * k + 1 : ZMod (2 * k + 1)) * x = 0 := by rw [h1, zero_mul]
  have h3 : (2 * k + 1 : ZMod (2 * k + 1)) * x = k * (2 * x) + x := by ring
  rw [h3, hx, mul_zero, zero_add] at h2
  exact h2

/-- Three terminals on one cycle. Arc length and complementary arc length are
congruent at each pair. These equations force each residue to be zero when
multiplication by `2` is injective. -/
theorem three_arcs
    (a b c : R) (two : ∀ x : R, 2 * x = 0 → x = 0)
    (h1 : a = b + c) (h2 : b = a + c) (h3 : c = a + b) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  refine ⟨two a ?_, two b ?_, two c ?_⟩
  · linear_combination -h2 - h3
  · linear_combination -h1 - h3
  · linear_combination -h1 - h2

/-- Two terminals on the same branch of a theta, the third on another.
The circumferential parts are `p--s--t--q` of lengths `a, b, c`, and `q--p` of
length `d`; the extra parts are `p--u` of length `e` and `u--q` of length `f`. -/
theorem theta_same_arc
    (a b c d e f : R) (two : ∀ x : R, 2 * x = 0 → x = 0)
    (h1 : b = a + d + c) (h2 : b = a + e + f + c)
    (h3 : a + e = a + d + f) (h4 : b + c + f = b + c + d + e)
    (h5 : a + e = b + c + f) (h6 : c + f = b + a + e) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have nD : d = e + f := by linear_combination h2 - h1
  have e0 : e = 0 := two e (by linear_combination -h4 - nD)
  have f0 : f = 0 := two f (by linear_combination -h3 - nD)
  have d0 : d = 0 := by linear_combination nD + e0 + f0
  have c0 : c = 0 := two c (by linear_combination -h1 - h5 - d0 + e0 - f0)
  have a0 : a = 0 := two a (by linear_combination -h1 - h6 - d0 + f0 - e0)
  have b0 : b = 0 := by linear_combination h1 + a0 + d0 + c0
  exact ⟨a0, b0, c0, d0, e0, f0⟩

/-- One terminal on each branch of the theta. Matching pair-path residues force
the six half-branch residues to vanish. -/
theorem theta_distinct_arcs
    (a b c d e f : R) (two : ∀ x : R, 2 * x = 0 → x = 0)
    (h1 : a + c = b + d) (h2 : a + c = a + e + f + d) (h3 : b + d = b + e + f + c)
    (h4 : a + e = b + f) (h5 : a + e = a + c + d + f)
    (h6 : c + e = c + a + b + f) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have ef : e + f = 0 := two (e + f) (by linear_combination -h2 - h3)
  have cd : c = d := by linear_combination h2 + ef
  have ab : a = b := by linear_combination h1 - cd
  have ef' : e = f := by linear_combination h4 - ab
  have e0 : e = 0 := two e (by linear_combination ef + ef')
  have f0 : f = 0 := by linear_combination ef - e0
  have c0 : c = 0 := two c (by linear_combination -h5 + ef' + cd)
  have d0 : d = 0 := by linear_combination c0 - cd
  have a0 : a = 0 := two a (by linear_combination -h6 + ef' + ab)
  have b0 : b = 0 := by linear_combination a0 - ab
  exact ⟨a0, b0, c0, d0, e0, f0⟩

/-- If three cycle lengths `a + b`, `a + 1`, `b + 1` all vanish modulo odd `m > 1`,
contradiction; thus a theta graph with one branch of length `1` cannot have all
three simple cycle lengths divisible by any odd `m > 1`. -/
theorem theta_unit_branch_not_all_dvd {m : ℕ} (hm : Odd m) (hm1 : 1 < m) (a b : ℕ) :
    ¬ (m ∣ a + b ∧ m ∣ a + 1 ∧ m ∣ b + 1) := by
  intro ⟨h1, h2, h3⟩
  have h1' : ((a : ZMod m) + (b : ZMod m)) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a + b) m).2 h1
  have h2' : ((a : ZMod m) + 1) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (a + 1) m).2 h2
  have h3' : ((b : ZMod m) + 1) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (b + 1) m).2 h3
  have htwo : (2 : ZMod m) * (1 : ZMod m) = 0 := by
    linear_combination h2' + h3' - h1'
  have hzero : (1 : ZMod m) = 0 := two_mul_eq_zero_zmod hm 1 htwo
  have hm_eq : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).1 (by simpa using hzero)
  exact absurd (Nat.le_of_dvd Nat.zero_lt_one hm_eq) (by omega)

end Algebra

section GraphTheta

/-- A list of distinct vertices in a simple graph forming a simple path. -/
def IsSimplePath {V : Type*} (G : SimpleGraph V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj

/-- A cyclic sequence of `L ≥ 3` distinct vertices forming a simple cycle. -/
def HasSimpleCycleLen {V : Type*} (G : SimpleGraph V) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ f : Fin L → V, Function.Injective f ∧
    ∀ i : Fin L, G.Adj (f i) (f ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private theorem isSimplePath_extract_cycle {V : Type*} {G : SimpleGraph V}
    {p : List V} (hp : IsSimplePath G p) {a b : ℕ} (hab : a + 2 ≤ b) (hb : b < p.length)
    (hclose : G.Adj p[b] p[a]) :
    HasSimpleCycleLen G (b - a + 1) := by
  refine ⟨by omega, fun i => p[a + i.val]'(by omega), ?_, ?_⟩
  · intro i j hij
    have heq := (List.Nodup.getElem_inj_iff hp.1).1 hij
    exact Fin.ext (by omega)
  · intro i
    dsimp only
    by_cases hlast : i.val + 1 = b - a + 1
    · have hmod : (i.val + 1) % (b - a + 1) = 0 := by rw [hlast, Nat.mod_self]
      have ha : a + i.val = b := by omega
      simp only [hmod, add_zero]
      simpa only [ha] using hclose
    · have hlt : i.val + 1 < b - a + 1 := by omega
      have hmod : (i.val + 1) % (b - a + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      have hchain := List.isChain_iff_getElem.1 hp.2 (a + i.val) (by omega)
      have heq : a + (i.val + 1) = a + i.val + 1 := by omega
      simpa only [heq] using hchain

/-- Every nonempty finite simple graph of minimum degree at least `3` contains three
simple cycles of lengths `a + b`, `a + 1`, and `b + 1` (from a chorded cycle in
a longest simple path). -/
theorem exists_theta_cycles_of_minDegree_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : Nonempty V)
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧
      HasSimpleCycleLen G (a + b) ∧
      HasSimpleCycleLen G (a + 1) ∧
      HasSimpleCycleLen G (b + 1) := by
  classical
  let P : ℕ → Prop := fun n => ∃ p : List V, IsSimplePath G p ∧ p.length = n
  have h1 : P 1 := ⟨[Classical.choice hne], ⟨by simp, by simp⟩, rfl⟩
  have hbd : ∀ n, P n → n ≤ Fintype.card V := by
    rintro n ⟨p, hp, rfl⟩
    calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hp.1).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  let M := Nat.findGreatest P (Fintype.card V)
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hM_spec : P M := Nat.findGreatest_spec hcard_pos h1
  obtain ⟨p, hp, hplen⟩ := hM_spec
  have hM_max : ∀ q : List V, IsSimplePath G q → q.length ≤ M := by
    intro q hq
    exact Nat.le_findGreatest (hbd q.length ⟨q, hq, rfl⟩) ⟨q, hq, rfl⟩
  have hp_pos : 0 < p.length := by
    have h1M : 1 ≤ M := Nat.le_findGreatest hcard_pos h1
    omega
  let v := p[p.length - 1]'(by omega)
  have hnbr_mem : ∀ w : V, G.Adj v w → w ∈ p := by
    intro w hvw
    by_contra hnot
    have hnodup : (p ++ [w]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hp.1, List.nodup_singleton w, fun x hx y hy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact fun hxw => hnot (hxw ▸ hx)⟩
    have hchain : (p ++ [w]).IsChain G.Adj := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i + 1 < p.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact List.isChain_iff_getElem.1 hp.2 i hlt
      · have hi_eq : i = p.length - 1 := by omega
        rw [List.getElem_append_left (by omega)]
        have hi1 : p.length ≤ i + 1 := by omega
        rw [List.getElem_append_right hi1]
        have hidx : i + 1 - p.length = 0 := by omega
        simp only [hidx, List.getElem_singleton]
        simpa only [v, hi_eq] using hvw
    have hle := hM_max (p ++ [w]) ⟨hnodup, hchain⟩
    simp only [List.length_append, List.length_singleton] at hle
    omega
  let idxSet : Finset (Fin p.length) := Finset.univ.filter (fun i => G.Adj v p[i.val])
  have hcard_idx : 3 ≤ idxSet.card := by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ idxSet.image (fun i : Fin p.length => p[i.val]) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hmem := hnbr_mem w hw
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      exact Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩, rfl⟩
    calc 3 ≤ (Finset.univ.filter (G.Adj v)).card := hdeg v
      _ ≤ (idxSet.image (fun i : Fin p.length => p[i.val])).card := Finset.card_le_card hsub
      _ ≤ idxSet.card := Finset.card_image_le
  have hlt_last : ∀ i ∈ idxSet, i.val < p.length - 1 := by
    intro i hi
    simp only [idxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    by_contra hge
    have heq : i.val = p.length - 1 := by omega
    have hself : G.Adj v v := by simpa only [v, heq] using hi
    exact G.loopless.irrefl v hself
  have hne_idx : idxSet.Nonempty := Finset.card_pos.1 (by omega)
  let i₁ := idxSet.min' hne_idx
  have hi₁_mem : i₁ ∈ idxSet := Finset.min'_mem idxSet hne_idx
  let S₂ := idxSet.erase i₁
  have hS₂_card : 2 ≤ S₂.card := by
    rw [Finset.card_erase_of_mem hi₁_mem]
    omega
  have hne_S₂ : S₂.Nonempty := Finset.card_pos.1 (by omega)
  let i₂ := S₂.min' hne_S₂
  have hi₂_S₂ : i₂ ∈ S₂ := Finset.min'_mem S₂ hne_S₂
  have hi₂_mem : i₂ ∈ idxSet := Finset.mem_of_mem_erase hi₂_S₂
  let S₃ := S₂.erase i₂
  have hS₃_card : 1 ≤ S₃.card := by
    rw [Finset.card_erase_of_mem hi₂_S₂]
    omega
  have hne_S₃ : S₃.Nonempty := Finset.card_pos.1 (by omega)
  let i₃ := S₃.min' hne_S₃
  have hi₃_S₃ : i₃ ∈ S₃ := Finset.min'_mem S₃ hne_S₃
  have hi₃_S₂ : i₃ ∈ S₂ := Finset.mem_of_mem_erase hi₃_S₃
  have hi₃_mem : i₃ ∈ idxSet := Finset.mem_of_mem_erase hi₃_S₂
  have h12 : i₁.val < i₂.val := by
    have hle : i₁ ≤ i₂ := Finset.min'_le idxSet i₂ hi₂_mem
    have hne : i₂ ≠ i₁ := Finset.ne_of_mem_erase hi₂_S₂
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne.symm)
  have h23 : i₂.val < i₃.val := by
    have hle : i₂ ≤ i₃ := Finset.min'_le S₂ i₃ hi₃_S₂
    have hne : i₃ ≠ i₂ := Finset.ne_of_mem_erase hi₃_S₃
    exact lt_of_le_of_ne hle (Fin.val_ne_of_ne hne.symm)
  have h3last : i₃.val < p.length - 1 := hlt_last i₃ hi₃_mem
  have hadj1 : G.Adj p[p.length - 1] p[i₁.val] :=
    (Finset.mem_filter.1 hi₁_mem).2
  have hadj2 : G.Adj p[p.length - 1] p[i₂.val] :=
    (Finset.mem_filter.1 hi₂_mem).2
  refine ⟨i₂.val - i₁.val + 1, p.length - 1 - i₂.val, by omega, by omega, ?_, ?_, ?_⟩
  · have hlen : (i₂.val - i₁.val + 1) + (p.length - 1 - i₂.val) = p.length - 1 - i₁.val + 1 := by omega
    rw [hlen]
    exact isSimplePath_extract_cycle hp (a := i₁.val) (b := p.length - 1) (by omega) (by omega) hadj1
  · refine ⟨by omega, fun t =>
      if ht : t.val ≤ i₂.val - i₁.val then p[i₁.val + t.val]'(by omega) else p[p.length - 1]'(by omega),
      ?_, ?_⟩
    · intro x y hxy
      dsimp only at hxy
      by_cases hx : x.val ≤ i₂.val - i₁.val <;> by_cases hy : y.val ≤ i₂.val - i₁.val
      · simp only [hx, hy, dite_true] at hxy
        have heq := (List.Nodup.getElem_inj_iff hp.1).1 hxy
        exact Fin.ext (by omega)
      · simp only [hx, hy, dite_true, dite_false] at hxy
        have heq := (List.Nodup.getElem_inj_iff hp.1).1 hxy
        omega
      · simp only [hx, hy, dite_true, dite_false] at hxy
        have heq := (List.Nodup.getElem_inj_iff hp.1).1 hxy
        omega
      · exact Fin.ext (by omega)
    · intro t
      dsimp only
      by_cases ht1 : t.val < i₂.val - i₁.val
      · have hmod : (t.val + 1) % (i₂.val - i₁.val + 1 + 1) = t.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        split_ifs with h1 h2
        · simp only [hmod]
          have hchain := List.isChain_iff_getElem.1 hp.2 (i₁.val + t.val) (by omega)
          have heq : i₁.val + (t.val + 1) = i₁.val + t.val + 1 := by omega
          simpa only [heq] using hchain
        · omega
        · omega
        · omega
      · by_cases ht2 : t.val = i₂.val - i₁.val
        · have hmod : (t.val + 1) % (i₂.val - i₁.val + 1 + 1) = t.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          split_ifs with h1 h2
          · omega
          · have heq : i₁.val + t.val = i₂.val := by omega
            simpa only [heq] using G.symm.symm _ _ hadj2
          · omega
          · omega
        · have ht_eq : t.val = i₂.val - i₁.val + 1 := by omega
          have hmod : (t.val + 1) % (i₂.val - i₁.val + 1 + 1) = 0 := by
            have : t.val + 1 = i₂.val - i₁.val + 1 + 1 := by omega
            rw [this, Nat.mod_self]
          split_ifs with h1 h2
          · omega
          · omega
          · simp only [hmod, add_zero]
            exact hadj1
          · omega
  · exact isSimplePath_extract_cycle hp (a := i₂.val) (b := p.length - 1) (by omega) (by omega) hadj2

/-- No finite simple graph of minimum degree at least `3` has all its simple cycle
lengths divisible by an odd integer `m > 1`. -/
theorem exists_simple_cycle_not_dvd_of_minDegree_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : Nonempty V)
    (hdeg : ∀ v : V, 3 ≤ (Finset.univ.filter (G.Adj v)).card)
    {m : ℕ} (hm : Odd m) (hm1 : 1 < m) :
    ∃ L : ℕ, HasSimpleCycleLen G L ∧ ¬ m ∣ L := by
  obtain ⟨a, b, _, _, h1, h2, h3⟩ := exists_theta_cycles_of_minDegree_ge_three G hne hdeg
  by_contra hall
  push Not at hall
  exact theta_unit_branch_not_all_dvd hm hm1 a b ⟨hall _ h1, hall _ h2, hall _ h3⟩

end GraphTheta

end EGTerminalResidues
