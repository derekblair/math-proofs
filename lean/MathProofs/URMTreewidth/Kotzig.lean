import MathProofs.URMTreewidth.Basic
import Mathlib.Logic.Relation

/-!
# Kotzig's Bridge Theorem

Proves Kotzig's theorem (1959) unconditionally: every nonempty finite simple graph `G[S]`
having a unique perfect matching `M` contains a matched edge `e ∈ M` that is a bridge
of `G[S]` (`kotzig_bridge`).

The proof proceeds by strong induction on `|S|` via a longest `M`-alternating path
`(x₀, y₀, ..., x_k, y_k)`. If `y_k` has no neighbor outside `{x_k}`, then `s(x_k, y_k)` is
already a bridge. Otherwise its only possible neighbors in `S` are earlier odd vertices
`y_j` (`j < k`), forming an odd blossom cycle `C = {y_j, x_{j+1}, y_{j+1}, ..., y_k}`.
Contracting `C` to `y_j` preserves unique perfect matchings
(via `oddCycle_erase_perfectMatching`), and uniqueness rules out any edge from `x_j` to
`C \ {y_j}`, so any matched bridge of the contracted graph lifts back to a matched bridge
of `G[S]`.
-/

namespace URMTreewidth

open Finset Relation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The step relation of `G[S] - e`. -/
def SubStep (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) (a b : V) : Prop :=
  a ∈ S ∧ b ∈ S ∧ G.Adj a b ∧ s(a, b) ≠ e

/-- An edge `e = s(u, v)` is a bridge of `G[S]` if `u, v ∈ S`, `G.Adj u v`, and `u` and `v`
are disconnected in `G[S] - e`. -/
def IsBridgeIn (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ ¬ ReflTransGen (SubStep G S e) u v

omit [Fintype V] [DecidableEq V] in
private theorem subStep_symm {G : SimpleGraph V} {S : Finset V} {e : Sym2 V} {a b : V}
    (h : ReflTransGen (SubStep G S e) a b) : ReflTransGen (SubStep G S e) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact (ReflTransGen.single
      ⟨hstep.2.1, hstep.1, hstep.2.2.1.symm, by rw [Sym2.eq_swap]; exact hstep.2.2.2⟩).trans ih

omit [Fintype V] [DecidableEq V] in
theorem isBridgeIn_pair {G : SimpleGraph V} {S : Finset V} {u v : V} :
    IsBridgeIn G S s(u, v) ↔
      u ∈ S ∧ v ∈ S ∧ G.Adj u v ∧ ¬ ReflTransGen (SubStep G S s(u, v)) u v := by
  constructor
  · rintro ⟨a, b, heq, ha, hb, hadj, hnr⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hadj, hnr⟩
    · exact ⟨hb, ha, hadj.symm, fun hr => hnr (subStep_symm hr)⟩
  · rintro ⟨hu, hv, hadj, hnr⟩
    exact ⟨u, v, rfl, hu, hv, hadj, hnr⟩

private theorem mod_eq_of_lt_add {n k a b : ℕ} (ha1 : k + 1 ≤ a) (ha2 : a ≤ k + n - 1)
    (hb1 : k + 1 ≤ b) (hb2 : b ≤ k + n - 1) (hm : a % n = b % n) : a = b := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  rcases lt_trichotomy (a / n) (b / n) with h | h | h
  · have : n * (a / n + 1) ≤ n * (b / n) := Nat.mul_le_mul_left n h
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  · rw [← ha, ← hb, h, hm]
  · have : n * (b / n + 1) ≤ n * (a / n) := Nat.mul_le_mul_left n h
    rw [Nat.mul_add, Nat.mul_one] at this; omega

/-- Deleting any vertex `f k` from a simple odd cycle leaves a vertex set with a perfect matching
in `G`. -/
theorem oddCycle_erase_perfectMatching {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m)
    (f : Fin (2 * m + 1) → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin (2 * m + 1),
      G.Adj (f i) (f ⟨(i.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩))
    (k : Fin (2 * m + 1)) :
    ∃ Mw : Finset (Sym2 V),
      IsPerfectMatchingOn G ((Finset.univ.image f).erase (f k)) Mw := by
  let idx : ℕ → Fin (2 * m + 1) := fun r => ⟨r % (2 * m + 1), Nat.mod_lt _ (by omega)⟩
  let eOf : Fin m → Sym2 V :=
    fun j => s(f (idx (k.val + 1 + 2 * j.val)), f (idx (k.val + 2 + 2 * j.val)))
  let Mw : Finset (Sym2 V) := Finset.univ.image eOf
  have hmod_succ (r : ℕ) : (idx r).val + 1 ≡ r + 1 [MOD (2 * m + 1)] := by
    change (r % (2 * m + 1) + 1) % (2 * m + 1) = (r + 1) % (2 * m + 1)
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hidx_succ (r : ℕ) :
      (⟨((idx r).val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
        idx (r + 1) := by
    ext; exact hmod_succ r
  have hmemG : ∀ e ∈ Mw, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨j, -, rfl⟩ := mem_image.1 he
    rw [SimpleGraph.mem_edgeSet]
    have h1 := hadj (idx (k.val + 1 + 2 * j.val))
    rw [hidx_succ] at h1
    simpa only [show k.val + 1 + 2 * j.val + 1 = k.val + 2 + 2 * j.val by omega] using h1
  have hdisj : ∀ e₁ ∈ Mw, ∀ e₂ ∈ Mw, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂ := by
    intro e₁ h₁ e₂ h₂ hne v hv₁ hv₂
    obtain ⟨j₁, -, rfl⟩ := mem_image.1 h₁
    obtain ⟨j₂, -, rfl⟩ := mem_image.1 h₂
    have hjne : j₁ ≠ j₂ := fun h => hne (h ▸ rfl)
    have hmatch (a b : ℕ) (ha1 : k.val + 1 ≤ a) (ha2 : a ≤ k.val + 2 * m)
        (hb1 : k.val + 1 ≤ b) (hb2 : b ≤ k.val + 2 * m)
        (heq : f (idx a) = f (idx b)) : a = b := by
      have hi : idx a = idx b := hinj heq
      have hmod : a % (2 * m + 1) = b % (2 * m + 1) := congrArg Fin.val hi
      exact mod_eq_of_lt_add (n := 2 * m + 1) ha1 (by omega) hb1 (by omega) hmod
    rcases Sym2.mem_iff.1 hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.1 hv₂ with h | h
    · have := hmatch _ _ (by omega) (by omega) (by omega) (by omega) h
      exact hjne (Fin.ext (by omega))
    · have := hmatch _ _ (by omega) (by omega) (by omega) (by omega) h
      omega
    · have := hmatch _ _ (by omega) (by omega) (by omega) (by omega) h
      omega
    · have := hmatch _ _ (by omega) (by omega) (by omega) (by omega) h
      exact hjne (Fin.ext (by omega))
  refine ⟨Mw, ⟨hmemG, hdisj⟩, ?_⟩
  ext v
  simp only [mem_satVerts, Mw, mem_erase, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨j, rfl⟩, hve⟩
    have hne_k (r : ℕ) (hr1 : k.val + 1 ≤ r) (hr2 : r ≤ k.val + 2 * m) :
        f (idx r) ≠ f k := fun h => by
      have hi : idx r = k := hinj h
      have hmod : r % (2 * m + 1) = k.val % (2 * m + 1) := by
        rw [Nat.mod_eq_of_lt k.isLt]; exact congrArg Fin.val hi
      have h1 : (r - k.val) % (2 * m + 1) = 0 := by
        have hr' : r = k.val + (r - k.val) := by omega
        have := congrArg (fun t => (t + (2 * m + 1 - k.val)) % (2 * m + 1)) hmod
        rw [hr'] at this
        have ha : (k.val + (r - k.val)) % (2 * m + 1) =
            (k.val + (r - k.val)) % (2 * m + 1) := rfl
        have hL : ((k.val + (r - k.val)) % (2 * m + 1) + (2 * m + 1 - k.val)) % (2 * m + 1) =
            (r - k.val) % (2 * m + 1) := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [show k.val + (r - k.val) + (2 * m + 1 - k.val) =
              (r - k.val) + 1 * (2 * m + 1) by omega, Nat.add_mul_mod_self_right]
        have hR : (k.val % (2 * m + 1) + (2 * m + 1 - k.val)) % (2 * m + 1) = 0 := by
          rw [Nat.mod_eq_of_lt k.isLt, show k.val + (2 * m + 1 - k.val) = 2 * m + 1 by omega,
            Nat.mod_self]
        rw [hL, hR] at this; exact this
      rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    rcases Sym2.mem_iff.1 hve with rfl | rfl
    · exact ⟨hne_k _ (by omega) (by omega), _, rfl⟩
    · exact ⟨hne_k _ (by omega) (by omega), _, rfl⟩
  · rintro ⟨hne, i, rfl⟩
    have hik : i.val ≠ k.val := fun h => hne (congrArg f (Fin.ext h))
    set d := if k.val < i.val then i.val - k.val else i.val + (2 * m + 1) - k.val
    have hd1 : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hd2 : d ≤ 2 * m := by dsimp only [d]; split_ifs <;> omega
    have hidx_d : idx (k.val + d) = i := by
      ext; dsimp only [idx, d]
      split_ifs
      · rw [show k.val + (i.val - k.val) = i.val by omega, Nat.mod_eq_of_lt i.isLt]
      · rw [show k.val + (i.val + (2 * m + 1) - k.val) = i.val + 1 * (2 * m + 1) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
    by_cases hodd : d % 2 = 1
    · refine ⟨eOf ⟨(d - 1) / 2, by omega⟩, ⟨⟨(d - 1) / 2, by omega⟩, rfl⟩, ?_⟩
      apply Sym2.mem_iff.2; left
      rw [show k.val + 1 + 2 * ((d - 1) / 2) = k.val + d by omega, hidx_d]
    · refine ⟨eOf ⟨(d - 2) / 2, by omega⟩, ⟨⟨(d - 2) / 2, by omega⟩, rfl⟩, ?_⟩
      apply Sym2.mem_iff.2; right
      rw [show k.val + 2 + 2 * ((d - 2) / 2) = k.val + d by omega, hidx_d]

/-- A simple `M`-alternating path `(x₀, y₀, x₁, y₁, ..., x_k, y_k)` of `k + 1` matched pairs. -/
private structure AltPath (G : SimpleGraph V) (M : Finset (Sym2 V)) (k : ℕ) where
  x : Fin (k + 1) → V
  y : Fin (k + 1) → V
  matched : ∀ i, s(x i, y i) ∈ M
  link : ∀ i : Fin k, G.Adj (y i.castSucc) (x i.succ)
  injX : Function.Injective x
  injY : Function.Injective y
  disjXY : ∀ i j, x i ≠ y j

omit [Fintype V] in
private theorem AltPath.length_le {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (_hM : IsMatching G M) {k : ℕ} (P : AltPath G M k) : k + 1 ≤ M.card := by
  have hinj : Function.Injective (fun i : Fin (k + 1) => s(P.x i, P.y i)) := fun i j hij => by
    rcases Sym2.eq_iff.1 hij with ⟨h, _⟩ | ⟨h, _⟩
    · exact P.injX h
    · exact absurd h (P.disjXY i j)
  have hsub : (Finset.univ.image (fun i : Fin (k + 1) => s(P.x i, P.y i))) ⊆ M :=
    image_subset_iff.2 fun i _ => P.matched i
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_fin] at hcard
  exact hcard

private def AltPath.snoc {G : SimpleGraph V} {M : Finset (Sym2 V)} {k : ℕ}
    (P : AltPath G M k) {z z' : V} (hadj : G.Adj (P.y (Fin.last k)) z)
    (hzz' : s(z, z') ∈ M) (hne : z ≠ z')
    (hzx : ∀ i, P.x i ≠ z) (hzy : ∀ i, P.y i ≠ z)
    (hz'x : ∀ i, P.x i ≠ z') (hz'y : ∀ i, P.y i ≠ z') : AltPath G M (k + 1) where
  x := Fin.snoc P.x z
  y := Fin.snoc P.y z'
  matched i := by
    refine Fin.lastCases ?_ ?_ i
    · simpa using hzz'
    · intro j; simpa using P.matched j
  link i := by
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]; exact hadj
    · intro j; rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact P.link j
  injX i j := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij.symm (hzx j')
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd hij (hzx i')
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (P.injX hij)
  injY i j := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' hij => ?_) j
      rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact absurd hij.symm (hz'y j')
    · refine Fin.lastCases (fun hij => ?_) (fun j' hij => ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact absurd hij (hz'y i')
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (P.injY hij)
  disjXY i j := by
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.snoc_last, Fin.snoc_last]; exact hne
      · rw [Fin.snoc_last, Fin.snoc_castSucc]; exact (hzy j').symm
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hz'x i'
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact P.disjXY i' j'

/-- If `y_k` is adjacent to `x_j` (`j < k`), swapping along the even alternating cycle yields a
second perfect matching, contradicting uniqueness. -/
private theorem AltPath.not_adj_x {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}
    (hpm : IsPerfectMatchingOn G S M) (huniq : ∀ N, IsPerfectMatchingOn G S N → N = M)
    {k : ℕ} (P : AltPath G M k) {j : Fin (k + 1)} (hjk : j.val < k)
    (hadj : G.Adj (P.y (Fin.last k)) (P.x j)) : False := by
  let oldE : Finset (Sym2 V) :=
    (Finset.univ.filter fun i : Fin (k + 1) => j ≤ i).image fun i => s(P.x i, P.y i)
  let links : Finset (Sym2 V) :=
    (Finset.univ.filter fun i : Fin k => j.val ≤ i.val).image fun i => s(P.y i.castSucc, P.x i.succ)
  let newE : Finset (Sym2 V) := insert s(P.y (Fin.last k), P.x j) links
  have hold_sub : oldE ⊆ M := image_subset_iff.2 fun i _ => P.matched i
  have hnew_edge : ∀ e ∈ newE, e ∈ G.edgeSet := by
    intro e he
    rcases mem_insert.1 he with rfl | hl
    · exact G.mem_edgeSet.2 hadj
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hl
      exact G.mem_edgeSet.2 (P.link i)
  have hnew_disj : ∀ e₁ ∈ newE, ∀ e₂ ∈ newE, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂ := by
    intro e₁ h₁ e₂ h₂ hne v hv₁ hv₂
    have hcase (e : Sym2 V) (he : e ∈ newE) (hve : v ∈ e) :
        (e = s(P.y (Fin.last k), P.x j) ∧ (v = P.y (Fin.last k) ∨ v = P.x j)) ∨
        ∃ i : Fin k, j.val ≤ i.val ∧ e = s(P.y i.castSucc, P.x i.succ) ∧
          (v = P.y i.castSucc ∨ v = P.x i.succ) := by
      rcases mem_insert.1 he with rfl | hl
      · exact Or.inl ⟨rfl, Sym2.mem_iff.1 hve⟩
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hl
        exact Or.inr ⟨i, (mem_filter.1 hi).2, rfl, Sym2.mem_iff.1 hve⟩
    rcases hcase e₁ h₁ hv₁ with ⟨rfl, hv1⟩ | ⟨i₁, hi₁, rfl, hv1⟩ <;>
      rcases hcase e₂ h₂ hv₂ with ⟨rfl, hv2⟩ | ⟨i₂, hi₂, rfl, hv2⟩
    · exact hne rfl
    · rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have := congrArg Fin.val (P.injY h); simp at this; omega
      · exact P.disjXY _ _ h.symm
      · exact P.disjXY _ _ h
      · have := congrArg Fin.val (P.injX h); simp at this; omega
    · rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have := congrArg Fin.val (P.injY h); simp at this; omega
      · exact P.disjXY _ _ h.symm
      · exact P.disjXY _ _ h
      · have := congrArg Fin.val (P.injX h); simp at this; omega
    · rcases hv1 with rfl | rfl <;> rcases hv2 with h | h
      · have : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val (P.injY h); simp at this; exact this)
        subst this; exact hne rfl
      · exact P.disjXY _ _ h.symm
      · exact P.disjXY _ _ h
      · have : i₁ = i₂ := Fin.ext (by have := congrArg Fin.val (P.injX h); simp at this; omega)
        subst this; exact hne rfl
  have hsat_eq : satVerts newE = satVerts oldE := by
    ext v
    simp only [mem_satVerts, newE, oldE, links, mem_insert, mem_image, mem_filter, mem_univ,
      true_and]
    constructor
    · rintro ⟨e, rfl | ⟨i, hi, rfl⟩, hve⟩
      · rcases Sym2.mem_iff.1 hve with rfl | rfl
        · exact ⟨s(P.x (Fin.last k), P.y (Fin.last k)),
            ⟨Fin.last k, show j.val ≤ (Fin.last k).val by simp; omega, rfl⟩, by simp⟩
        · exact ⟨s(P.x j, P.y j), ⟨j, le_rfl, rfl⟩, by simp⟩
      · rcases Sym2.mem_iff.1 hve with rfl | rfl
        · exact ⟨s(P.x i.castSucc, P.y i.castSucc), ⟨i.castSucc, hi, rfl⟩, by simp⟩
        · exact ⟨s(P.x i.succ, P.y i.succ),
            ⟨i.succ, show j.val ≤ i.val + 1 by omega, rfl⟩, by simp⟩
    · rintro ⟨e, ⟨i, hi, rfl⟩, hve⟩
      rcases Sym2.mem_iff.1 hve with rfl | rfl
      · by_cases hij : i = j
        · subst hij; exact ⟨s(P.y (Fin.last k), P.x i), Or.inl rfl, by simp⟩
        · have hgt : j.val < i.val := lt_of_le_of_ne hi fun h => hij (Fin.ext h.symm)
          let i' : Fin k := ⟨i.val - 1, by omega⟩
          refine ⟨s(P.y i'.castSucc, P.x i'.succ), Or.inr ⟨i', by simp [i']; omega, rfl⟩, ?_⟩
          have : i'.succ = i := Fin.ext (by simp [i']; omega)
          rw [this]; simp
      · by_cases hik : i = Fin.last k
        · subst hik; exact ⟨s(P.y (Fin.last k), P.x j), Or.inl rfl, by simp⟩
        · have hlt : i.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
            fun h => hik (Fin.ext h)
          let i' : Fin k := ⟨i.val, hlt⟩
          refine ⟨s(P.y i'.castSucc, P.x i'.succ), Or.inr ⟨i', hi, rfl⟩, ?_⟩
          have : i'.castSucc = i := Fin.ext rfl
          rw [this]; simp
  have hdisj_nm : Disjoint (satVerts newE) (satVerts (M \ oldE)) := by
    rw [hsat_eq]; exact hpm.1.disjoint_satVerts_sdiff hold_sub
  have hN : IsPerfectMatchingOn G S (newE ∪ (M \ oldE)) := by
    refine ⟨IsMatching.union ⟨hnew_edge, hnew_disj⟩ (hpm.1.subset sdiff_subset) hdisj_nm, ?_⟩
    rw [satVerts_union, hsat_eq, ← satVerts_union, union_sdiff_of_subset hold_sub, hpm.2]
  have hNM : newE ∪ (M \ oldE) = M := huniq _ hN
  have hmem0 : s(P.y (Fin.last k), P.x j) ∈ M :=
    (Finset.ext_iff.1 hNM _).1 (mem_union_left _ (mem_insert_self _ _))
  have hmem : s(P.x j, P.y (Fin.last k)) ∈ M := by rwa [Sym2.eq_swap] at hmem0
  have heq := hpm.1.partner_unique (P.matched j) hmem
  have hval := congrArg Fin.val (P.injY heq)
  simp at hval; omega

/-- **Kotzig's Bridge Theorem (1959)**: every nonempty finite simple graph `G[S]` with a unique
perfect matching `M` contains a matched edge `e ∈ M` that is a bridge of `G[S]`. -/
theorem kotzig_bridge {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}
    (hpm : IsPerfectMatchingOn G S M) (huniq : ∀ N, IsPerfectMatchingOn G S N → N = M)
    (hne : S.Nonempty) : ∃ e ∈ M, IsBridgeIn G S e := by
  classical
  suffices h : ∀ n : ℕ, ∀ (G : SimpleGraph V) (S : Finset V) (M : Finset (Sym2 V)),
      S.card = n → IsPerfectMatchingOn G S M →
      (∀ N, IsPerfectMatchingOn G S N → N = M) → S.Nonempty →
      ∃ e ∈ M, IsBridgeIn G S e from h S.card G S M rfl hpm huniq hne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G S M hcard hpm huniq hne
    -- Every `M`-alternating path has length `k + 1 ≤ M.card`, and length `1` exists.
    have hex0 : Nonempty (AltPath G M 0) := by
      obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨u₀, hu₀, hne₀⟩ := hpm.1.exists_partner (hpm.2.symm ▸ hv₀)
      exact ⟨{
        x := fun _ => v₀
        y := fun _ => u₀
        matched := fun _ => hu₀
        link := fun i => Fin.elim0 i
        injX := fun i j _ => Fin.ext (by omega)
        injY := fun i j _ => Fin.ext (by omega)
        disjXY := fun _ _ => hne₀.symm
      }⟩
    have hbd : ∀ k, Nonempty (AltPath G M k) → k ≤ M.card := fun k ⟨P⟩ => by
      have := P.length_le hpm.1; omega
    let K : Finset ℕ := (Finset.range (M.card + 1)).filter fun k => Nonempty (AltPath G M k)
    have hKne : K.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.zero_lt_succ _), hex0⟩⟩
    let k := K.max' hKne
    have hk_mem : k ∈ K := max'_mem K hKne
    obtain ⟨P⟩ := (mem_filter.1 hk_mem).2
    have hmax : ∀ k', Nonempty (AltPath G M k') → k' ≤ k := fun k' h' =>
      le_max' K k' (mem_filter.2 ⟨mem_range.2 (by have := hbd k' h'; omega), h'⟩)
    set xL := P.x (Fin.last k)
    set yL := P.y (Fin.last k)
    have hxLS : xL ∈ S := hpm.2 ▸ mem_satVerts.2 ⟨s(xL, yL), P.matched (Fin.last k), by simp⟩
    have hyLS : yL ∈ S := hpm.2 ▸ mem_satVerts.2 ⟨s(xL, yL), P.matched (Fin.last k), by simp⟩
    -- Case 1: `yL` has no neighbor in `S` other than `xL` → `s(xL, yL)` is a bridge.
    by_cases hnbr : ∃ z ∈ S, G.Adj yL z ∧ z ≠ xL
    swap
    · push Not at hnbr
      refine ⟨s(xL, yL), P.matched (Fin.last k), isBridgeIn_pair.2
        ⟨hxLS, hyLS, hpm.1.adj (P.matched (Fin.last k)), fun hr => ?_⟩⟩
      have hstay : ∀ a, ReflTransGen (SubStep G S s(xL, yL)) yL a → a = yL := fun a ha => by
        induction ha with
        | refl => rfl
        | tail _ hstep ih' =>
          subst ih'
          have hzx := hnbr _ hstep.2.1 hstep.2.2.1
          subst hzx
          exact absurd (Sym2.eq_swap (a := yL) (b := xL)) hstep.2.2.2
      have hsym : ReflTransGen (SubStep G S s(xL, yL)) yL xL := subStep_symm hr
      exact hpm.1.ne_of_mem (P.matched (Fin.last k)) (hstay xL hsym)
    -- Case 2: `yL` has a neighbor `z ∈ S \ {xL}`.
    obtain ⟨z, hzS, hadj_z, hzxL⟩ := hnbr
    -- Subcase 2a: `z` is not on `P` → extend `P` to length `k + 1`, contradicting maximality.
    by_cases hzon : (∃ i, P.x i = z) ∨ (∃ i, P.y i = z)
    swap
    · push Not at hzon
      obtain ⟨hzx, hzy⟩ := hzon
      obtain ⟨z', hzz', hne'⟩ := hpm.1.exists_partner (hpm.2.symm ▸ hzS)
      have hz'x : ∀ i, P.x i ≠ z' := fun i h => by
        subst h
        have heq := hpm.1.partner_unique (P.matched i) (Sym2.eq_swap ▸ hzz')
        exact hzy i heq
      have hz'y : ∀ i, P.y i ≠ z' := fun i h => by
        subst h
        have heq := hpm.1.partner_unique (Sym2.eq_swap ▸ P.matched i) (Sym2.eq_swap ▸ hzz')
        exact hzx i heq
      have hle := hmax (k + 1) ⟨P.snoc hadj_z hzz' hne'.symm hzx hzy hz'x hz'y⟩
      omega
    -- Subcase 2b: `z = P.x j` → alternating cycle swap contradicts uniqueness.
    rcases hzon with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hjk : j.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h =>
        hzxL (congrArg P.x (Fin.ext h))
      exact (P.not_adj_x hpm huniq hjk hadj_z).elim
    -- Subcase 2c: `z = P.y j` (`j < k`) → blossom contraction on `C = {y_j, x_{j+1}, ..., y_k}`.
    have hjk : j.val < k := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h => by
      have hjeq : j = Fin.last k := Fin.ext (by rw [Fin.val_last]; exact h)
      rw [hjeq] at hadj_z; exact G.irrefl hadj_z
    let m : ℕ := k - j.val
    have hm1 : 1 ≤ m := by omega
    let cyc : Fin (2 * m + 1) → V := fun t =>
      if t.val = 0 then P.y j
      else if t.val % 2 = 1 then P.x ⟨j.val + 1 + (t.val - 1) / 2, by omega⟩
      else P.y ⟨j.val + 1 + (t.val - 2) / 2, by omega⟩
    have hcyc0 : cyc ⟨0, by omega⟩ = P.y j := by simp [cyc]
    have hcyc_odd (r : ℕ) (hr : r < m) :
        cyc ⟨2 * r + 1, by omega⟩ = P.x ⟨j.val + 1 + r, by omega⟩ := by
      simp only [cyc, Nat.succ_ne_zero, ↓reduceIte, show (2 * r + 1) % 2 = 1 by omega,
        show (2 * r + 1 - 1) / 2 = r by omega]
    have hcyc_even (r : ℕ) (hr : r < m) :
        cyc ⟨2 * r + 2, by omega⟩ = P.y ⟨j.val + 1 + r, by omega⟩ := by
      simp only [cyc, Nat.succ_ne_zero, ↓reduceIte, show (2 * r + 2) % 2 ≠ 1 by omega,
        show (2 * r + 2 - 2) / 2 = r by omega]
    have hcyc_inj : Function.Injective cyc := fun a b hab => by
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [cyc, ha0, hb0, ↓reduceIte] at hab
        split_ifs at hab
        · exact absurd hab.symm (P.disjXY _ _)
        · have := congrArg Fin.val (P.injY hab); simp at this; omega
      · simp only [cyc, ha0, hb0, ↓reduceIte] at hab
        split_ifs at hab
        · exact absurd hab (P.disjXY _ _)
        · have := congrArg Fin.val (P.injY hab); simp at this; omega
      · simp only [cyc, ha0, hb0, ↓reduceIte] at hab
        split_ifs at hab with h1 h2 h2
        · have := congrArg Fin.val (P.injX hab); simp at this; exact Fin.ext (by omega)
        · exact absurd hab (P.disjXY _ _)
        · exact absurd hab.symm (P.disjXY _ _)
        · have := congrArg Fin.val (P.injY hab); simp at this; exact Fin.ext (by omega)
    have hcyc_adj : ∀ t : Fin (2 * m + 1),
        G.Adj (cyc t) (cyc ⟨(t.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩) := fun t => by
      have htlt := t.isLt
      by_cases ht0 : t.val = 0
      · have h1 : (t.val + 1) % (2 * m + 1) = 1 := by rw [ht0, Nat.mod_eq_of_lt (by omega)]
        have ht' : t = ⟨0, by omega⟩ := Fin.ext ht0
        have hn' : (⟨(t.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
            ⟨2 * 0 + 1, by omega⟩ := Fin.ext h1
        rw [hn', ht', hcyc0, hcyc_odd 0 hm1]
        exact P.link ⟨j.val, hjk⟩
      · by_cases hlast : t.val = 2 * m
        · have h1 : (t.val + 1) % (2 * m + 1) = 0 := by rw [hlast, Nat.mod_self]
          have ht' : t = ⟨2 * (m - 1) + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hn' : (⟨(t.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
              ⟨0, by omega⟩ := Fin.ext h1
          have hct : cyc t = P.y ⟨j.val + 1 + (m - 1), by omega⟩ :=
            (congrArg cyc ht').trans (hcyc_even (m - 1) (by omega))
          rw [hn', hcyc0, hct]
          have heq : (⟨j.val + 1 + (m - 1), by omega⟩ : Fin (k + 1)) = Fin.last k :=
            Fin.ext (by simp [m]; omega)
          rw [heq]; exact hadj_z
        · have hmod : (t.val + 1) % (2 * m + 1) = t.val + 1 := Nat.mod_eq_of_lt (by omega)
          by_cases hodd : t.val % 2 = 1
          · set r := (t.val - 1) / 2
            have ht' : t = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hn' : (⟨(t.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
                ⟨2 * r + 2, by omega⟩ := Fin.ext (by dsimp only; rw [hmod]; omega)
            have hct : cyc t = P.x ⟨j.val + 1 + r, by omega⟩ :=
              (congrArg cyc ht').trans (hcyc_odd r (by omega))
            rw [hn', hct, hcyc_even r (by omega)]
            exact hpm.1.adj (P.matched ⟨j.val + 1 + r, by omega⟩)
          · set r := (t.val - 2) / 2
            have ht' : t = ⟨2 * r + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
            have hn' : (⟨(t.val + 1) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m + 1)) =
                ⟨2 * (r + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; rw [hmod]; omega)
            have hct : cyc t = P.y ⟨j.val + 1 + r, by omega⟩ :=
              (congrArg cyc ht').trans (hcyc_even r (by omega))
            rw [hn', hct, hcyc_odd (r + 1) (by omega)]
            have hlink := P.link ⟨j.val + 1 + r, by omega⟩
            simpa only [Fin.castSucc_mk, Fin.succ_mk,
              show j.val + 1 + r + 1 = j.val + 1 + (r + 1) by omega] using hlink
    let C : Finset V := Finset.univ.image cyc
    let y₀ : V := P.y j
    let x₀ : V := P.x j
    have hy₀C : y₀ ∈ C := mem_image.2 ⟨⟨0, by omega⟩, mem_univ _, hcyc0⟩
    have hCsub : C ⊆ S := by
      intro v hv
      obtain ⟨t, -, rfl⟩ := mem_image.1 hv
      rw [← hpm.2, mem_satVerts]
      simp only [cyc]
      split_ifs with h0 h1
      · exact ⟨s(P.x j, P.y j), P.matched j, by simp⟩
      · exact ⟨s(P.x ⟨j.val + 1 + (t.val - 1) / 2, by have := t.isLt; omega⟩,
            P.y ⟨j.val + 1 + (t.val - 1) / 2, by have := t.isLt; omega⟩),
          P.matched _, Sym2.mem_mk_left _ _⟩
      · exact ⟨s(P.x ⟨j.val + 1 + (t.val - 2) / 2, by have := t.isLt; omega⟩,
            P.y ⟨j.val + 1 + (t.val - 2) / 2, by have := t.isLt; omega⟩),
          P.matched _, Sym2.mem_mk_right _ _⟩
    have hx₀nC : x₀ ∉ C := by
      intro hx
      obtain ⟨t, -, ht⟩ := mem_image.1 hx
      simp only [cyc] at ht
      split_ifs at ht
      · exact P.disjXY j j ht.symm
      · have := congrArg Fin.val (P.injX ht); simp at this; omega
      · exact P.disjXY j _ ht.symm
    let MC : Finset (Sym2 V) :=
      (Finset.univ.filter fun i : Fin (k + 1) => j < i).image fun i => s(P.x i, P.y i)
    have hMCsub : MC ⊆ M := image_subset_iff.2 fun i _ => P.matched i
    have hsatMC : satVerts MC = C.erase y₀ := by
      ext v
      simp only [mem_satVerts, MC, C, mem_erase, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨e, ⟨i, hi, rfl⟩, hve⟩
        rcases Sym2.mem_iff.1 hve with rfl | rfl
        · refine ⟨P.disjXY i j, ⟨2 * (i.val - j.val - 1) + 1, by omega⟩, ?_⟩
          rw [hcyc_odd (i.val - j.val - 1) (by omega)]
          exact congrArg P.x (Fin.ext (by simp; omega))
        · refine ⟨fun h => by have := congrArg Fin.val (P.injY h); omega,
            ⟨2 * (i.val - j.val - 1) + 2, by omega⟩, ?_⟩
          rw [hcyc_even (i.val - j.val - 1) (by omega)]
          exact congrArg P.y (Fin.ext (by simp; omega))
      · rintro ⟨hne0, t, rfl⟩
        have htlt := t.isLt
        have ht0 : t.val ≠ 0 := fun h => hne0 (by rw [show t = ⟨0, by omega⟩ from Fin.ext h, hcyc0])
        by_cases hodd : t.val % 2 = 1
        · set r := (t.val - 1) / 2
          have ht' : t = ⟨2 * r + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hct : cyc t = P.x ⟨j.val + 1 + r, by omega⟩ :=
            (congrArg cyc ht').trans (hcyc_odd r (by omega))
          rw [hct]
          exact ⟨s(P.x ⟨j.val + 1 + r, by omega⟩, P.y ⟨j.val + 1 + r, by omega⟩),
            ⟨⟨j.val + 1 + r, by omega⟩, show j.val < j.val + 1 + r by omega, rfl⟩, by simp⟩
        · set r := (t.val - 2) / 2
          have ht' : t = ⟨2 * r + 2, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hct : cyc t = P.y ⟨j.val + 1 + r, by omega⟩ :=
            (congrArg cyc ht').trans (hcyc_even r (by omega))
          rw [hct]
          exact ⟨s(P.x ⟨j.val + 1 + r, by omega⟩, P.y ⟨j.val + 1 + r, by omega⟩),
            ⟨⟨j.val + 1 + r, by omega⟩, show j.val < j.val + 1 + r by omega, rfl⟩, by simp⟩
    -- Step 5: no edge from `x₀` to `C \ {y₀}`!
    have hno_x₀_C : ∀ w ∈ C, w ≠ y₀ → ¬ G.Adj x₀ w := fun w hwC hwy hadj_xw => by
      obtain ⟨t, -, rfl⟩ := mem_image.1 hwC
      obtain ⟨Mw, hMw⟩ := oddCycle_erase_perfectMatching hm1 cyc hcyc_inj hcyc_adj t
      let MC' := insert s(x₀, y₀) MC
      have hMC'_sub : MC' ⊆ M := insert_subset (P.matched j) hMCsub
      have hsatMC' : satVerts MC' = insert x₀ C := by
        rw [satVerts_insert_pair, hsatMC, insert_erase hy₀C]
      have hx₀_nMw : x₀ ∉ satVerts Mw := by
        rw [hMw.2]; exact fun h => hx₀nC (mem_of_mem_erase h)
      have hw_nMw : cyc t ∉ satVerts Mw := by rw [hMw.2]; exact notMem_erase _ _
      have hN1_match : IsMatching G (insert s(x₀, cyc t) Mw) := by
        refine ⟨fun e he => (mem_insert.1 he).elim (fun h => h ▸ G.mem_edgeSet.2 hadj_xw)
            (hMw.1.1 e), fun e₁ h₁ e₂ h₂ hne v hv₁ hv₂ => ?_⟩
        rcases mem_insert.1 h₁ with rfl | h1 <;> rcases mem_insert.1 h₂ with rfl | h2
        · exact hne rfl
        · rcases Sym2.mem_iff.1 hv₁ with rfl | rfl
          · exact hx₀_nMw (mem_satVerts.2 ⟨e₂, h2, hv₂⟩)
          · exact hw_nMw (mem_satVerts.2 ⟨e₂, h2, hv₂⟩)
        · rcases Sym2.mem_iff.1 hv₂ with rfl | rfl
          · exact hx₀_nMw (mem_satVerts.2 ⟨e₁, h1, hv₁⟩)
          · exact hw_nMw (mem_satVerts.2 ⟨e₁, h1, hv₁⟩)
        · exact hMw.1.2 e₁ h1 e₂ h2 hne v hv₁ hv₂
      have hsatN1 : satVerts (insert s(x₀, cyc t) Mw) = satVerts MC' := by
        rw [satVerts_insert_pair, hMw.2, insert_erase (mem_image.2 ⟨t, mem_univ _, rfl⟩), hsatMC']
      have hdisjN : Disjoint (satVerts (insert s(x₀, cyc t) Mw)) (satVerts (M \ MC')) := by
        rw [hsatN1]; exact hpm.1.disjoint_satVerts_sdiff hMC'_sub
      have hNfull : IsPerfectMatchingOn G S ((insert s(x₀, cyc t) Mw) ∪ (M \ MC')) := by
        refine ⟨hN1_match.union (hpm.1.subset sdiff_subset) hdisjN, ?_⟩
        rw [satVerts_union, hsatN1, ← satVerts_union, union_sdiff_of_subset hMC'_sub, hpm.2]
      have heq := huniq _ hNfull
      have hmem : s(x₀, cyc t) ∈ M := heq ▸ mem_union_left _ (mem_insert_self _ _)
      exact hwy (hpm.1.partner_unique hmem (P.matched j))
    -- Step 6: Contract `C` to `y₀` on `S' = insert y₀ (S \ C)`.
    let S' : Finset V := insert y₀ (S \ C)
    let M' : Finset (Sym2 V) := M \ MC
    let G' : SimpleGraph V := {
      Adj := fun a b => a ≠ b ∧
        ((a = y₀ ∧ ∃ w ∈ C, G.Adj w b) ∨
         (b = y₀ ∧ ∃ w ∈ C, G.Adj a w) ∨
         (a ≠ y₀ ∧ b ≠ y₀ ∧ G.Adj a b))
      symm := ⟨fun a b ⟨hne, h⟩ => ⟨hne.symm, by
        rcases h with ⟨rfl, w, hw, hadj⟩ | ⟨rfl, w, hw, hadj⟩ | ⟨ha, hb, hadj⟩
        · exact Or.inr (Or.inl ⟨rfl, w, hw, hadj.symm⟩)
        · exact Or.inl ⟨rfl, w, hw, hadj.symm⟩
        · exact Or.inr (Or.inr ⟨hb, ha, hadj.symm⟩)⟩⟩
      loopless := ⟨fun a ⟨h, _⟩ => h rfl⟩
    }
    have hsatM' : satVerts M' = S' := by
      have h1 : satVerts MC ∪ satVerts M' = S := by
        rw [← satVerts_union, union_sdiff_of_subset hMCsub, hpm.2]
      have hdisj := hpm.1.disjoint_satVerts_sdiff hMCsub
      ext v
      simp only [S', mem_insert, mem_sdiff]
      constructor
      · intro hv
        by_cases hvy : v = y₀
        · exact Or.inl hvy
        · refine Or.inr ⟨h1 ▸ mem_union_right _ hv, fun hvC => ?_⟩
          exact Finset.disjoint_left.1 hdisj (hsatMC.symm ▸ mem_erase.2 ⟨hvy, hvC⟩) hv
      · rintro (rfl | ⟨hvS, hvnC⟩)
        · exact mem_satVerts.2 ⟨s(x₀, y₀), mem_sdiff.2 ⟨P.matched j, fun h => by
            obtain ⟨i, hi, heq⟩ := mem_image.1 h
            have hi' : j.val < i.val := (mem_filter.1 hi).2
            rcases Sym2.eq_iff.1 heq with ⟨hx, _⟩ | ⟨hx, _⟩
            · have := congrArg Fin.val (P.injX hx); omega
            · exact P.disjXY _ _ hx⟩, by simp⟩
        · have hvU : v ∈ satVerts MC ∪ satVerts M' := h1.symm ▸ hvS
          rcases mem_union.1 hvU with h | h
          · exact absurd (mem_of_mem_erase (hsatMC ▸ h)) hvnC
          · exact h
    have hM'_pm : IsPerfectMatchingOn G' S' M' := by
      refine ⟨⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ =>
        hpm.1.2 e₁ (sdiff_subset h₁) e₂ (sdiff_subset h₂)⟩, hsatM'⟩
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeSet]
        have hadj := hpm.1.adj (sdiff_subset he)
        refine ⟨G.ne_of_adj hadj, ?_⟩
        by_cases ha : a = y₀
        · exact Or.inl ⟨ha, y₀, hy₀C, ha ▸ hadj⟩
        · by_cases hb : b = y₀
          · exact Or.inr (Or.inl ⟨hb, y₀, hy₀C, hb ▸ hadj⟩)
          · exact Or.inr (Or.inr ⟨ha, hb, hadj⟩)
    -- Uniqueness of `M'` on `(G', S')`!
    have hM'_uniq : ∀ N', IsPerfectMatchingOn G' S' N' → N' = M' := fun N' hN' => by
      have hy₀S' : y₀ ∈ satVerts N' := hN'.2.symm ▸ mem_insert_self _ _
      obtain ⟨a, haN', hay₀⟩ := hN'.1.exists_partner hy₀S'
      have haS' : a ∈ S' := hN'.2 ▸ mem_satVerts.2 ⟨s(y₀, a), haN', by simp⟩
      have hanC : a ∉ C := by
        rcases mem_insert.1 haS' with h | h
        · exact absurd h hay₀
        · exact (mem_sdiff.1 h).2
      have hadj' : G'.Adj y₀ a := hN'.1.adj haN'
      obtain ⟨w, hwC, hwa⟩ : ∃ w ∈ C, G.Adj w a := by
        rcases hadj'.2 with ⟨_, w, hw, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact ⟨w, hw, h⟩
        · exact absurd h hay₀
        · exact absurd rfl h
      obtain ⟨t, -, rfl⟩ := mem_image.1 hwC
      obtain ⟨Mw, hMw⟩ := oddCycle_erase_perfectMatching hm1 cyc hcyc_inj hcyc_adj t
      let N'₀ := N'.erase s(y₀, a)
      have hsatN'₀ : satVerts N'₀ = (S \ C).erase a := by
        rw [hN'.1.satVerts_erase haN', hN'.2]
        ext v; simp only [S', mem_erase, mem_insert, mem_sdiff]
        constructor
        · rintro ⟨hva, hvy, rfl | ⟨hvS, hvnC⟩⟩
          · exact absurd rfl hvy
          · exact ⟨hva, hvS, hvnC⟩
        · rintro ⟨hva, hvS, hvnC⟩
          exact ⟨hva, fun h => hvnC (h ▸ hy₀C), Or.inr ⟨hvS, hvnC⟩⟩
      have hN'₀_G : IsMatching G N'₀ := by
        refine ⟨fun e he => ?_, fun e₁ h₁ e₂ h₂ =>
          hN'.1.2 e₁ (erase_subset _ _ h₁) e₂ (erase_subset _ _ h₂)⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hu' : u ∈ satVerts N'₀ := mem_satVerts.2 ⟨s(u, v), he, by simp⟩
          have hv' : v ∈ satVerts N'₀ := mem_satVerts.2 ⟨s(u, v), he, by simp⟩
          rw [hsatN'₀] at hu' hv'
          have huy : u ≠ y₀ := fun h => (mem_sdiff.1 (mem_of_mem_erase hu')).2 (h ▸ hy₀C)
          have hvy : v ≠ y₀ := fun h => (mem_sdiff.1 (mem_of_mem_erase hv')).2 (h ▸ hy₀C)
          rcases (hN'.1.adj (erase_subset _ _ he)).2 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩
          · exact absurd h huy
          · exact absurd h hvy
          · exact G.mem_edgeSet.2 h
      have ha_nMw : a ∉ satVerts Mw := fun h => hanC (mem_of_mem_erase (hMw.2 ▸ h))
      have hw_nMw : cyc t ∉ satVerts Mw := by rw [hMw.2]; exact notMem_erase _ _
      have hN1_G : IsMatching G (insert s(a, cyc t) Mw) := by
        refine ⟨fun e he => (mem_insert.1 he).elim (fun h => h ▸ G.mem_edgeSet.2 hwa.symm)
            (hMw.1.1 e), fun e₁ h₁ e₂ h₂ hne v hv₁ hv₂ => ?_⟩
        rcases mem_insert.1 h₁ with rfl | h1 <;> rcases mem_insert.1 h₂ with rfl | h2
        · exact hne rfl
        · rcases Sym2.mem_iff.1 hv₁ with rfl | rfl
          · exact ha_nMw (mem_satVerts.2 ⟨e₂, h2, hv₂⟩)
          · exact hw_nMw (mem_satVerts.2 ⟨e₂, h2, hv₂⟩)
        · rcases Sym2.mem_iff.1 hv₂ with rfl | rfl
          · exact ha_nMw (mem_satVerts.2 ⟨e₁, h1, hv₁⟩)
          · exact hw_nMw (mem_satVerts.2 ⟨e₁, h1, hv₁⟩)
        · exact hMw.1.2 e₁ h1 e₂ h2 hne v hv₁ hv₂
      have hsatN1 : satVerts (insert s(a, cyc t) Mw) = insert a C := by
        rw [satVerts_insert_pair, hMw.2, insert_erase hwC]
      have hdisj_full : Disjoint (satVerts (insert s(a, cyc t) Mw)) (satVerts N'₀) := by
        rw [hsatN1, hsatN'₀, Finset.disjoint_left]
        intro v hv1 hv2
        rcases mem_insert.1 hv1 with rfl | hvC
        · exact (mem_erase.1 hv2).1 rfl
        · exact (mem_sdiff.1 (mem_of_mem_erase hv2)).2 hvC
      have hNfull : IsPerfectMatchingOn G S ((insert s(a, cyc t) Mw) ∪ N'₀) := by
        refine ⟨hN1_G.union hN'₀_G hdisj_full, ?_⟩
        rw [satVerts_union, hsatN1, hsatN'₀]
        ext v; simp only [mem_union, mem_insert, mem_erase, mem_sdiff]
        have haS : a ∈ S := (mem_sdiff.1 (Or.resolve_left (mem_insert.1 haS') hay₀)).1
        by_cases hva : v = a
        · subst hva; simp [haS]
        · by_cases hvC : v ∈ C
          · simp [hva, hvC, hCsub hvC]
          · simp [hva, hvC]
      have hfull_eq : (insert s(a, cyc t) Mw) ∪ N'₀ = M := huniq _ hNfull
      have hactM : s(a, cyc t) ∈ M := hfull_eq ▸ mem_union_left _ (mem_insert_self _ _)
      -- Since `a ∉ C` and `cyc t ∈ C`, the only edge of `M` leaving `C` is `s(x₀, y₀)`.
      have hwy₀ : cyc t = y₀ := by
        by_contra hne_y₀
        have hv : cyc t ∈ satVerts MC := hsatMC.symm ▸ mem_erase.2 ⟨hne_y₀, hwC⟩
        obtain ⟨e, heMC, hve⟩ := mem_satVerts.1 hv
        have heq := hpm.1.eq_of_mem_mem hactM (hMCsub heMC) (by simp) hve
        have haMC : a ∈ satVerts MC := mem_satVerts.2 ⟨e, heMC, heq ▸ Sym2.mem_mk_left a (cyc t)⟩
        exact hanC (mem_of_mem_erase (hsatMC ▸ haMC))
      have hax₀ : a = x₀ := by
        rw [hwy₀, Sym2.eq_swap] at hactM
        exact hpm.1.partner_unique hactM (Sym2.eq_swap ▸ P.matched j)
      -- Therefore `N' = insert s(y₀, a) N'₀ = M'`.
      ext e
      constructor
      · intro heN'
        by_cases he : e = s(y₀, a)
        · rw [he, hax₀, Sym2.eq_swap]
          exact mem_sdiff.2 ⟨P.matched j, fun h => by
            have : x₀ ∈ satVerts MC := mem_satVerts.2 ⟨s(x₀, y₀), h, by simp⟩
            exact hx₀nC (mem_of_mem_erase (hsatMC ▸ this))⟩
        · have he0 : e ∈ N'₀ := mem_erase.2 ⟨he, heN'⟩
          have heM : e ∈ M := hfull_eq ▸ mem_union_right _ he0
          refine mem_sdiff.2 ⟨heM, fun heMC => ?_⟩
          induction e using Sym2.ind with
          | _ u v =>
            have hu1 : u ∈ satVerts N'₀ := mem_satVerts.2 ⟨s(u, v), he0, by simp⟩
            have hu2 : u ∈ satVerts MC := mem_satVerts.2 ⟨s(u, v), heMC, by simp⟩
            exact (mem_sdiff.1 (mem_of_mem_erase (hsatN'₀ ▸ hu1))).2
              (mem_of_mem_erase (hsatMC ▸ hu2))
      · intro heM'
        obtain ⟨heM, henMC⟩ := mem_sdiff.1 heM'
        by_cases he : e = s(y₀, a)
        · exact he ▸ haN'
        · have hmem := hfull_eq.symm ▸ heM
          rcases mem_union.1 hmem with h1 | h2
          · rcases mem_insert.1 h1 with rfl | hMw_mem
            · rw [hwy₀, Sym2.eq_swap] at he; exact absurd rfl he
            · induction e using Sym2.ind with
              | _ u v =>
                have huMw : u ∈ satVerts Mw := mem_satVerts.2 ⟨s(u, v), hMw_mem, by simp⟩
                have huC : u ∈ C := mem_of_mem_erase (hMw.2 ▸ huMw)
                have huM' : u ∈ satVerts M' := mem_satVerts.2 ⟨s(u, v), heM', by simp⟩
                have huy : u = y₀ := by
                  rcases mem_insert.1 (hsatM' ▸ huM') with h | h
                  · exact h
                  · exact absurd huC (mem_sdiff.1 h).2
                have hvMw : v ∈ satVerts Mw := mem_satVerts.2 ⟨s(u, v), hMw_mem, by simp⟩
                have hvC : v ∈ C := mem_of_mem_erase (hMw.2 ▸ hvMw)
                have hvM' : v ∈ satVerts M' := mem_satVerts.2 ⟨s(u, v), heM', by simp⟩
                have hvy : v = y₀ := by
                  rcases mem_insert.1 (hsatM' ▸ hvM') with h | h
                  · exact h
                  · exact absurd hvC (mem_sdiff.1 h).2
                exact absurd (huy.trans hvy.symm) (hpm.1.ne_of_mem heM)
          · exact erase_subset _ _ h2
    -- Apply strong IH to `(G', S', M')` since `S'.card < S.card`.
    have hcardC : C.card = 2 * m + 1 := by
      rw [card_image_of_injective _ hcyc_inj, card_fin]
    have hcardS' : S'.card < n := by
      rw [← hcard]
      have h1 : (S \ C).card + C.card = S.card := card_sdiff_add_card_eq_card hCsub
      have h2 : S'.card = (S \ C).card + 1 := card_insert_of_notMem (by simp [hy₀C])
      omega
    obtain ⟨e, heM', hbridge'⟩ := ih S'.card hcardS' G' S' M' rfl hM'_pm hM'_uniq
      ⟨y₀, mem_insert_self _ _⟩
    -- Lift bridge `e ∈ M' ⊆ M` back to `(G, S)` via contraction map `π`.
    obtain ⟨u, v, rfl, huS', hvS', hadj', hnr'⟩ := hbridge'
    have heM : s(u, v) ∈ M := sdiff_subset heM'
    have huS : u ∈ S := hpm.2 ▸ mem_satVerts.2 ⟨s(u, v), heM, by simp⟩
    have hvS : v ∈ S := hpm.2 ▸ mem_satVerts.2 ⟨s(u, v), heM, by simp⟩
    refine ⟨s(u, v), heM, isBridgeIn_pair.2 ⟨huS, hvS, hpm.1.adj heM, fun hreach => hnr' ?_⟩⟩
    let π : V → V := fun a => if a ∈ C then y₀ else a
    have hπ_in (a : V) (ha : a ∈ S) : π a ∈ S' := by
      dsimp only [π]; split_ifs with hC
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_sdiff.2 ⟨ha, hC⟩)
    have hπ_u : π u = u := by
      dsimp only [π]; split_ifs with huC
      · rcases mem_insert.1 huS' with rfl | h
        · rfl
        · exact absurd huC (mem_sdiff.1 h).2
      · rfl
    have hπ_v : π v = v := by
      dsimp only [π]; split_ifs with hvC
      · rcases mem_insert.1 hvS' with rfl | h
        · rfl
        · exact absurd hvC (mem_sdiff.1 h).2
      · rfl
    have hπ_step : ∀ a b, SubStep G S s(u, v) a b →
        π a = π b ∨ SubStep G' S' s(u, v) (π a) (π b) := by
      intro a b ⟨haS, hbS, hab, hne_e⟩
      by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C
      · left; simp [π, haC, hbC]
      · right
        have hπa : π a = y₀ := by simp [π, haC]
        have hπb : π b = b := by simp [π, hbC]
        rw [hπa, hπb]
        have hby : b ≠ y₀ := fun h => hbC (h ▸ hy₀C)
        refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_sdiff.2 ⟨hbS, hbC⟩),
          ⟨hby.symm, Or.inl ⟨rfl, a, haC, hab⟩⟩, fun heq => ?_⟩
        -- If `s(y₀, b) = s(u, v) ∈ M`, then `b = x₀` so `G.Adj x₀ a` forces `a = y₀`!
        have hbM : s(y₀, b) ∈ M := heq ▸ heM
        have hbx : b = x₀ := hpm.1.partner_unique hbM (Sym2.eq_swap ▸ P.matched j)
        have hay : a = y₀ := by
          by_contra hnay
          exact hno_x₀_C a haC hnay (hbx ▸ hab.symm)
        exact hne_e (hay ▸ heq)
      · right
        have hπa : π a = a := by simp [π, haC]
        have hπb : π b = y₀ := by simp [π, hbC]
        rw [hπa, hπb]
        have hay : a ≠ y₀ := fun h => haC (h ▸ hy₀C)
        refine ⟨mem_insert_of_mem (mem_sdiff.2 ⟨haS, haC⟩), mem_insert_self _ _,
          ⟨hay, Or.inr (Or.inl ⟨rfl, b, hbC, hab⟩)⟩, fun heq => ?_⟩
        have haM : s(a, y₀) ∈ M := heq ▸ heM
        have hax : a = x₀ := hpm.1.partner_unique (Sym2.eq_swap ▸ haM) (Sym2.eq_swap ▸ P.matched j)
        have hby : b = y₀ := by
          by_contra hnby
          exact hno_x₀_C b hbC hnby (hax ▸ hab)
        exact hne_e (hby ▸ heq)
      · right
        have hπa : π a = a := by simp [π, haC]
        have hπb : π b = b := by simp [π, hbC]
        rw [hπa, hπb]
        have hay : a ≠ y₀ := fun h => haC (h ▸ hy₀C)
        have hby : b ≠ y₀ := fun h => hbC (h ▸ hy₀C)
        exact ⟨mem_insert_of_mem (mem_sdiff.2 ⟨haS, haC⟩),
          mem_insert_of_mem (mem_sdiff.2 ⟨hbS, hbC⟩),
          ⟨G.ne_of_adj hab, Or.inr (Or.inr ⟨hay, hby, hab⟩)⟩, hne_e⟩
    have hmap : ∀ b, ReflTransGen (SubStep G S s(u, v)) u b →
        ReflTransGen (SubStep G' S' s(u, v)) (π u) (π b) := fun b hb => by
      induction hb with
      | refl => exact .refl
      | tail _ hstep ih' =>
        rcases hπ_step _ _ hstep with heq | hstep'
        · exact heq ▸ ih'
        · exact ih'.tail hstep'
    have hmapv := hmap v hreach
    rwa [hπ_u, hπ_v] at hmapv

end URMTreewidth
