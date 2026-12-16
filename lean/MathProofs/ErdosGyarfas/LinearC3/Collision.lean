import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Soundness kernel for simultaneous collision refinement

Port of `research/erdos-gyarfas/modular-covers/linear-c3/CollisionCertificate.lean`
to the repository Lean 4.35 / Mathlib pin, plus the equivalence between injective
cyclic sequences (`HasSimpleCycle`) and Mathlib's `SimpleGraph.Walk.IsCycle`.
-/

namespace EGLinearC3

/-- Cyclic successor on a finite ordinal `Fin m`. -/
def next {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A graph has a simple cyclic sequence of exact length `L` (for `L ≥ 3`). -/
def HasSimpleCycle {V : Type*} (adj : V → V → Prop) (L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ v : Fin L → V, Function.Injective v ∧ ∀ i : Fin L, adj (v i) (v (next i))

/-- A graph has a simple cycle of dyadic length `2^k` with `2 ≤ k` and `2^k ≤ b`.
The explicit injectivity distinguishes a simple cycle from a closed walk. -/
def HasSmallDyadicCycle {V : Type*} (adj : V → V → Prop) (b : ℕ) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ 2 ^ k ≤ b ∧
    ∃ v : Fin (2 ^ k) → V, Function.Injective v ∧ ∀ i, adj (v i) (v (next i))

/-- A dyadic cycle with `2 ≤ k` gives `HasSimpleCycle` of length `2^k`. -/
theorem HasSmallDyadicCycle.exists_hasSimpleCycle {V : Type*} {adj : V → V → Prop} {b : ℕ}
    (h : HasSmallDyadicCycle adj b) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 ^ k ≤ b ∧ HasSimpleCycle adj (2 ^ k) := by
  rcases h with ⟨k, hk, hkb, v, hinj, hadj⟩
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  exact ⟨k, hk, hkb, by omega, v, hinj, hadj⟩

/-- Construct a Mathlib `SimpleGraph.Walk` of length `n` from an adjacency sequence. -/
private def mkWalk {V : Type*} {G : SimpleGraph V} {L : ℕ} (v : Fin L → V)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v (next i))) (hL : 0 < L) :
    (n : ℕ) → G.Walk (v ⟨0, hL⟩) (v ⟨n % L, Nat.mod_lt _ hL⟩)
  | 0 => SimpleGraph.Walk.nil
  | n + 1 =>
      (mkWalk v hadj hL n).concat (by
        have hstep := hadj ⟨n % L, Nat.mod_lt _ hL⟩
        have hidx : (⟨(n % L + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
            ⟨(n + 1) % L, Nat.mod_lt _ hL⟩ := Fin.ext (Nat.mod_add_mod n L 1)
        simpa only [next, hidx] using hstep)

private theorem mkWalk_length {V : Type*} {G : SimpleGraph V} {L : ℕ} (v : Fin L → V)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v (next i))) (hL : 0 < L) (n : ℕ) :
    (mkWalk v hadj hL n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mkWalk, ih]

private theorem mkWalk_support {V : Type*} {G : SimpleGraph V} {L : ℕ} (v : Fin L → V)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v (next i))) (hL : 0 < L) (n : ℕ) :
    (mkWalk v hadj hL n).support =
      (List.range (n + 1)).map (fun k => v ⟨k % L, Nat.mod_lt _ hL⟩) := by
  induction n with
  | zero => simp [mkWalk]
  | succ n ih => simp [mkWalk, ih, List.range_succ]

private theorem mkWalk_edges {V : Type*} {G : SimpleGraph V} {L : ℕ} (v : Fin L → V)
    (hadj : ∀ i : Fin L, G.Adj (v i) (v (next i))) (hL : 0 < L) (n : ℕ) :
    (mkWalk v hadj hL n).edges =
      (List.range n).map (fun k => s(v ⟨k % L, Nat.mod_lt _ hL⟩, v ⟨(k + 1) % L, Nat.mod_lt _ hL⟩)) := by
  induction n with
  | zero => simp [mkWalk]
  | succ n ih => simp [mkWalk, ih, List.range_succ]

/-- Every `HasSimpleCycle G.Adj L` yields a Mathlib `SimpleGraph.Walk.IsCycle`
of length `L`. -/
theorem HasSimpleCycle.exists_isCycle {V : Type*} {G : SimpleGraph V} {L : ℕ}
    (h : HasSimpleCycle G.Adj L) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = L := by
  rcases h with ⟨hL3, v, hinj, hadj⟩
  have hL : 0 < L := by omega
  let w0 : G.Walk (v ⟨0, hL⟩) (v ⟨L % L, Nat.mod_lt _ hL⟩) := mkWalk v hadj hL L
  have hmodL : (⟨L % L, Nat.mod_lt _ hL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext (Nat.mod_self L)
  let p : G.Walk (v ⟨0, hL⟩) (v ⟨0, hL⟩) := w0.copy rfl (congrArg v hmodL)
  refine ⟨v ⟨0, hL⟩, p, ?_, ?_⟩
  · have hplen : p.length = L := by simp [p, w0, mkWalk_length]
    have hpsup : p.support = (List.range (L + 1)).map (fun k => v ⟨k % L, Nat.mod_lt _ hL⟩) := by
      simp [p, w0, mkWalk_support]
    have hpedges : p.edges =
        (List.range L).map (fun k => s(v ⟨k % L, Nat.mod_lt _ hL⟩, v ⟨(k + 1) % L, Nat.mod_lt _ hL⟩)) := by
      simp [p, w0, mkWalk_edges]
    have htail : p.support.tail = (List.range L).map (fun k => v ⟨(k + 1) % L, Nat.mod_lt _ hL⟩) := by
      rw [hpsup, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      rfl
    have hnodup : p.support.tail.Nodup := by
      rw [htail]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      have hval : (a + 1) % L = (b + 1) % L := congrArg Fin.val (hinj hab)
      by_cases ha' : a + 1 = L <;> by_cases hb' : b + 1 = L
      · omega
      · rw [ha', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [hb', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hval
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
        omega
    have hedges_nodup : p.edges.Nodup := by
      rw [hpedges]
      refine List.Nodup.map_on ?_ List.nodup_range
      intro a ha b hb hab
      rw [List.mem_range] at ha hb
      rw [Sym2.eq_iff] at hab
      rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
      · have hv : a % L = b % L := congrArg Fin.val (hinj h1)
        rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
        exact hv
      · have hv1 : a % L = (b + 1) % L := congrArg Fin.val (hinj h1)
        have hv2 : (a + 1) % L = b % L := congrArg Fin.val (hinj h2)
        rw [Nat.mod_eq_of_lt ha] at hv1
        rw [Nat.mod_eq_of_lt hb] at hv2
        by_cases ha1 : a + 1 = L <;> by_cases hb1 : b + 1 = L
        · omega
        · rw [ha1, Nat.mod_self] at hv2
          rw [Nat.mod_eq_of_lt (by omega)] at hv1
          omega
        · rw [hb1, Nat.mod_self] at hv1
          rw [Nat.mod_eq_of_lt (by omega)] at hv2
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1
          rw [Nat.mod_eq_of_lt (by omega)] at hv2
          omega
    have hne : p ≠ SimpleGraph.Walk.nil := by
      intro hnil
      have : p.length = 0 := by rw [hnil]; rfl
      omega
    exact ⟨⟨⟨hedges_nodup⟩, hne⟩, hnodup⟩
  · simp [p, w0, mkWalk_length]

/-- Conversely, every Mathlib `SimpleGraph.Walk.IsCycle` of length `L` gives
`HasSimpleCycle G.Adj L`. -/
theorem hasSimpleCycle_of_isCycle {V : Type*} {G : SimpleGraph V} {u : V}
    {p : G.Walk u u} (hp : p.IsCycle) :
    HasSimpleCycle G.Adj p.length := by
  have h3 : 3 ≤ p.length := hp.three_le_length
  refine ⟨h3, fun i => p.getVert i.val, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    have htail : p.support.tail.Nodup := hp.support_nodup
    have hlen_sup : p.support.length = p.length + 1 := p.length_support
    let idx : Fin p.length → Fin p.support.tail.length := fun k =>
      if hk : k.val = 0 then ⟨p.length - 1, by simp [hlen_sup]; omega⟩
      else ⟨k.val - 1, by simp [hlen_sup]; omega⟩
    have hval_idx : ∀ k : Fin p.length, p.support.tail[(idx k).val] = p.getVert k.val := by
      intro k
      by_cases hk : k.val = 0
      · simp only [idx, hk, dite_true]
        rw [List.getElem_tail]
        have hsub : p.length - 1 + 1 = p.length := by omega
        have hget := p.getVert_eq_support_getElem (n := p.length) (le_refl _)
        rw [SimpleGraph.Walk.getVert_length] at hget
        simpa only [hsub, SimpleGraph.Walk.getVert_zero] using hget.symm
      · simp only [idx, hk, dite_false]
        rw [List.getElem_tail]
        have hsub : k.val - 1 + 1 = k.val := by omega
        have hget := p.getVert_eq_support_getElem (n := k.val) (by omega)
        simpa only [hsub] using hget.symm
    have hEqIdx : (idx i).val = (idx j).val := by
      have h1 : p.support.tail[(idx i).val] = p.support.tail[(idx j).val] := by
        rw [hval_idx i, hval_idx j, hij]
      exact (List.Nodup.getElem_inj_iff htail).1 h1
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [idx, hi, hj, dite_true, dite_false] at hEqIdx
      omega
    · simp only [idx, hi, hj, dite_true, dite_false] at hEqIdx
      omega
    · simp only [idx, hi, hj, dite_false] at hEqIdx
      exact Fin.ext (by omega)
  · intro i
    dsimp only
    by_cases hlast : i.val + 1 = p.length
    · have hmod : (i.val + 1) % p.length = 0 := by rw [hlast, Nat.mod_self]
      have hadj := p.adj_getVert_succ (i := i.val) (by omega)
      simp only [next, hmod, SimpleGraph.Walk.getVert_zero]
      simpa only [hlast, SimpleGraph.Walk.getVert_length] using hadj
    · have hmod : (i.val + 1) % p.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [next, hmod]
      exact p.adj_getVert_succ (by omega)

/-- A simultaneous collision-refinement certificate for a parameterized family of graphs.
Every node `s` provides a valid closed dyadic walk throughout `region s`.
Whenever two distinct positions on the walk collide for an assignment `x ∈ region s`,
another node `t` of strictly smaller `rank` also covers `x`. -/
structure Certificate {X V I : Type*} (adj : X → V → V → Prop) (b : ℕ) where
  region : I → X → Prop
  rank : I → ℕ
  power : I → ℕ
  vertex : (s : I) → X → Fin (2 ^ power s) → V
  minPower : ∀ s, 2 ≤ power s
  maxLength : ∀ s, 2 ^ power s ≤ b
  closes : ∀ s x, region s x → ∀ i, adj x (vertex s x i) (vertex s x (next i))
  collision : ∀ s x, region s x →
    ∀ i j, i ≠ j → vertex s x i = vertex s x j →
      ∃ t, rank t < rank s ∧ region t x

/-- A certificate covers all assignments in every region it proves. -/
theorem Certificate.sound {X V I : Type*} {adj : X → V → V → Prop} {b : ℕ}
    (c : Certificate (I := I) adj b) (s : I) (x : X) (hx : c.region s x) :
    HasSmallDyadicCycle (adj x) b := by
  classical
  generalize hn : c.rank s = n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases inj : Function.Injective (c.vertex s x)
    · exact ⟨c.power s, c.minPower s, c.maxLength s, c.vertex s x, inj, c.closes s x hx⟩
    · have dup : ∃ i j, i ≠ j ∧ c.vertex s x i = c.vertex s x j := by
        by_contra h
        apply inj
        intro i j e
        by_contra ne
        exact h ⟨i, j, ne, e⟩
      obtain ⟨i, j, ne, e⟩ := dup
      obtain ⟨t, ht, hx'⟩ := c.collision s x hx i j ne e
      exact ih (c.rank t) (hn ▸ ht) t hx' rfl

/-- A family of roots extends soundness from regions to all assignments. -/
theorem Certificate.sound_of_cover {X V I : Type*} {adj : X → V → V → Prop} {b : ℕ}
    (c : Certificate (I := I) adj b) (root : ∀ x, ∃ s, c.region s x) :
    ∀ x, HasSmallDyadicCycle (adj x) b := by
  intro x
  obtain ⟨s, h⟩ := root x
  exact c.sound s x h

end EGLinearC3
