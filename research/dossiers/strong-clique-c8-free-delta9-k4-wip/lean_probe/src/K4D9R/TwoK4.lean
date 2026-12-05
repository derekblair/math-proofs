module

public import K4D9U3.Box

/-!
K4D9R.TwoK4 — structural lemma A of BRAIN_171 (Neon brainstorm, `k4d9_lrev_scratch/BRAIN_171.md`) (native, Neon review
pending). If C ⊆ G is a strong clique (`SC G C`) and G is C8-free, then C contains no two vertex-disjoint K4's:
SC on a0a1 / b0b1 and on a2a3 / b2b3 gives G-edges p0q0 (p0 ∈ {a0,a1}, q0 ∈ {b0,b1}) and p2q2 (p2 ∈ {a2,a3}, q2 ∈ {b2,b3});
then p0 p1 p3 p2 q2 q3 q1 q0 is a C8 (Hamiltonian paths inside the two K4's). Used for (3,4) vector 171
(`55/13_13/F2/[6, 8, 8]`, Q = K5 ⊔ K5), whose recL7 tree exceeded 1.4M leaves.
-/

@[expose] public section
namespace K4D9R
open SimpleGraph K4D9C3 K4D9U3 K4D10M

/-- close `x ≠ y` from a hypothesis `¬ x = y` or `¬ y = x` -/
local macro "neq" : tactic => `(tactic| (intro h; first | exact absurd h ‹_› | exact absurd h.symm ‹_›))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- one SC application between the disjoint C-edges a0a1 and b0b1 -/
theorem sc_pick {G C : SimpleGraph V} (hsc : SC G C) (a0 a1 b0 b1 : V) (ha : C.Adj a0 a1) (hb : C.Adj b0 b1)
    (h00 : a0 ≠ b0) (h01 : a0 ≠ b1) (h10 : a1 ≠ b0) (h11 : a1 ≠ b1) :
    ∃ p0 p1 q0 q1 : V, ((p0 = a0 ∧ p1 = a1) ∨ (p0 = a1 ∧ p1 = a0)) ∧ ((q0 = b0 ∧ q1 = b1) ∨ (q0 = b1 ∧ q1 = b0)) ∧
      G.Adj p0 q0 := by
  rcases hsc.2 a0 a1 b0 b1 ha hb with h | h | h | h | h | h | h | h
  · exact absurd h h00
  · exact absurd h h01
  · exact absurd h h10
  · exact absurd h h11
  · exact ⟨a0, a1, b0, b1, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨a0, a1, b1, b0, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h⟩
  · exact ⟨a1, a0, b0, b1, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, h⟩
  · exact ⟨a1, a0, b1, b0, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, h⟩

/-- structural lemma A: a C8-free G with strong clique C ⊆ G has no two disjoint K4's in C -/
theorem two_k4 {G C : SimpleGraph V} (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (a0 a1 a2 a3 b0 b1 b2 b3 : V)
    (hnd : [a0, a1, a2, a3, b0, b1, b2, b3].Nodup)
    (hA : ∀ x ∈ [a0, a1, a2, a3], ∀ y ∈ [a0, a1, a2, a3], x ≠ y → C.Adj x y)
    (hB : ∀ x ∈ [b0, b1, b2, b3], ∀ y ∈ [b0, b1, b2, b3], x ≠ y → C.Adj x y) : False := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n01, n02, n03, n04, n05, n06, n07⟩, ⟨n12, n13, n14, n15, n16, n17⟩, ⟨n23, n24, n25, n26, n27⟩,
    ⟨n34, n35, n36, n37⟩, ⟨n45, n46, n47⟩, ⟨n56, n57⟩, n67⟩ := hnd
  have hCG : ∀ x y, C.Adj x y → G.Adj x y := fun x y h => hsc.1 h
  obtain ⟨p0, p1, q0, q1, hp, hq, h1⟩ :=
    sc_pick hsc a0 a1 b0 b1 (hA _ (by simp) _ (by simp) n01) (hB _ (by simp) _ (by simp) n45) n04 n05 n14 n15
  obtain ⟨p2, p3, q2, q3, hp', hq', h2⟩ :=
    sc_pick hsc a2 a3 b2 b3 (hA _ (by simp) _ (by simp) n23) (hB _ (by simp) _ (by simp) n67) n26 n27 n36 n37
  apply hfree
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hp' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact c8_list G p0 p1 p3 p2 q2 q3 q1 q0
      (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
            ⟨?_, ?_⟩, ?_⟩ <;> neq)
      (hCG _ _ (hA _ (by simp) _ (by simp) (by neq))) (hCG _ _ (hA _ (by simp) _ (by simp) (by neq)))
      (hCG _ _ (hA _ (by simp) _ (by simp) (by neq))) h2
      (hCG _ _ (hB _ (by simp) _ (by simp) (by neq))) (hCG _ _ (hB _ (by simp) _ (by simp) (by neq)))
      (hCG _ _ (hB _ (by simp) _ (by simp) (by neq))) h1.symm

/-- a (3,4) job vector whose C[Q] contains two disjoint K4's (on concrete indices) has no configuration -/
theorem not_hyp_twoK4 {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
    {cq F : List (Nat × Nat)} {m : List Nat} (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (hlt : ∀ x ∈ [a0, a1, a2, a3, b0, b1, b2, b3], x < q) (hnd : [a0, a1, a2, a3, b0, b1, b2, b3].Nodup)
    (hA : ∀ x ∈ [a0, a1, a2, a3], ∀ y ∈ [a0, a1, a2, a3], x ≠ y → adjQ cq x y = true)
    (hB : ∀ x ∈ [b0, b1, b2, b3], ∀ y ∈ [b0, b1, b2, b3], x ≠ y → adjQ cq x y = true) :
    ¬ Hyp G C uu e q cq F m := by
  intro H
  have hnd' := hnd.map_on (f := e) (fun x hx y hy h => H.einj x (hlt x hx) y (hlt y hy) h)
  simp only [List.map_cons, List.map_nil] at hnd'
  refine two_k4 H.sc H.free (e a0) (e a1) (e a2) (e a3) (e b0) (e b1) (e b2) (e b3) hnd' ?_ ?_
  · intro x hx y hy hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      exact (H.cQ _ (hlt _ (by simp)) _ (hlt _ (by simp))).2 (hA _ (by simp) _ (by simp) (fun h => hne (h ▸ rfl)))
  · intro x hx y hy hne
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      exact (H.cQ _ (hlt _ (by simp)) _ (hlt _ (by simp))).2 (hB _ (by simp) _ (by simp) (fun h => hne (h ▸ rfl)))

end K4D9R
end
