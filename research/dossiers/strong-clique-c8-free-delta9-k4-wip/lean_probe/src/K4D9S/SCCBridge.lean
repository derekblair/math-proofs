module

public import Mathlib.Tactic.IntervalCases
public import K4D10M.Bridge
public import K4D10M.SL
public import K4D9S.SCCCert

/-!
K4D9S.SCCBridge — SCCyc(9..15) for Mathlib graphs (native, Neon review pending): if `SC G H` (H ⊆ G, every two
H-edges are equal at an end or joined by a G-edge) and G is C8-free, then H has no cycle of length 9…15.
Transport: the copy f : cycleGraph L → H gives the graph G.comap f on Fin L, read as `gOf`.
-/

@[expose] public section
namespace K4D9S.SCC
open SimpleGraph K4D10S.CS K4D10M

theorem chkL (L : ℕ) (h9 : 9 ≤ L) (h15 : L ≤ 15) :
    ∃ t : T, chk L t (cyc L) 0 = true := by
  interval_cases L
  · exact ⟨t9, ok9⟩
  · exact ⟨t10, ok10⟩
  · exact ⟨t11, ok11⟩
  · exact ⟨t12, ok12⟩
  · exact ⟨t13, ok13⟩
  · exact ⟨t14, ok14⟩
  · exact ⟨t15, ok15⟩

theorem sc_no_cyc {V : Type*} (G H : SimpleGraph V) (hsc : SC G H) (hfree : ¬ cycleGraph 8 ⊑ G)
    (L : ℕ) (h9 : 9 ≤ L) (h15 : L ≤ 15) : ¬ cycleGraph L ⊑ H := by
  intro hc
  obtain ⟨f⟩ := hc
  let G' : SimpleGraph (Fin L) := G.comap f
  have hcopy : G' ⊑ G := ⟨⟨⟨f, fun h => h⟩, f.injective⟩⟩
  have hfree' : ¬ cycleGraph 8 ⊑ G' := fun h => hfree (h.trans hcopy)
  have hcyc : ∀ i (hi : i < L), H.Adj (f ⟨i, hi⟩) (f ⟨(i + 1) % L, Nat.mod_lt _ (by omega)⟩) :=
    fun i hi => f.toHom.map_adj (cyc_adj_succ L (by omega) i hi)
  obtain ⟨t, ht⟩ := chkL L h9 h15
  refine scc_of_chk L (by omega) t ht (gOf G') (gOf_symm G') (c8free_of G' hfree') ?_ ?_
  · intro i j hi hj hd
    simp only [dist4, Bool.and_eq_true, bne_iff_ne, ne_eq] at hd
    obtain ⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩ := hd
    have hi1 : (i + 1) % L < L := Nat.mod_lt _ (by omega)
    have hj1 : (j + 1) % L < L := Nat.mod_lt _ (by omega)
    have hne : ∀ a b (ha : a < L) (hb : b < L), a ≠ b → f ⟨a, ha⟩ ≠ f ⟨b, hb⟩ :=
      fun a b ha hb hab h => hab (congrArg Fin.val (f.injective h))
    have tr : ∀ a b (ha : a < L) (hb : b < L), G.Adj (f ⟨a, ha⟩) (f ⟨b, hb⟩) → gOf G' a b = true :=
      fun a b ha hb h => (gOf_true G').2 ⟨⟨ha, hb⟩, h⟩
    rcases hsc.2 _ _ _ _ (hcyc i hi) (hcyc j hj) with e | e | e | e | e | e | e | e
    · exact absurd e (hne _ _ _ _ d2)
    · exact absurd e (hne _ _ _ _ d3)
    · exact absurd e (hne _ _ _ _ d4)
    · exact absurd e (hne _ _ _ _ d5)
    · exact Or.inl (tr _ _ _ _ e)
    · exact Or.inr (Or.inl (tr _ _ _ _ e))
    · exact Or.inr (Or.inr (Or.inl (tr _ _ _ _ e)))
    · exact Or.inr (Or.inr (Or.inr (tr _ _ _ _ e)))
  · intro i hi
    exact (gOf_true G').2 ⟨⟨hi, Nat.mod_lt _ (by omega)⟩, hsc.1 (hcyc i hi)⟩

end K4D9S.SCC
end
