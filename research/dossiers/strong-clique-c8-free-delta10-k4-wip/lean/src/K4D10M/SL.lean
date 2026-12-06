module

public import K4D10M.Cyc8
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
K4D10M.SL — the sharp lemma SL and Lemma K4P / K4P′ of PROOF §M as Mathlib lemmas (native, Neon review pending).
`SC G C`: C ≤ G is a strong clique: any two C-edges share a vertex or are joined by a G-edge.
-/

@[expose] public section
namespace K4D10M
open SimpleGraph

variable {V : Type*}

def SC (G C : SimpleGraph V) : Prop :=
  C ≤ G ∧ ∀ a b c d, C.Adj a b → C.Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨ G.Adj a c ∨ G.Adj a d ∨ G.Adj b c ∨ G.Adj b d

/-- eight listed distinct vertices, consecutive ones adjacent (cyclically), give a C8 -/
theorem c8_list (G : SimpleGraph V) (a0 a1 a2 a3 a4 a5 a6 a7 : V)
    (hnd : [a0, a1, a2, a3, a4, a5, a6, a7].Nodup)
    (h01 : G.Adj a0 a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h34 : G.Adj a3 a4)
    (h45 : G.Adj a4 a5) (h56 : G.Adj a5 a6) (h67 : G.Adj a6 a7) (h70 : G.Adj a7 a0) : cycleGraph 8 ⊑ G := by
  have hinj : Function.Injective [a0, a1, a2, a3, a4, a5, a6, a7].get := List.nodup_iff_injective_get.1 hnd
  obtain ⟨u, p, hp, hl⟩ := c8_of_eight G [a0, a1, a2, a3, a4, a5, a6, a7].get hinj h01 h12 h23 h34 h45 h56 h67 h70
  exact (cycleGraph_isContained_iff (by decide)).2 ⟨u, p, hp, hl⟩

/-- SL, explicit form: three C-neighbours of x missing N(y) and three of y missing N(x) give a C8 -/
theorem sl_c8 (G C : SimpleGraph V) (hsc : SC G C) (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (a1 a2 a3 b1 b2 b3 : V)
    (ha1 : C.Adj x a1) (ha2 : C.Adj x a2) (ha3 : C.Adj x a3)
    (na1 : ¬ G.Adj a1 y) (na2 : ¬ G.Adj a2 y) (na3 : ¬ G.Adj a3 y)
    (hb1 : C.Adj y b1) (hb2 : C.Adj y b2) (hb3 : C.Adj y b3)
    (nb1 : ¬ G.Adj b1 x) (nb2 : ¬ G.Adj b2 x) (nb3 : ¬ G.Adj b3 x)
    (d12 : a1 ≠ a2) (d13 : a1 ≠ a3) (d23 : a2 ≠ a3) (e12 : b1 ≠ b2) (e13 : b1 ≠ b3) (e23 : b2 ≠ b3) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨hle, hs⟩ := hsc
  have gA : ∀ {a}, C.Adj x a → G.Adj x a := fun h => hle h
  have gB : ∀ {b}, C.Adj y b → G.Adj y b := fun h => hle h
  -- a ∈ A, b ∈ B are adjacent, and all the needed distinctness
  have neqy : ∀ {a}, C.Adj x a → ¬ G.Adj a y → a ≠ y := fun h _ e => hn (e ▸ gA h)
  have neqx : ∀ {b}, C.Adj y b → ¬ G.Adj b x → b ≠ x := fun h _ e => hn (e ▸ (gB h)).symm
  have nax : ∀ {a}, C.Adj x a → a ≠ x := fun h e => G.loopless.irrefl x (by simpa [e] using gA h)
  have nby : ∀ {b}, C.Adj y b → b ≠ y := fun h e => G.loopless.irrefl y (by simpa [e] using gB h)
  have nab : ∀ {a b}, C.Adj x a → ¬ G.Adj a y → C.Adj y b → ¬ G.Adj b x → a ≠ b :=
    fun _ ha hb _ e => ha (e ▸ (gB hb).symm)
  have adj : ∀ {a b}, C.Adj x a → ¬ G.Adj a y → C.Adj y b → ¬ G.Adj b x → G.Adj a b := by
    intro a b ha na hb nb
    rcases hs x a y b ha hb with h | h | h | h | h | h | h | h
    · exact absurd h hxy
    · exact absurd h.symm (neqx hb nb)
    · exact absurd h (neqy ha na)
    · exact absurd h (nab ha na hb nb)
    · exact absurd h hn
    · exact absurd h.symm nb
    · exact absurd h na
    · exact h
  have hA1 := nax ha1; have hA2 := nax ha2; have hA3 := nax ha3
  have hB1 := nby hb1; have hB2 := nby hb2; have hB3 := nby hb3
  have y1 := neqy ha1 na1; have y2 := neqy ha2 na2; have y3 := neqy ha3 na3
  have x1 := neqx hb1 nb1; have x2 := neqx hb2 nb2; have x3 := neqx hb3 nb3
  have f11 := nab ha1 na1 hb1 nb1; have f12 := nab ha1 na1 hb2 nb2; have f13 := nab ha1 na1 hb3 nb3
  have f21 := nab ha2 na2 hb1 nb1; have f22 := nab ha2 na2 hb2 nb2; have f23 := nab ha2 na2 hb3 nb3
  have f31 := nab ha3 na3 hb1 nb1; have f32 := nab ha3 na3 hb2 nb2; have f33 := nab ha3 na3 hb3 nb3
  -- x a1 b1 a2 b2 y b3 a3 x
  refine c8_list G x a1 b1 a2 b2 y b3 a3 ?_ (gA ha1) (adj ha1 na1 hb1 nb1) (adj ha2 na2 hb1 nb1).symm
    (adj ha2 na2 hb2 nb2) (gB hb2).symm (gB hb3) (adj ha3 na3 hb3 nb3).symm (gA ha3).symm
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    List.mem_singleton, not_false_eq_true, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›

/-- SL, Finset form: min(|A|, |B|) ≤ 2, or there is a C8 -/
theorem sl [DecidableEq V] (G C : SimpleGraph V) (hsc : SC G C) (x y : V) (hxy : x ≠ y) (hn : ¬ G.Adj x y)
    (A B : Finset V) (hA : ∀ a ∈ A, C.Adj x a ∧ ¬ G.Adj a y) (hB : ∀ b ∈ B, C.Adj y b ∧ ¬ G.Adj b x)
    (hA3 : 2 < A.card) (hB3 : 2 < B.card) : cycleGraph 8 ⊑ G := by
  obtain ⟨a1, h1, a2, h2, a3, h3, d12, d13, d23⟩ := Finset.two_lt_card.1 hA3
  obtain ⟨b1, k1, b2, k2, b3, k3, e12, e13, e23⟩ := Finset.two_lt_card.1 hB3
  exact sl_c8 G C hsc x y hxy hn a1 a2 a3 b1 b2 b3 (hA _ h1).1 (hA _ h2).1 (hA _ h3).1 (hA _ h1).2 (hA _ h2).2
    (hA _ h3).2 (hB _ k1).1 (hB _ k2).1 (hB _ k3).1 (hB _ k1).2 (hB _ k2).2 (hB _ k3).2 d12 d13 d23 e12 e13 e23

end K4D10M
end
