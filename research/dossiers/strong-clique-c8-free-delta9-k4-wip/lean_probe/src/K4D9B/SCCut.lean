module

public import K4D10M.SL

/-!
K4D9B.SCCut — gate-0B graph lemmas (native, Neon review pending).
* `WalkL G l`: consecutive vertices of `l` are G-adjacent; `c8_of_list`: an 8-vertex nodup closed walk list is a C8.
* `sc_cut` (GATE0B §1.1, General Disjoint Cross-2-Matching Lemma): disjoint `A`, `B` whose C-edges have cover number
  ≥ 2 (`tA`, `tB`) and complementary paths (`j_A + j_B = 8` vertices) between all pairs give a C8.
* `deg9_nbrs`, `deg9_noC`, `deg9_p7` (GATE0B Rule `Deg9SatEdge`): a vertex with 9 C-neighbours in Q has all its
  G-neighbours in Q (Δ ≤ 9); a C-edge h0h1 of two such vertices forbids C-edges outside Q; two C-neighbours of x ∉ Q
  joined by a 7-vertex path give a C8.
-/

@[expose] public section
namespace K4D9B
open SimpleGraph K4D10M

variable {V : Type*} [DecidableEq V]

def WalkL (G : SimpleGraph V) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => G.Adj a b ∧ WalkL G (b :: l)

theorem walkL_append (G : SimpleGraph V) : ∀ (l1 l2 : List V) (a b : V), WalkL G l1 → WalkL G l2 →
    l1.getLast? = some a → l2.head? = some b → G.Adj a b → WalkL G (l1 ++ l2)
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | [c], l2, a, b, _, h2, h3, h4, hab => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h3
    subst h3
    match l2, h4 with
    | b' :: t, h4 =>
      simp only [List.head?_cons, Option.some.injEq] at h4
      subst h4
      exact ⟨hab, h2⟩
  | c :: d :: t, l2, a, b, h1, h2, h3, h4, hab => by
    have ih := walkL_append G (d :: t) l2 a b h1.2 h2 (by simpa [List.getLast?_cons_cons] using h3) h4 hab
    exact ⟨h1.1, ih⟩

theorem c8_of_list (G : SimpleGraph V) (l : List V) (hl : l.length = 8) (hnd : l.Nodup) (hw : WalkL G l)
    (x y : V) (hx : l.head? = some x) (hy : l.getLast? = some y) (hyx : G.Adj y x) : cycleGraph 8 ⊑ G := by
  match l, hl with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hy
    subst hx hy
    obtain ⟨h01, h12, h23, h34, h45, h56, h67, -⟩ := hw
    exact c8_list G a0 a1 a2 a3 a4 a5 a6 a7 hnd h01 h12 h23 h34 h45 h56 h67 hyx

/-- a path of `G` with `k` vertices from `x` to `y` inside `S` -/
def PathIn (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) (p : List V) : Prop :=
  p.length = k ∧ p.Nodup ∧ WalkL G p ∧ p.head? = some x ∧ p.getLast? = some y ∧ ∀ z ∈ p, z ∈ S

/-- complementary paths: for distinct a1, a2 ∈ A and distinct b1, b2 ∈ B, paths a1 → a2 in A and b2 → b1 in B
with 8 vertices in total -/
def CompP (G : SimpleGraph V) (A B : Finset V) : Prop :=
  ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 → ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
    ∃ jA jB pA pB, jA + jB = 8 ∧ PathIn G A jA a1 a2 pA ∧ PathIn G B jB b2 b1 pB

/-- τ(C[A]) ≥ 2: every vertex misses some C-edge inside A -/
def Tau2 (C : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x, ∃ a ∈ A, ∃ a' ∈ A, C.Adj a a' ∧ a ≠ x ∧ a' ≠ x

theorem cross {G C : SimpleGraph V} (hsc : SC G C) {A B : Finset V} (hAB : Disjoint A B) {a a' b b' : V}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B) (h1 : C.Adj a a') (h2 : C.Adj b b') :
    ∃ p ∈ A, ∃ q ∈ B, (p = a ∨ p = a') ∧ (q = b ∨ q = b') ∧ G.Adj p q := by
  have nab : ∀ {x y}, x ∈ A → y ∈ B → x ≠ y := fun hx hy e => Finset.disjoint_left.1 hAB hx (e ▸ hy)
  rcases hsc.2 a a' b b' h1 h2 with h | h | h | h | h | h | h | h
  · exact absurd h (nab ha hb)
  · exact absurd h (nab ha hb')
  · exact absurd h (nab ha' hb)
  · exact absurd h (nab ha' hb')
  · exact ⟨a, ha, b, hb, Or.inl rfl, Or.inl rfl, h⟩
  · exact ⟨a, ha, b', hb', Or.inl rfl, Or.inr rfl, h⟩
  · exact ⟨a', ha', b, hb, Or.inr rfl, Or.inl rfl, h⟩
  · exact ⟨a', ha', b', hb', Or.inr rfl, Or.inr rfl, h⟩

/-- the cross 2-matching -/
theorem cross2 {G C : SimpleGraph V} (hsc : SC G C) {A B : Finset V} (hAB : Disjoint A B) (x0 : V)
    (tA : Tau2 C A) (tB : Tau2 C B) :
    ∃ p0 ∈ A, ∃ p1 ∈ A, ∃ q0 ∈ B, ∃ q1 ∈ B, p0 ≠ p1 ∧ q0 ≠ q1 ∧ G.Adj p0 q0 ∧ G.Adj p1 q1 := by
  obtain ⟨a, ha, a', ha', hC, -, -⟩ := tA x0
  obtain ⟨b, hb, b', hb', hD, -, -⟩ := tB x0
  obtain ⟨p0, hp0, q0, hq0, -, -, g0⟩ := cross hsc hAB ha ha' hb hb' hC hD
  obtain ⟨c, hc, c', hc', hE, nc, nc'⟩ := tA p0
  obtain ⟨p1, hp1, q1, hq1, e1, -, g1⟩ := cross hsc hAB hc hc' hb hb' hE hD
  have d01 : p0 ≠ p1 := by rcases e1 with rfl | rfl <;> exact Ne.symm ‹_›
  by_cases hq : q0 = q1
  · subst hq
    obtain ⟨d, hd, d', hd', hF, nd, nd'⟩ := tB q0
    obtain ⟨p2, hp2, q2, hq2, -, e2, g2⟩ := cross hsc hAB ha ha' hd hd' hC hF
    have d02 : q0 ≠ q2 := by rcases e2 with rfl | rfl <;> exact Ne.symm ‹_›
    by_cases h20 : p2 = p0
    · subst h20
      exact ⟨p1, hp1, p2, hp2, q0, hq0, q2, hq2, Ne.symm d01, d02, g1, g2⟩
    · exact ⟨p0, hp0, p2, hp2, q0, hq0, q2, hq2, Ne.symm h20, d02, g0, g2⟩
  · exact ⟨p0, hp0, p1, hp1, q0, hq0, q1, hq1, d01, hq, g0, g1⟩

/-- **SC-cut** -/
theorem sc_cut {G C : SimpleGraph V} (hsc : SC G C) (A B : Finset V) (hAB : Disjoint A B) (x0 : V)
    (tA : Tau2 C A) (tB : Tau2 C B) (hP : CompP G A B) : cycleGraph 8 ⊑ G := by
  obtain ⟨p0, hp0, p1, hp1, q0, hq0, q1, hq1, dp, dq, g0, g1⟩ := cross2 hsc hAB x0 tA tB
  obtain ⟨jA, jB, pA, pB, hj, ⟨lA, ndA, wA, hA0, hA1, sA⟩, ⟨lB, ndB, wB, hB0, hB1, sB⟩⟩ :=
    hP p0 hp0 p1 hp1 dp q0 hq0 q1 hq1 dq
  have hne : pB ≠ [] := by rintro rfl; simp at hB0
  have hneA : pA ≠ [] := by rintro rfl; simp at hA0
  refine c8_of_list G (pA ++ pB) (by simp [lA, lB, hj]) ?_ (walkL_append G pA pB p1 q1 wA wB hA1 hB0 g1) p0 q0
    ?_ ?_ g0.symm
  · refine List.nodup_append.2 ⟨ndA, ndB, ?_⟩
    intro a ha b hb e
    subst e
    exact Finset.disjoint_left.1 hAB (sA a ha) (sB a hb)
  · rw [List.head?_append_of_ne_nil _ hneA]; exact hA0
  · rw [List.getLast?_append_of_ne_nil _ hne]; exact hB1

/-! ### Deg9SatEdge -/

/-- Δ ≤ 9 and 9 C-neighbours in Q: every G-neighbour of h is in Q -/
theorem deg9_nbrs [Fintype V] {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] (hsc : SC G C)
    (hdeg : ∀ v, G.degree v ≤ 9) (Q : Finset V) (h : V) (h9 : 9 ≤ (Q.filter (C.Adj h)).card) (w : V)
    (hw : G.Adj h w) : w ∈ Q := by
  by_contra hwQ
  have hsub : insert w (Q.filter (C.Adj h)) ⊆ G.neighborFinset h := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact (G.mem_neighborFinset _ _).2 hw
    · exact (G.mem_neighborFinset _ _).2 (hsc.1 (Finset.mem_filter.1 hz).2)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (fun hm => hwQ (Finset.mem_filter.1 hm).1), G.card_neighborFinset_eq_degree] at h1
  have := hdeg h
  omega

/-- a C-edge h0h1 whose ends have all G-neighbours in Q forbids C-edges with both ends outside Q -/
theorem deg9_noC {G C : SimpleGraph V} (hsc : SC G C) (Q : Finset V) (h0 h1 : V) (hQ0 : h0 ∈ Q) (hQ1 : h1 ∈ Q)
    (hC : C.Adj h0 h1) (n0 : ∀ w, G.Adj h0 w → w ∈ Q) (n1 : ∀ w, G.Adj h1 w → w ∈ Q) (x w : V) (hx : x ∉ Q)
    (hw : w ∉ Q) : ¬ C.Adj x w := by
  intro hxw
  have nQ : ∀ {z}, z ∉ Q → ∀ {q}, q ∈ Q → z ≠ q := fun hz _ hq e => hz (e ▸ hq)
  rcases hsc.2 x w h0 h1 hxw hC with e | e | e | e | e | e | e | e
  · exact nQ hx hQ0 e
  · exact nQ hx hQ1 e
  · exact nQ hw hQ0 e
  · exact nQ hw hQ1 e
  · exact hx (n0 x e.symm)
  · exact hx (n1 x e.symm)
  · exact hw (n0 w e.symm)
  · exact hw (n1 w e.symm)

/-- x ∉ Q with G-neighbours a ≠ b joined by a 7-vertex path inside Q gives a C8 -/
theorem deg9_p7 (G : SimpleGraph V) (Q : Finset V) (x a b : V) (hx : x ∉ Q) (ha : G.Adj x a) (hb : G.Adj x b)
    (p : List V) (hp : PathIn G Q 7 a b p) : cycleGraph 8 ⊑ G := by
  obtain ⟨lp, ndp, wp, h0, h1, sp⟩ := hp
  have hne : p ≠ [] := by rintro rfl; simp at h0
  refine c8_of_list G (x :: p) (by simp [lp]) ?_ ?_ x b (by simp) ?_ hb.symm
  · exact List.nodup_cons.2 ⟨fun hm => hx (sp x hm), ndp⟩
  · match p, h0, wp with
    | c :: t, h0, wp =>
      simp only [List.head?_cons, Option.some.injEq] at h0
      subst h0
      exact ⟨ha, wp⟩
  · rw [List.getLast?_cons, h1]; rfl

end K4D9B
end
