module

public import K4D9A.Rules

/-!
K4D9A.Paths — gate 0A rules P5_Pair, P5P4_Pair, P4_Edge (GATE0A.md §1, rules 3–5) as Mathlib graph lemmas
(native, Neon review pending).
* `P5O G W s x y v` / `P4O G W s x y v1 v2` are path oracles: for every `A ⊆ W` with `|A| ≤ s` there is an x–y path on
  5 (resp. 4) vertices avoiding `A` and `v` (resp. `v1`, `v2`). `o5_*` / `o4_0` build them from (U ∪ W)-patterns with
  0, 1 or 2 W-connectors (a connector set needs ≥ s + i elements, as in GATE0A's slack condition).
* `p5pair`, `p5p4pair`, `p4edge` are the rules; the case analysis (α distinct realizers, β collapse with strong-clique
  forced W–W edges, γ one side empty) is that of GATE0A §1.
-/

@[expose] public section
namespace K4D9A
open SimpleGraph K4D10M

variable {V : Type*} [DecidableEq V]

def P5O (G : SimpleGraph V) (W : Finset V) (s : ℕ) (x y v : V) : Prop :=
  ∀ A : Finset V, A ⊆ W → A.card ≤ s → ∃ p1 p2 p3 : V, G.Adj x p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 p3 ∧ G.Adj p3 y ∧
    [x, p1, p2, p3, y].Nodup ∧ ∀ t ∈ [x, p1, p2, p3, y], t ∉ A ∧ t ≠ v

def P4O (G : SimpleGraph V) (W : Finset V) (s : ℕ) (x y v1 v2 : V) : Prop :=
  ∀ A : Finset V, A ⊆ W → A.card ≤ s → ∃ p1 p2 : V, G.Adj x p1 ∧ G.Adj p1 p2 ∧ G.Adj p2 y ∧
    [x, p1, p2, y].Nodup ∧ ∀ t ∈ [x, p1, p2, y], t ∉ A ∧ t ≠ v1 ∧ t ≠ v2

theorem P5O.rev {G : SimpleGraph V} {W : Finset V} {s : ℕ} {x y v : V} (h : P5O G W s x y v) : P5O G W s y x v := by
  intro A hA hs
  obtain ⟨p1, p2, p3, e1, e2, e3, e4, hnd, hav⟩ := h A hA hs
  refine ⟨p3, p2, p1, e4.symm, e3.symm, e2.symm, e1.symm, ?_, fun t ht => hav t ?_⟩
  · have := List.nodup_reverse.2 hnd; simpa using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢; tauto

theorem P4O.rev {G : SimpleGraph V} {W : Finset V} {s : ℕ} {x y v1 v2 : V} (h : P4O G W s x y v1 v2) :
    P4O G W s y x v1 v2 := by
  intro A hA hs
  obtain ⟨p1, p2, e1, e2, e3, hnd, hav⟩ := h A hA hs
  refine ⟨p2, p1, e3.symm, e2.symm, e1.symm, ?_, fun t ht => hav t ?_⟩
  · have := List.nodup_reverse.2 hnd; simpa using this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht ⊢; tauto

theorem P4O.swap {G : SimpleGraph V} {W : Finset V} {s : ℕ} {x y v1 v2 : V} (h : P4O G W s x y v1 v2) :
    P4O G W s x y v2 v1 := fun A hA hs => by
  obtain ⟨p1, p2, e1, e2, e3, hnd, hav⟩ := h A hA hs
  exact ⟨p1, p2, e1, e2, e3, hnd, fun t ht => ⟨(hav t ht).1, (hav t ht).2.2, (hav t ht).2.1⟩⟩

theorem pick {X S : Finset V} (h : S.card < X.card) : ∃ w ∈ X, w ∉ S := by
  by_contra hc
  push Not at hc
  have := Finset.card_le_card (fun w hw => hc w hw : X ⊆ S)
  omega

theorem sub2 {W : Finset V} {a b : V} (ha : a ∈ W) (hb : b ∈ W) : ({a, b} : Finset V) ⊆ W := by
  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption

theorem sub3 {W : Finset V} {a b c : V} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) : ({a, b, c} : Finset V) ⊆ W := by
  intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption

theorem av2 {a b t v : V} (h : t ∉ ({a, b} : Finset V) ∧ t ≠ v) : t ≠ a ∧ t ≠ b ∧ t ≠ v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem av3 {a b c t v : V} (h : t ∉ ({a, b, c} : Finset V) ∧ t ≠ v) : t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩

theorem av2' {a b t v1 v2 : V} (h : t ∉ ({a, b} : Finset V) ∧ t ≠ v1 ∧ t ≠ v2) :
    t ≠ a ∧ t ≠ b ∧ t ≠ v1 ∧ t ≠ v2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

theorem av3' {a b c t v1 v2 : V} (h : t ∉ ({a, b, c} : Finset V) ∧ t ≠ v1 ∧ t ≠ v2) :
    t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ v1 ∧ t ≠ v2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1, h.2.2⟩

theorem nW {W : Finset V} {x w : V} (hx : x ∉ W) (hw : w ∈ W) : x ≠ w := fun e => hx (e ▸ hw)

/-- strong-clique forcing: C-edges vw, xa with v ≁ x, v ≁ a, w ≁ x (and all distinct) force w ~ a -/
theorem sc_force {G C : SimpleGraph V} (hsc : SC G C) {v w x a : V} (h1 : C.Adj v w) (h2 : C.Adj x a)
    (d1 : v ≠ x) (d2 : v ≠ a) (d3 : w ≠ x) (d4 : w ≠ a) (n1 : ¬ G.Adj v x) (n2 : ¬ G.Adj v a)
    (n3 : ¬ G.Adj w x) : G.Adj w a := by
  rcases hsc.2 v w x a h1 h2 with h | h | h | h | h | h | h | h
  exacts [absurd h d1, absurd h d2, absurd h d3, absurd h d4, absurd h n1, absurd h n2, absurd h n3, h]

macro "nd8" : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
  first | assumption | exact Ne.symm ‹_›))

macro "nd5" : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | exact Ne.symm ‹_›))

macro "nd4" : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> first | assumption | exact Ne.symm ‹_›))

/-! ### path oracles from (U ∪ W)-patterns -/

section oracles
variable (G : SimpleGraph V) (W : Finset V) (s : ℕ)

/-- 0 connectors: x p1 p2 p3 y all outside W -/
theorem o5_0 (x p1 p2 p3 y v : V) (hx : x ∉ W) (h1 : p1 ∉ W) (h2 : p2 ∉ W) (h3 : p3 ∉ W) (hy : y ∉ W)
    (e1 : G.Adj x p1) (e2 : G.Adj p1 p2) (e3 : G.Adj p2 p3) (e4 : G.Adj p3 y)
    (hnd : [x, p1, p2, p3, y].Nodup) (hv : ∀ t ∈ [x, p1, p2, p3, y], t ≠ v) : P5O G W s x y v := by
  intro A hA _
  refine ⟨p1, p2, p3, e1, e2, e3, e4, hnd, fun t ht => ⟨fun h => ?_, hv t ht⟩⟩
  have hW := hA h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> contradiction

/-- 1 connector first: x − c − p − q − y, c ∈ R ⊆ W ∩ N(x) ∩ N(p), |R| ≥ s + 1 -/
theorem o5_1e (x p q y v : V) (hx : x ∉ W) (hp : p ∉ W) (hq : q ∉ W) (hy : y ∉ W)
    (R : Finset V) (hR : ∀ c ∈ R, c ∈ W ∧ G.Adj x c ∧ G.Adj c p) (hRc : s + 1 ≤ R.card)
    (e2 : G.Adj p q) (e3 : G.Adj q y) (hnd : [x, p, q, y].Nodup) (hv : ∀ t ∈ [x, p, q, y], t ≠ v)
    (hvW : v ∉ W) : P5O G W s x y v := by
  intro A hA hs
  obtain ⟨c, hc, hcA⟩ := pick (X := R) (S := A) (by omega)
  obtain ⟨cW, cx, cp⟩ := hR c hc
  have f1 := nW hx cW; have f2 := nW hp cW; have f3 := nW hq cW; have f4 := nW hy cW; have f5 := nW hvW cW
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  refine ⟨c, p, q, cx, cp, e2, e3, by nd5, fun t ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => hx (hA h), hv _ (by simp)⟩
  · exact ⟨hcA, Ne.symm f5⟩
  · exact ⟨fun h => hp (hA h), hv _ (by simp)⟩
  · exact ⟨fun h => hq (hA h), hv _ (by simp)⟩
  · exact ⟨fun h => hy (hA h), hv _ (by simp)⟩

/-- 1 connector in the middle: x − p − c − q − y -/
theorem o5_1m (x p q y v : V) (hx : x ∉ W) (hp : p ∉ W) (hq : q ∉ W) (hy : y ∉ W)
    (R : Finset V) (hR : ∀ c ∈ R, c ∈ W ∧ G.Adj p c ∧ G.Adj c q) (hRc : s + 1 ≤ R.card)
    (e1 : G.Adj x p) (e3 : G.Adj q y) (hnd : [x, p, q, y].Nodup) (hv : ∀ t ∈ [x, p, q, y], t ≠ v)
    (hvW : v ∉ W) : P5O G W s x y v := by
  intro A hA hs
  obtain ⟨c, hc, hcA⟩ := pick (X := R) (S := A) (by omega)
  obtain ⟨cW, cp, cq⟩ := hR c hc
  have f1 := nW hx cW; have f2 := nW hp cW; have f3 := nW hq cW; have f4 := nW hy cW; have f5 := nW hvW cW
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  refine ⟨p, c, q, e1, cp, cq, e3, by nd5, fun t ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => hx (hA h), hv _ (by simp)⟩
  · exact ⟨fun h => hp (hA h), hv _ (by simp)⟩
  · exact ⟨hcA, Ne.symm f5⟩
  · exact ⟨fun h => hq (hA h), hv _ (by simp)⟩
  · exact ⟨fun h => hy (hA h), hv _ (by simp)⟩

/-- 2 connectors: x − c1 − p − c2 − y, |R1| ≥ s + 1, |R2| ≥ s + 2 -/
theorem o5_2 (x p y v : V) (hx : x ∉ W) (hp : p ∉ W) (hy : y ∉ W)
    (R1 R2 : Finset V) (hR1 : ∀ c ∈ R1, c ∈ W ∧ G.Adj x c ∧ G.Adj c p) (hR2 : ∀ c ∈ R2, c ∈ W ∧ G.Adj p c ∧ G.Adj c y)
    (h1 : s + 1 ≤ R1.card) (h2 : s + 2 ≤ R2.card)
    (d1 : x ≠ p) (d2 : x ≠ y) (d3 : p ≠ y) (hv1 : x ≠ v) (hv2 : p ≠ v) (hv3 : y ≠ v) (hvW : v ∉ W) :
    P5O G W s x y v := by
  intro A hA hs
  obtain ⟨c, hc, hcA⟩ := pick (X := R1) (S := A) (by omega)
  obtain ⟨cW, cx, cp⟩ := hR1 c hc
  obtain ⟨e, he, heA⟩ := pick (X := R2) (S := insert c A) (by have := Finset.card_insert_le c A; omega)
  obtain ⟨eW, ep, ey⟩ := hR2 e he
  have hec : e ≠ c := fun h => heA (h ▸ Finset.mem_insert_self _ _)
  have heA' : e ∉ A := fun h => heA (Finset.mem_insert_of_mem h)
  have f1 := nW hx cW; have f2 := nW hp cW; have f4 := nW hy cW; have f5 := nW hvW cW
  have g1 := nW hx eW; have g2 := nW hp eW; have g4 := nW hy eW; have g5 := nW hvW eW
  refine ⟨c, p, e, cx, cp, ep, ey, by nd5, fun t ht => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => hx (hA h), hv1⟩
  · exact ⟨hcA, Ne.symm f5⟩
  · exact ⟨fun h => hp (hA h), hv2⟩
  · exact ⟨heA', Ne.symm g5⟩
  · exact ⟨fun h => hy (hA h), hv3⟩

/-- 0 connectors, 4 vertices -/
theorem o4_0 (x p1 p2 y v1 v2 : V) (hx : x ∉ W) (h1 : p1 ∉ W) (h2 : p2 ∉ W) (hy : y ∉ W)
    (e1 : G.Adj x p1) (e2 : G.Adj p1 p2) (e3 : G.Adj p2 y)
    (hnd : [x, p1, p2, y].Nodup) (hv : ∀ t ∈ [x, p1, p2, y], t ≠ v1 ∧ t ≠ v2) : P4O G W s x y v1 v2 := by
  intro A hA _
  refine ⟨p1, p2, e1, e2, e3, hnd, fun t ht => ⟨fun h => ?_, hv t ht⟩⟩
  have hW := hA h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> contradiction

end oracles

/-! ### the rules -/

section rules
variable (G C : SimpleGraph V) [DecidableRel G.Adj]

/-- α with a P5: v − a − x − P5 − y − b − v -/
theorem alpha5 (W : Finset V) (s : ℕ) (hs : 2 ≤ s) (v a x y b : V) (hO : P5O G W s x y v) (hvW : v ∉ W)
    (ha : a ∈ W) (hb : b ∈ W) (hab : a ≠ b) (hva : G.Adj v a) (hxa : G.Adj x a) (hyb : G.Adj y b)
    (hvb : G.Adj v b) : cycleGraph 8 ⊑ G := by
  obtain ⟨p1, p2, p3, e1, e2, e3, e4, hnd, hav⟩ := hO {a, b} (sub2 ha hb) (le_trans (Finset.card_le_two) hs)
  obtain ⟨x1, x2, x3⟩ := av2 (hav x (by simp)); obtain ⟨q1, q2, q3⟩ := av2 (hav p1 (by simp))
  obtain ⟨r1, r2, r3⟩ := av2 (hav p2 (by simp)); obtain ⟨t1, t2, t3⟩ := av2 (hav p3 (by simp))
  obtain ⟨y1, y2, y3⟩ := av2 (hav y (by simp))
  have k1 := nW hvW ha; have k2 := nW hvW hb
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
  exact c8_list G v a x p1 p2 p3 y b (by nd8) hva hxa.symm e1 e2 e3 e4 hyb hvb.symm

/-- β with a P5: R_x ∪ R_y ⊆ {z}; w ∈ X_v, a ∈ X_x, b ∈ X_y outside {z}; w − a − x − P5 − y − b − w -/
theorem beta5 (hsc : SC G C) (W : Finset V) (s : ℕ) (hs : 3 ≤ s) (v x y z : V) (hO : P5O G W s x y v)
    (hvW : v ∉ W) (hxW : x ∉ W) (hyW : y ∉ W) (dvx : v ≠ x) (dvy : v ≠ y)
    (nvx : ¬ G.Adj v x) (nvy : ¬ G.Adj v y)
    (hzx : ∀ t ∈ W, G.Adj v t → G.Adj x t → t = z) (hzy : ∀ t ∈ W, G.Adj v t → G.Adj y t → t = z)
    (Xv Xx Xy : Finset V) (hXv : ∀ w ∈ Xv, C.Adj v w ∧ w ∈ W) (hXx : ∀ w ∈ Xx, C.Adj x w ∧ w ∈ W)
    (hXy : ∀ w ∈ Xy, C.Adj y w ∧ w ∈ W) (cv : 2 ≤ Xv.card) (cx : 2 ≤ Xx.card) (cy : 3 ≤ Xy.card) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨w, hw, hwz⟩ := exists_ne1 Xv (by omega) z
  obtain ⟨a, ha, haz⟩ := exists_ne1 Xx (by omega) z
  obtain ⟨b, hb, hbz, hba⟩ := exists_ne2 Xy (by omega) z a
  obtain ⟨Cw, wW⟩ := hXv w hw; obtain ⟨Ca, aW⟩ := hXx a ha; obtain ⟨Cb, bW⟩ := hXy b hb
  have Gw := hsc.1 Cw; have Ga := hsc.1 Ca; have Gb := hsc.1 Cb
  have nwx : ¬ G.Adj w x := fun h => hwz (hzx w wW Gw h.symm)
  have nwy : ¬ G.Adj w y := fun h => hwz (hzy w wW Gw h.symm)
  have nva : ¬ G.Adj v a := fun h => haz (hzx a aW h Ga)
  have nvb : ¬ G.Adj v b := fun h => hbz (hzy b bW h Gb)
  have dwa : w ≠ a := fun e => nwx (e ▸ Ga.symm)
  have dwb : w ≠ b := fun e => nwy (e ▸ Gb.symm)
  have k1 := nW hvW aW; have k2 := nW hvW bW; have k3 := nW hxW wW; have k4 := nW hyW wW
  have wa := sc_force hsc Cw Ca dvx k1 (Ne.symm k3) dwa nvx nva nwx
  have wb := sc_force hsc Cw Cb dvy k2 (Ne.symm k4) dwb nvy nvb nwy
  obtain ⟨p1, p2, p3, e1, e2, e3, e4, hnd, hav⟩ := hO {w, a, b} (sub3 wW aW bW) (le_trans Finset.card_le_three hs)
  obtain ⟨x1, x2, x3, -⟩ := av3 (hav x (by simp)); obtain ⟨q1, q2, q3, -⟩ := av3 (hav p1 (by simp))
  obtain ⟨r1, r2, r3, -⟩ := av3 (hav p2 (by simp)); obtain ⟨t1, t2, t3, -⟩ := av3 (hav p3 (by simp))
  obtain ⟨y1, y2, y3, -⟩ := av3 (hav y (by simp))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
  exact c8_list G w a x p1 p2 p3 y b (by nd8) wa Ga.symm e1 e2 e3 e4 Gb wb.symm

/-- γ with a P4: R_x = ∅, b ∈ R_y; w ∈ X_v − {b}, a ∈ X_x; v − b − y − P4 − x − a − w − v -/
theorem gamma4 (hsc : SC G C) (W : Finset V) (s : ℕ) (hs : 3 ≤ s) (v x y b : V) (hO : P4O G W s y x v v)
    (hvW : v ∉ W) (hxW : x ∉ W) (hyW : y ∉ W) (dvx : v ≠ x) (nvx : ¬ G.Adj v x)
    (hRx : ∀ t ∈ W, G.Adj v t → ¬ G.Adj x t) (bW : b ∈ W) (Gvb : G.Adj v b) (Gyb : G.Adj y b)
    (Xv Xx : Finset V) (hXv : ∀ w ∈ Xv, C.Adj v w ∧ w ∈ W) (hXx : ∀ w ∈ Xx, C.Adj x w ∧ w ∈ W)
    (cv : 2 ≤ Xv.card) (cx : 1 ≤ Xx.card) : cycleGraph 8 ⊑ G := by
  obtain ⟨w, hw, hwb⟩ := exists_ne1 Xv (by omega) b
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < Xx.card)
  obtain ⟨Cw, wW⟩ := hXv w hw; obtain ⟨Ca, aW⟩ := hXx a ha
  have Gw := hsc.1 Cw; have Ga := hsc.1 Ca
  have nwx : ¬ G.Adj w x := fun h => hRx w wW Gw h.symm
  have nva : ¬ G.Adj v a := fun h => hRx a aW h Ga
  have nbx : ¬ G.Adj x b := hRx b bW Gvb
  have dwa : w ≠ a := fun e => nwx (e ▸ Ga.symm)
  have dab : a ≠ b := fun e => nbx (e ▸ Ga)
  have k1 := nW hvW aW; have k2 := nW hvW bW; have k3 := nW hxW wW; have k4 := nW hyW wW
  have k5 := nW hvW wW; have k6 := nW hxW aW; have k7 := nW hyW aW; have k8 := nW hxW bW; have k9 := nW hyW bW
  have wa := sc_force hsc Cw Ca dvx k1 (Ne.symm k3) dwa nvx nva nwx
  obtain ⟨p1, p2, e1, e2, e3, hnd, hav⟩ := hO {b, w, a} (sub3 bW wW aW) (le_trans Finset.card_le_three hs)
  obtain ⟨y1, y2, y3, y4, -⟩ := av3' (hav y (by simp)); obtain ⟨q1, q2, q3, q4, -⟩ := av3' (hav p1 (by simp))
  obtain ⟨r1, r2, r3, r4, -⟩ := av3' (hav p2 (by simp)); obtain ⟨x1, x2, x3, x4, -⟩ := av3' (hav x (by simp))
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  exact c8_list G v b y p1 p2 x a w (by nd8) Gvb Gyb.symm e1 e2 e3 Ga wa.symm Gw.symm

/-- **P5_Pair** (m_v, m_x, m_y ≥ 3, a P5(x, y) avoiding v with slack 3) -/
theorem p5pair (hsc : SC G C) (W : Finset V) (v x y : V) (hO : P5O G W 3 x y v)
    (hvW : v ∉ W) (hxW : x ∉ W) (hyW : y ∉ W) (dvx : v ≠ x) (dvy : v ≠ y)
    (nvx : ¬ G.Adj v x) (nvy : ¬ G.Adj v y)
    (Xv Xx Xy : Finset V) (hXv : ∀ w ∈ Xv, C.Adj v w ∧ w ∈ W) (hXx : ∀ w ∈ Xx, C.Adj x w ∧ w ∈ W)
    (hXy : ∀ w ∈ Xy, C.Adj y w ∧ w ∈ W) (cv : 3 ≤ Xv.card) (cx : 3 ≤ Xx.card) (cy : 3 ≤ Xy.card) :
    cycleGraph 8 ⊑ G := by
  by_contra hfree
  have Rx := sl_cn G C hsc W v x dvx nvx Xv Xx hXv hXx hfree
  have Ry := sl_cn G C hsc W v y dvy nvy Xv Xy hXv hXy hfree
  obtain ⟨a0, ha0⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W v x).card)
  obtain ⟨b0, hb0⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W v y).card)
  by_cases hα : ∃ a ∈ CN G W v x, ∃ b ∈ CN G W v y, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hα
    rw [mem_CN] at ha hb
    exact hfree (alpha5 G W 3 (by omega) v a x y b hO hvW ha.1 hb.1 hab ha.2.1 ha.2.2 hb.2.2 hb.2.1)
  · push Not at hα
    have e0 := hα a0 ha0 b0 hb0
    exact hfree (beta5 G C hsc W 3 le_rfl v x y b0 hO hvW hxW hyW dvx dvy nvx nvy
      (fun t ht h1 h2 => hα t ((mem_CN G).2 ⟨ht, h1, h2⟩) b0 hb0)
      (fun t ht h1 h2 => (hα a0 ha0 t ((mem_CN G).2 ⟨ht, h1, h2⟩)).symm.trans e0)
      Xv Xx Xy hXv hXx hXy (by omega) (by omega) cy)

/-- **P5P4_Pair** (m_v ≥ 2, m_x ≥ 2, m_y ≥ 3; a P5(x, y) and a P4(x, y), both avoiding v, slack 3) -/
theorem p5p4pair (hsc : SC G C) (W : Finset V) (v x y : V) (hO5 : P5O G W 3 x y v) (hO4 : P4O G W 3 x y v v)
    (hvW : v ∉ W) (hxW : x ∉ W) (hyW : y ∉ W) (dvx : v ≠ x) (dvy : v ≠ y)
    (nvx : ¬ G.Adj v x) (nvy : ¬ G.Adj v y)
    (Xv Xx Xy : Finset V) (hXv : ∀ w ∈ Xv, C.Adj v w ∧ w ∈ W) (hXx : ∀ w ∈ Xx, C.Adj x w ∧ w ∈ W)
    (hXy : ∀ w ∈ Xy, C.Adj y w ∧ w ∈ W) (cv : 2 ≤ Xv.card) (cx : 2 ≤ Xx.card) (cy : 3 ≤ Xy.card) :
    cycleGraph 8 ⊑ G := by
  by_cases hα : ∃ a ∈ CN G W v x, ∃ b ∈ CN G W v y, a ≠ b
  · obtain ⟨a, ha, b, hb, hab⟩ := hα
    rw [mem_CN] at ha hb
    exact alpha5 G W 3 (by omega) v a x y b hO5 hvW ha.1 hb.1 hab ha.2.1 ha.2.2 hb.2.2 hb.2.1
  push Not at hα
  by_cases hx : ∃ a0, a0 ∈ CN G W v x
  · obtain ⟨a0, ha0⟩ := hx
    by_cases hy : ∃ b0, b0 ∈ CN G W v y
    · obtain ⟨b0, hb0⟩ := hy
      have e0 := hα a0 ha0 b0 hb0
      exact beta5 G C hsc W 3 le_rfl v x y b0 hO5 hvW hxW hyW dvx dvy nvx nvy
        (fun t ht h1 h2 => hα t ((mem_CN G).2 ⟨ht, h1, h2⟩) b0 hb0)
        (fun t ht h1 h2 => (hα a0 ha0 t ((mem_CN G).2 ⟨ht, h1, h2⟩)).symm.trans e0)
        Xv Xx Xy hXv hXx hXy cv cx cy
    · push Not at hy
      obtain ⟨a0W, Gva, Gxa⟩ := (mem_CN G).1 ha0
      -- R_y = ∅: v − a0 − x − P4 − y − b − w − v
      exact gamma4 G C hsc W 3 le_rfl v y x a0 hO4 hvW hyW hxW dvy nvy
        (fun t ht h1 h2 => hy t ((mem_CN G).2 ⟨ht, h1, h2⟩)) a0W Gva Gxa Xv Xy hXv hXy cv (by omega)
  · push Not at hx
    by_cases hy : ∃ b0, b0 ∈ CN G W v y
    · obtain ⟨b0, hb0⟩ := hy
      obtain ⟨b0W, Gvb, Gyb⟩ := (mem_CN G).1 hb0
      exact gamma4 G C hsc W 3 le_rfl v x y b0 hO4.rev hvW hxW hyW dvx nvx
        (fun t ht h1 h2 => hx t ((mem_CN G).2 ⟨ht, h1, h2⟩)) b0W Gvb Gyb Xv Xx hXv hXx cv (by omega)
    · push Not at hy
      exact beta5 G C hsc W 3 le_rfl v x y v hO5 hvW hxW hyW dvx dvy nvx nvy
        (fun t ht h1 h2 => absurd ((mem_CN G).2 ⟨ht, h1, h2⟩) (hx t))
        (fun t ht h1 h2 => absurd ((mem_CN G).2 ⟨ht, h1, h2⟩) (hy t))
        Xv Xx Xy hXv hXx hXy cv cx cy

/-- P4_Edge β (no path): R1, R2 ⊆ {z}, |X_{a2}| ≥ 4: v1 − w1 − p1 − a1 − a2 − p2 − w2 − v2 − v1 -/
theorem p4e_beta (hsc : SC G C) (W : Finset V) (v1 v2 a1 a2 z : V)
    (h1 : v1 ∉ W) (h2 : v2 ∉ W) (h3 : a1 ∉ W) (h4 : a2 ∉ W)
    (d1 : v1 ≠ v2) (d2 : v1 ≠ a1) (d3 : v1 ≠ a2) (d4 : v2 ≠ a1) (d5 : v2 ≠ a2) (d6 : a1 ≠ a2)
    (ev : G.Adj v1 v2) (ea : G.Adj a1 a2) (n1 : ¬ G.Adj v1 a1) (n2 : ¬ G.Adj v2 a2)
    (hz1 : ∀ t ∈ W, G.Adj v1 t → G.Adj a1 t → t = z) (hz2 : ∀ t ∈ W, G.Adj v2 t → G.Adj a2 t → t = z)
    (X1 X2 Y1 Y2 : Finset V) (hX1 : ∀ w ∈ X1, C.Adj v1 w ∧ w ∈ W) (hX2 : ∀ w ∈ X2, C.Adj v2 w ∧ w ∈ W)
    (hY1 : ∀ w ∈ Y1, C.Adj a1 w ∧ w ∈ W) (hY2 : ∀ w ∈ Y2, C.Adj a2 w ∧ w ∈ W)
    (c1 : 2 ≤ X1.card) (c2 : 3 ≤ X2.card) (c3 : 3 ≤ Y1.card) (c4 : 4 ≤ Y2.card) : cycleGraph 8 ⊑ G := by
  obtain ⟨w1, hw1, w1z⟩ := exists_ne1 X1 (by omega) z
  obtain ⟨w2, hw2, w2z, w21⟩ := exists_ne2 X2 (by omega) z w1
  obtain ⟨p1, hp1, p1z, p1w⟩ := exists_ne2 Y1 (by omega) z w2
  obtain ⟨p2, hp2, p2z, p2w, p21⟩ := exists_ne3 Y2 (by omega) z w1 p1
  obtain ⟨Cw1, w1W⟩ := hX1 w1 hw1; obtain ⟨Cw2, w2W⟩ := hX2 w2 hw2
  obtain ⟨Cp1, p1W⟩ := hY1 p1 hp1; obtain ⟨Cp2, p2W⟩ := hY2 p2 hp2
  have G1 := hsc.1 Cw1; have G2 := hsc.1 Cw2; have G3 := hsc.1 Cp1; have G4 := hsc.1 Cp2
  have m1 : ¬ G.Adj w1 a1 := fun h => w1z (hz1 w1 w1W G1 h.symm)
  have m2 : ¬ G.Adj v1 p1 := fun h => p1z (hz1 p1 p1W h G3)
  have m3 : ¬ G.Adj w2 a2 := fun h => w2z (hz2 w2 w2W G2 h.symm)
  have m4 : ¬ G.Adj v2 p2 := fun h => p2z (hz2 p2 p2W h G4)
  have f1 : w1 ≠ p1 := fun e => m1 (e ▸ G3.symm)
  have f2 : w2 ≠ p2 := fun e => m3 (e ▸ G4.symm)
  have k1 := nW h1 w1W; have k2 := nW h1 w2W; have k3 := nW h1 p1W; have k4 := nW h1 p2W
  have k5 := nW h2 w1W; have k6 := nW h2 w2W; have k7 := nW h2 p1W; have k8 := nW h2 p2W
  have k9 := nW h3 w1W; have k10 := nW h3 w2W; have k11 := nW h3 p1W; have k12 := nW h3 p2W
  have k13 := nW h4 w1W; have k14 := nW h4 w2W; have k15 := nW h4 p1W; have k16 := nW h4 p2W
  have s1 := sc_force hsc Cw1 Cp1 d2 k3 (Ne.symm k9) f1 n1 m2 m1
  have s2 := sc_force hsc Cw2 Cp2 d5 k8 (Ne.symm k14) f2 n2 m4 m3
  exact c8_list G v1 w1 p1 a1 a2 p2 w2 v2 (by nd8) G1 s1 G3.symm ea G4 s2.symm G2.symm ev.symm

/-- P4_Edge α: p ∈ R1, q ∈ R2 distinct: v1 − p − a1 − P4 − a2 − q − v2 − v1 -/
theorem p4e_alpha (W : Finset V) (v1 v2 a1 a2 p q : V) (hO : P4O G W 2 a1 a2 v1 v2)
    (h1 : v1 ∉ W) (h2 : v2 ∉ W) (d1 : v1 ≠ v2) (ev : G.Adj v1 v2)
    (pW : p ∈ W) (qW : q ∈ W) (hpq : p ≠ q) (G1 : G.Adj v1 p) (G2 : G.Adj a1 p) (G3 : G.Adj v2 q) (G4 : G.Adj a2 q) :
    cycleGraph 8 ⊑ G := by
  obtain ⟨r1, r2, e1, e2, e3, hnd, hav⟩ := hO {p, q} (sub2 pW qW) Finset.card_le_two
  obtain ⟨x1, x2, x3, x4⟩ := av2' (hav a1 (by simp)); obtain ⟨y1, y2, y3, y4⟩ := av2' (hav r1 (by simp))
  obtain ⟨z1, z2, z3, z4⟩ := av2' (hav r2 (by simp)); obtain ⟨t1, t2, t3, t4⟩ := av2' (hav a2 (by simp))
  have k1 := nW h1 pW; have k2 := nW h1 qW; have k3 := nW h2 pW; have k4 := nW h2 qW
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true,
    not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3⟩, ⟨n4, n5⟩, n6⟩ := hnd
  exact c8_list G v1 p a1 r1 r2 a2 q v2 (by nd8) G1 G2.symm e1 e2 e3 G4 G3.symm ev.symm

/-- **P4_Edge** (all four m ≥ 3, one ≥ 4; a P4(a1, a2) avoiding v1, v2 with slack 2) -/
theorem p4edge (hsc : SC G C) (W : Finset V) (v1 v2 a1 a2 : V) (hO : P4O G W 2 a1 a2 v1 v2)
    (h1 : v1 ∉ W) (h2 : v2 ∉ W) (h3 : a1 ∉ W) (h4 : a2 ∉ W)
    (d1 : v1 ≠ v2) (d2 : v1 ≠ a1) (d3 : v1 ≠ a2) (d4 : v2 ≠ a1) (d5 : v2 ≠ a2) (d6 : a1 ≠ a2)
    (ev : G.Adj v1 v2) (ea : G.Adj a1 a2) (n1 : ¬ G.Adj v1 a1) (n2 : ¬ G.Adj v2 a2)
    (X1 X2 Y1 Y2 : Finset V) (hX1 : ∀ w ∈ X1, C.Adj v1 w ∧ w ∈ W) (hX2 : ∀ w ∈ X2, C.Adj v2 w ∧ w ∈ W)
    (hY1 : ∀ w ∈ Y1, C.Adj a1 w ∧ w ∈ W) (hY2 : ∀ w ∈ Y2, C.Adj a2 w ∧ w ∈ W)
    (c1 : 3 ≤ X1.card) (c2 : 3 ≤ X2.card) (c3 : 3 ≤ Y1.card) (c4 : 3 ≤ Y2.card)
    (c5 : 4 ≤ X1.card ∨ 4 ≤ X2.card ∨ 4 ≤ Y1.card ∨ 4 ≤ Y2.card) : cycleGraph 8 ⊑ G := by
  by_contra hfree
  have R1 := sl_cn G C hsc W v1 a1 d2 n1 X1 Y1 hX1 hY1 hfree
  have R2 := sl_cn G C hsc W v2 a2 d5 n2 X2 Y2 hX2 hY2 hfree
  obtain ⟨p0, hp0⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W v1 a1).card)
  obtain ⟨q0, hq0⟩ := Finset.card_pos.1 (by omega : 0 < (CN G W v2 a2).card)
  by_cases hα : ∃ p ∈ CN G W v1 a1, ∃ q ∈ CN G W v2 a2, p ≠ q
  · obtain ⟨p, hp, q, hq, hpq⟩ := hα
    rw [mem_CN] at hp hq
    exact hfree (p4e_alpha G W v1 v2 a1 a2 p q hO h1 h2 d1 ev hp.1 hq.1 hpq hp.2.1 hp.2.2 hq.2.1 hq.2.2)
  push Not at hα
  have e0 := hα p0 hp0 q0 hq0
  have hz1 : ∀ t ∈ W, G.Adj v1 t → G.Adj a1 t → t = q0 := fun t ht g1 g2 => hα t ((mem_CN G).2 ⟨ht, g1, g2⟩) q0 hq0
  have hz2 : ∀ t ∈ W, G.Adj v2 t → G.Adj a2 t → t = q0 := fun t ht g1 g2 =>
    (hα p0 hp0 t ((mem_CN G).2 ⟨ht, g1, g2⟩)).symm.trans e0
  apply hfree
  rcases c5 with c | c | c | c
  · -- X1 big: relabel (v1, v2, a1, a2) ↦ (a2, a1, v2, v1)
    exact p4e_beta G C hsc W a2 a1 v2 v1 q0 h4 h3 h2 h1 (Ne.symm d6) (Ne.symm d5) (Ne.symm d3) (Ne.symm d4)
      (Ne.symm d2) (Ne.symm d1) ea.symm ev.symm (fun h => n2 h.symm) (fun h => n1 h.symm)
      (fun t ht g1 g2 => hz2 t ht g2 g1) (fun t ht g1 g2 => hz1 t ht g2 g1) Y2 Y1 X2 X1 hY2 hY1 hX2 hX1
      (by omega) c3 c2 c
  · -- X2 big: (v1, v2, a1, a2) ↦ (a1, a2, v1, v2)
    exact p4e_beta G C hsc W a1 a2 v1 v2 q0 h3 h4 h1 h2 d6 (Ne.symm d2) (Ne.symm d4) (Ne.symm d3) (Ne.symm d5)
      d1 ea ev (fun h => n1 h.symm) (fun h => n2 h.symm)
      (fun t ht g1 g2 => hz1 t ht g2 g1) (fun t ht g1 g2 => hz2 t ht g2 g1) Y1 Y2 X1 X2 hY1 hY2 hX1 hX2
      (by omega) c4 c1 c
  · -- Y1 big: (v1, v2, a1, a2) ↦ (v2, v1, a2, a1)
    exact p4e_beta G C hsc W v2 v1 a2 a1 q0 h2 h1 h4 h3 (Ne.symm d1) d5 d4 d3 d2 (Ne.symm d6)
      ev.symm ea.symm n2 n1 hz2 hz1 X2 X1 Y2 Y1 hX2 hX1 hY2 hY1 (by omega) c1 c4 c
  · exact p4e_beta G C hsc W v1 v2 a1 a2 q0 h1 h2 h3 h4 d1 d2 d3 d4 d5 d6 ev ea n1 n2 hz1 hz2
      X1 X2 Y1 Y2 hX1 hX2 hY1 hY2 (by omega) c2 c3 c

end rules
end K4D9A
end
