import MathProofs.ErdosGyarfas.Doubling.Order
import Mathlib.Tactic.Ring

/-!
# Minimal counterexamples: the Ducoffe–Dumitru inputs and the counting identity

Let `G` be a minimal Erdős–Gyárfás counterexample in the sense of Ducoffe and
Dumitru: among counterexamples (`EGIdentification.Counterexample`) it
minimizes the pair (number of vertices, number of edges) lexicographically
(`LexMinimal`). With `H` the vertices of degree at least four (`heavy`), `L`
the vertices of degree three (`cubic`), `L_i` the cubic vertices with exactly
`i` neighbours in `H`, and `E = ∑_{x ∈ H} (deg x - 4)` (`excess`), this file
proves:

* (F1) `heavy_indep`: `H` is independent (Ducoffe–Dumitru, Lemma 3.2(1));
* (F2) `exists_light_nbr`: every vertex has a neighbour outside `H`
  (Lemma 3.2(2)), so a cubic vertex has at most two neighbours in `H`;
* (F3) for the graph `Mg` on `H` (distinct vertices of `H` with a common
  neighbour, which is then a vertex of `L₂`): `Mg_cycle_lift` (a cycle of
  length `m` in `M` gives one of length `2m` in `G`), `Mg_noDyadic` and
  `Mg_degenerate` (Lemma 3.5);
* the counting identity `ℓ + ℓ₂ = ℓ₀ + 4h + E` and `2 ℓ₂ ≤ 2 |E(M)|`;
* `cubic_lower_of_bound`: a certificate bound `D < deficit` on `K`-vertex
  ordered graphs gives `ℓ ≥ 2h + (D + 1) + ℓ₀ + E` whenever `h ≥ K`.

Competitors in `LexMinimal` range over vertex types in the same universe as
`V`, as in `EGIdentification.MinimumOrder`.
-/

namespace EGDoubling

open EGIdentification Finset

open scoped Classical

universe u

noncomputable section

variable {V : Type u}

/-! ## Definitions -/

/-- Degree of `x` in the graph `A` on the vertex roster `xs`. -/
def deg (A : V → V → Prop) (xs : List V) (x : V) : ℕ := (xs.toFinset.filter (A x)).card

/-- A minimal counterexample in the sense of Ducoffe and Dumitru: it minimizes
(number of vertices, number of edges) in lexicographic order among
counterexamples with vertex types in universe `u`. -/
def LexMinimal (A : V → V → Prop) (xs : List V) : Prop :=
  Counterexample A xs ∧ ∀ (W : Type u) (B : W → W → Prop) (ys : List W), Counterexample B ys →
    xs.length < ys.length ∨ (xs.length = ys.length ∧ edgeCount A xs ≤ edgeCount B ys)

/-- `H`: the vertices of degree at least four. -/
def heavy (A : V → V → Prop) (xs : List V) : Finset V :=
  xs.toFinset.filter (fun x => 4 ≤ deg A xs x)

/-- `L`: the vertices of degree three. -/
def cubic (A : V → V → Prop) (xs : List V) : Finset V :=
  xs.toFinset.filter (fun x => deg A xs x = 3)

/-- The number of neighbours of `v` in `H`. -/
def heavyNbrs (A : V → V → Prop) (xs : List V) (v : V) : ℕ := ((heavy A xs).filter (A v)).card

/-- `ℓ₀ = |L₀|`. -/
def ell0 (A : V → V → Prop) (xs : List V) : ℕ :=
  ((cubic A xs).filter (fun v => heavyNbrs A xs v = 0)).card

/-- `ℓ₂ = |L₂|`. -/
def ell2 (A : V → V → Prop) (xs : List V) : ℕ :=
  ((cubic A xs).filter (fun v => heavyNbrs A xs v = 2)).card

/-- `E = ∑_{x ∈ H} (deg x - 4)`. -/
def excess (A : V → V → Prop) (xs : List V) : ℕ := ∑ x ∈ heavy A xs, (deg A xs x - 4)

/-- The graph `M` of (F3): distinct vertices of `H` with a common neighbour.
In a minimal counterexample the common neighbour lies in `L₂` and is unique
(`wit_eq`, `two_ell2_le_arcs`), so this is the simple graph with one edge
`xy` for each `v ∈ L₂` with `N(v) ∩ H = {x, y}`. -/
def Mg (A : V → V → Prop) (xs : List V) (x y : V) : Prop :=
  x ∈ heavy A xs ∧ y ∈ heavy A xs ∧ x ≠ y ∧ ∃ v, A x v ∧ A v y

/-- The edge-deleted graph `A - xy`. -/
def delEdge (A : V → V → Prop) (x y : V) (u w : V) : Prop :=
  A u w ∧ ¬ ((u = x ∧ w = y) ∨ (u = y ∧ w = x))

/-! ## Basic facts -/

section Basic

variable {A : V → V → Prop} {xs : List V}

theorem cx_symm (hc : Counterexample A xs) {x y : V} (h : A x y) : A y x := hc.2.2.2.1 x y h

theorem cx_irrefl (hc : Counterexample A xs) (x : V) : ¬ A x x := hc.2.2.2.2.1 x

theorem cx_mem (hc : Counterexample A xs) (x : V) : x ∈ xs.toFinset :=
  List.mem_toFinset.2 (hc.2.1 x)

theorem cx_ne (hc : Counterexample A xs) {x y : V} (h : A x y) : x ≠ y := by
  intro e; subst e; exact cx_irrefl hc x h

theorem mem_nbrs (hc : Counterexample A xs) {x y : V} :
    y ∈ xs.toFinset.filter (A x) ↔ A x y := by
  rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨cx_mem hc y, h⟩⟩

theorem three_le_deg (hc : Counterexample A xs) (x : V) : 3 ≤ deg A xs x := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hcc⟩ := hc.2.2.2.2.2.1 x
  have : 2 < deg A xs x := Finset.two_lt_card.2 ⟨a, (mem_nbrs hc).2 ha, b, (mem_nbrs hc).2 hb,
    c, (mem_nbrs hc).2 hcc, hab, hac, hbc⟩
  omega

theorem mem_heavy (hc : Counterexample A xs) {x : V} : x ∈ heavy A xs ↔ 4 ≤ deg A xs x := by
  unfold heavy; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨cx_mem hc x, h⟩⟩

theorem mem_cubic (hc : Counterexample A xs) {x : V} : x ∈ cubic A xs ↔ deg A xs x = 3 := by
  unfold cubic; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨cx_mem hc x, h⟩⟩

theorem mem_cubic_iff (hc : Counterexample A xs) {x : V} : x ∈ cubic A xs ↔ x ∉ heavy A xs := by
  rw [mem_cubic hc, mem_heavy hc]; have := three_le_deg hc x; omega

/-- `h + ℓ = n`. -/
theorem card_heavy_add_cubic (hc : Counterexample A xs) :
    (heavy A xs).card + (cubic A xs).card = xs.length := by
  have h := Finset.card_filter_add_card_filter_not (s := xs.toFinset) (fun x => 4 ≤ deg A xs x)
  have e : xs.toFinset.filter (fun x => ¬ 4 ≤ deg A xs x) = cubic A xs := by
    unfold cubic; apply Finset.filter_congr; intro x _; have := three_le_deg hc x; omega
  rw [e, List.toFinset_card_of_nodup hc.1] at h
  exact h

theorem threeNeighbors_of_card {W : Type u} {B : W → W → Prop} {x : W} {T : Finset W}
    (h : 2 < (T.filter (B x)).card) : ThreeNeighbors B x := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  exact ⟨a, b, c, hab, hac, hbc, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2,
    (Finset.mem_filter.1 hc).2⟩

end Basic

/-! ## (F1) and (F2) -/

section DD

variable {A : V → V → Prop} {xs : List V}

/-- (F1), Ducoffe–Dumitru Lemma 3.2(1): `H` is independent. Deleting an edge
between two vertices of degree at least four leaves a counterexample with the
same vertices and fewer edges. -/
theorem heavy_indep (hm : LexMinimal A xs) {x y : V} (hx : x ∈ heavy A xs)
    (hy : y ∈ heavy A xs) : ¬ A x y := by
  intro hxy
  have hc := hm.1
  have hne : x ≠ y := cx_ne hc hxy
  have hfar : ∀ u, u ≠ x → u ≠ y → ∀ w, A u w → delEdge A x y u w := by
    intro u hux huy w h
    refine ⟨h, ?_⟩
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hux h1
    · exact huy h1
  have hend : ∀ u t, (u = x ∧ t = y) ∨ (u = y ∧ t = x) → u ∈ heavy A xs →
      ThreeNeighbors (delEdge A x y) u := by
    intro u t hut hu
    apply threeNeighbors_of_card (T := xs.toFinset)
    have h1 : (xs.toFinset.filter (A u)).erase t ⊆ xs.toFinset.filter (delEdge A x y u) := by
      intro a ha
      rw [Finset.mem_erase, Finset.mem_filter] at ha
      rw [Finset.mem_filter]
      refine ⟨ha.2.1, ha.2.2, ?_⟩
      rintro (⟨h2, h3⟩ | ⟨h2, h3⟩) <;> rcases hut with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact ha.1 (h3.trans h5.symm)
      · exact hne (h2.symm.trans h4)
      · exact hne (h4.symm.trans h2)
      · exact ha.1 (h3.trans h5.symm)
    have h2 := Finset.card_le_card h1
    have h3 := Finset.pred_card_le_card_erase (s := xs.toFinset.filter (A u)) (a := t)
    have h4 := (mem_heavy hc).1 hu
    unfold deg at h4
    omega
  have hdeg : ∀ u, ThreeNeighbors (delEdge A x y) u := by
    intro u
    by_cases hux : u = x
    · exact hend u y (Or.inl ⟨hux, rfl⟩) (hux ▸ hx)
    · by_cases huy : u = y
      · exact hend u x (Or.inr ⟨huy, rfl⟩) (huy ▸ hy)
      · obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hcc⟩ := hc.2.2.2.2.2.1 u
        exact ⟨a, b, c, hab, hac, hbc, hfar u hux huy a ha, hfar u hux huy b hb,
          hfar u hux huy c hcc⟩
  have hcA' : Counterexample (delEdge A x y) xs := by
    refine ⟨hc.1, hc.2.1, hc.2.2.1, fun u w h => ⟨cx_symm hc h.1, ?_⟩, fun u h => cx_irrefl hc u h.1,
      hdeg, fun n hn hcyc => hc.2.2.2.2.2.2 n hn
        (subgraph_cycle (delEdge A x y) A id ⟨fun _ _ h => h, fun _ _ h => h.1⟩ n hcyc)⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.2 (Or.inr ⟨h2, h1⟩)
    · exact h.2 (Or.inl ⟨h2, h1⟩)
  have harcs : arcs (delEdge A x y) xs.toFinset + 2 = arcs A xs.toFinset := by
    unfold arcs
    set F := (xs.toFinset ×ˢ xs.toFinset).filter (fun p => A p.1 p.2) with hF
    have e : (xs.toFinset ×ˢ xs.toFinset).filter (fun p => delEdge A x y p.1 p.2) =
        (F.erase (x, y)).erase (y, x) := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, hF, Finset.mem_filter]
      simp only [delEdge, Finset.mem_product, ne_eq, Prod.mk.injEq]
      tauto
    have m1 : (x, y) ∈ F := by
      rw [hF, Finset.mem_filter, Finset.mem_product]; exact ⟨⟨cx_mem hc x, cx_mem hc y⟩, hxy⟩
    have m2 : (y, x) ∈ F.erase (x, y) := by
      rw [Finset.mem_erase, hF, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun h => hne ?_, ⟨cx_mem hc y, cx_mem hc x⟩, cx_symm hc hxy⟩
      simp only [Prod.mk.injEq] at h
      exact h.2
    have c1 := Finset.card_erase_of_mem m1
    have c2 := Finset.card_erase_of_mem m2
    have p2 := Finset.card_pos.2 ⟨_, m2⟩
    rw [e, c2, c1]
    omega
  rcases hm.2 V (delEdge A x y) xs hcA' with h | ⟨_, h⟩
  · exact absurd h (Nat.lt_irrefl _)
  · unfold edgeCount at h
    omega

/-- (F2), Ducoffe–Dumitru Lemma 3.2(2): every vertex has a neighbour of degree
three. Otherwise deleting the vertex leaves a smaller counterexample. -/
theorem exists_light_nbr (hm : LexMinimal A xs) (v : V) : ∃ u, A v u ∧ u ∉ heavy A xs := by
  by_contra hcon
  push Not at hcon
  have hc := hm.1
  obtain ⟨ys, hnd, hfull, hlen⟩ := single_restricted_roster v xs hc.1 hc.2.1
  let B : Old v v → Old v v → Prop := fun a b => A a.1 b.1
  have hdeg : ∀ a : Old v v, ThreeNeighbors B a := by
    intro a
    have hcard : 2 < ((xs.toFinset.filter (A a.1)).erase v).card := by
      by_cases hav : A a.1 v
      · have h1 := (mem_heavy hc).1 (hcon a.1 (cx_symm hc hav))
        have h2 := Finset.pred_card_le_card_erase (s := xs.toFinset.filter (A a.1)) (a := v)
        unfold deg at h1
        omega
      · rw [Finset.erase_eq_of_notMem (fun h => hav ((mem_nbrs hc).1 h))]
        have := three_le_deg hc a.1
        unfold deg at this
        omega
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 hcard
    rw [Finset.mem_erase, mem_nbrs hc] at hp hq hr
    exact ⟨⟨p, hp.1, hp.1⟩, ⟨q, hq.1, hq.1⟩, ⟨r, hr.1, hr.1⟩,
      fun h => hpq (congrArg Subtype.val h), fun h => hpr (congrArg Subtype.val h),
      fun h => hqr (congrArg Subtype.val h), hp.2, hq.2, hr.2⟩
  have hpos : 0 < ys.length := by
    obtain ⟨a, _, _, _, _, _, ha, _, _⟩ := hc.2.2.2.2.2.1 v
    exact List.length_pos_of_mem (hfull ⟨a, (cx_ne hc ha).symm, (cx_ne hc ha).symm⟩)
  have hcB : Counterexample B ys := ⟨hnd, hfull, hpos, fun a b h => cx_symm hc h,
    fun a h => cx_irrefl hc a.1 h, hdeg, fun n hn hcyc => hc.2.2.2.2.2.2 n hn
      (subgraph_cycle B A (fun a => a.1) ⟨fun a b h => Subtype.ext h, fun a b h => h⟩ n hcyc)⟩
  rcases hm.2 (Old v v) B ys hcB with h | ⟨h, _⟩ <;> omega

/-- A cubic vertex has at most two neighbours in `H`. -/
theorem heavy_nbrs_two (hm : LexMinimal A xs) {v : V} (hv : v ∈ cubic A xs) {a b c : V}
    (ha : A v a) (hb : A v b) (hcc : A v c) (hah : a ∈ heavy A xs) (hbh : b ∈ heavy A xs)
    (hch : c ∈ heavy A xs) : a = b ∨ a = c ∨ b = c := by
  by_contra hne
  push Not at hne
  have hc := hm.1
  obtain ⟨u, hu, hul⟩ := exists_light_nbr hm v
  have hdeg := (mem_cubic hc).1 hv
  have mem : ∀ z, A v z → z ∈ heavy A xs → z ∈ (xs.toFinset.filter (A v)).erase u := by
    intro z hz hzh
    rw [Finset.mem_erase, mem_nbrs hc]
    exact ⟨fun h => hul (h ▸ hzh), hz⟩
  have h1 : 2 < ((xs.toFinset.filter (A v)).erase u).card :=
    Finset.two_lt_card.2 ⟨a, mem a ha hah, b, mem b hb hbh, c, mem c hcc hch,
      hne.1, hne.2.1, hne.2.2⟩
  have h2 := Finset.card_erase_of_mem ((mem_nbrs hc).2 hu)
  unfold deg at hdeg
  omega

theorem heavyNbrs_le_two (hm : LexMinimal A xs) {v : V} (hv : v ∈ cubic A xs) :
    heavyNbrs A xs v ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 h
  rw [Finset.mem_filter] at ha hb hc'
  rcases heavy_nbrs_two hm hv ha.2 hb.2 hc'.2 ha.1 hb.1 hc'.1 with h | h | h
  · exact hab h
  · exact hac h
  · exact hbc h

end DD

/-! ## (F3): the graph `M` on `H` -/

section M

variable {A : V → V → Prop} {xs : List V}

theorem Mg_symm (hc : Counterexample A xs) {x y : V} (h : Mg A xs x y) : Mg A xs y x := by
  obtain ⟨hx, hy, hxy, v, h1, h2⟩ := h
  exact ⟨hy, hx, hxy.symm, v, cx_symm hc h2, cx_symm hc h1⟩

theorem Mg_irrefl (x : V) : ¬ Mg A xs x x := fun h => h.2.2.1 rfl

/-- A common neighbour of the ends of an `M`-edge. -/
def wit (A : V → V → Prop) (xs : List V) (x y : V) : V :=
  if h : Mg A xs x y then Classical.choose h.2.2.2 else x

theorem wit_spec {x y : V} (h : Mg A xs x y) : A x (wit A xs x y) ∧ A (wit A xs x y) y := by
  unfold wit
  rw [dite_eq_left h]
  exact Classical.choose_spec h.2.2.2

theorem wit_not_heavy (hm : LexMinimal A xs) {x y : V} (h : Mg A xs x y) :
    wit A xs x y ∉ heavy A xs :=
  fun hw => heavy_indep hm h.1 hw (wit_spec h).1

/-- Two `M`-edges with the same witness are the same edge. -/
theorem wit_eq (hm : LexMinimal A xs) {a b c d : V} (h1 : Mg A xs a b) (h2 : Mg A xs c d)
    (he : wit A xs a b = wit A xs c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hc := hm.1
  have hv : wit A xs a b ∈ cubic A xs := (mem_cubic_iff hc).2 (wit_not_heavy hm h1)
  have hva : A (wit A xs a b) a := cx_symm hc (wit_spec h1).1
  have hvb : A (wit A xs a b) b := (wit_spec h1).2
  have hvc : A (wit A xs a b) c := by rw [he]; exact cx_symm hc (wit_spec h2).1
  have hvd : A (wit A xs a b) d := by rw [he]; exact (wit_spec h2).2
  have e1 := heavy_nbrs_two hm hv hva hvb hvc h1.1 h1.2.1 h2.1
  have e2 := heavy_nbrs_two hm hv hva hvb hvd h1.1 h1.2.1 h2.2.1
  have n1 := h1.2.2.1
  have n2 := h2.2.2.1
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;>
  first
  | exact absurd e1 n1
  | exact absurd e2 n1
  | exact Or.inl ⟨e1, e2⟩
  | exact Or.inr ⟨e2, e1⟩
  | exact absurd (e1.symm.trans e2) n2

/-- A cycle of length `m` in `M` lifts to a cycle of length `2m` in `G`, by
inserting the witness of each `M`-edge. -/
theorem Mg_cycle_lift (hm : LexMinimal A xs) {m : ℕ} (hcyc : Cycle (Mg A xs) m) :
    Cycle A (2 * m) := by
  obtain ⟨hm3, c, hadj, hclose, hinj⟩ := seq_of_cycle hcyc
  have hidx : ∀ p q, p < m → q ≤ m → c p = c q → p = q ∨ (q = m ∧ p = 0) := by
    intro p q hp hq hpq
    rcases Nat.lt_or_ge q m with hq' | hq'
    · exact Or.inl (hinj p q hp hq' hpq)
    · have : q = m := by omega
      subst this
      exact Or.inr ⟨rfl, hinj p 0 hp (by omega) (hpq.trans hclose)⟩
  let d : ℕ → V := fun i =>
    if i % 2 = 0 then c (i / 2) else wit A xs (c (i / 2)) (c (i / 2 + 1))
  have hd0 : ∀ i, i % 2 = 0 → d i = c (i / 2) := fun i hi => by
    simp only [d]; rw [ite_eq_left hi]
  have hd1 : ∀ i, i % 2 = 1 → d i = wit A xs (c (i / 2)) (c (i / 2 + 1)) := fun i hi => by
    simp only [d]; rw [ite_eq_right (by omega)]
  refine cycle_of_seq (by omega) d ?_ ?_ ?_
  · intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · rw [hd0 i he, hd1 (i+1) (by omega), show (i + 1) / 2 = i / 2 by omega]
      exact (wit_spec (hadj (i / 2) (by omega))).1
    · rw [hd1 i ho, hd0 (i+1) (by omega), show (i + 1) / 2 = i / 2 + 1 by omega]
      exact (wit_spec (hadj (i / 2) (by omega))).2
  · rw [hd0 (2 * m) (by omega), hd0 0 (by omega), show 2 * m / 2 = m by omega, hclose]
  · intro i j hi hj hij
    rcases Nat.mod_two_eq_zero_or_one i with hie | hio <;>
      rcases Nat.mod_two_eq_zero_or_one j with hje | hjo
    · rw [hd0 i hie, hd0 j hje] at hij
      have := hinj (i / 2) (j / 2) (by omega) (by omega) hij
      omega
    · rw [hd0 i hie, hd1 j hjo] at hij
      exact absurd (by rw [← hij]; exact (hadj (i / 2) (by omega)).1)
        (wit_not_heavy hm (hadj (j / 2) (by omega)))
    · rw [hd1 i hio, hd0 j hje] at hij
      exact absurd (by rw [hij]; exact (hadj (j / 2) (by omega)).1)
        (wit_not_heavy hm (hadj (i / 2) (by omega)))
    · rw [hd1 i hio, hd1 j hjo] at hij
      rcases wit_eq hm (hadj (i / 2) (by omega)) (hadj (j / 2) (by omega)) hij with
        ⟨h1, _⟩ | ⟨h1, h2⟩
      · have := hinj (i / 2) (j / 2) (by omega) (by omega) h1
        omega
      · rcases hidx (i / 2) (j / 2 + 1) (by omega) (by omega) h1 with e1 | e1 <;>
          rcases hidx (j / 2) (i / 2 + 1) (by omega) (by omega) h2.symm with e2 | e2 <;>
          omega

/-- (F3): `M` has no cycle whose length is a power of two (at least four). -/
theorem Mg_noDyadic (hm : LexMinimal A xs) : NoDyadic (Mg A xs) := by
  rintro n ⟨k, rfl⟩ hcyc
  exact hm.1.2.2.2.2.2.2 (2 * 2 ^ (k + 2)) ⟨k + 1, by ring⟩ (Mg_cycle_lift hm hcyc)

/-- (F3): `M` is `2`-degenerate. A set `T ⊆ H` on which `M` has minimum degree
three would carry a counterexample with fewer vertices. -/
theorem Mg_degenerate (hm : LexMinimal A xs) : Degenerate2 (Mg A xs) (heavy A xs) := by
  intro T hT hne
  by_contra hcon
  push Not at hcon
  have hc := hm.1
  let W := {x : V // x ∈ T}
  let B : W → W → Prop := fun a b => Mg A xs a.1 b.1
  let ys : List W := T.attach.toList
  have hlen : ys.length = T.card := by
    show T.attach.toList.length = T.card
    rw [Finset.length_toList, Finset.card_attach]
  have hdeg : ∀ a : W, ThreeNeighbors B a := by
    intro a
    obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.1 (hcon a.1 a.2)
    rw [Finset.mem_filter] at hp hq hr
    exact ⟨⟨p, hp.1⟩, ⟨q, hq.1⟩, ⟨r, hr.1⟩, fun h => hpq (congrArg Subtype.val h),
      fun h => hpr (congrArg Subtype.val h), fun h => hqr (congrArg Subtype.val h), hp.2, hq.2,
      hr.2⟩
  have hcB : Counterexample B ys :=
    ⟨Finset.nodup_toList _, fun a => Finset.mem_toList.2 (Finset.mem_attach T a),
      by rw [hlen]; exact Finset.card_pos.2 hne, fun a b h => Mg_symm hc h,
      fun a h => Mg_irrefl a.1 h, hdeg, fun n hn hcyc => Mg_noDyadic hm n hn
        (subgraph_cycle B (Mg A xs) (fun a => a.1) ⟨fun a b h => Subtype.ext h,
          fun a b h => h⟩ n hcyc)⟩
  have hlt : T.card < xs.length := by
    obtain ⟨x, hx⟩ := hne
    have hxh := hT hx
    obtain ⟨a, _, _, _, _, _, ha, _, _⟩ := hc.2.2.2.2.2.1 x
    have hal : a ∈ cubic A xs := (mem_cubic_iff hc).2 (fun h => heavy_indep hm hxh h ha)
    have h1 := card_heavy_add_cubic hc
    have h2 := Finset.card_pos.2 ⟨a, hal⟩
    have h3 := Finset.card_le_card hT
    omega
  rcases hm.2 W B ys hcB with h | ⟨h, _⟩ <;> omega

end M

/-! ## Counting -/

section Count

variable {A : V → V → Prop} {xs : List V}

/-- Counting the edges between `L` and `H` from both sides. -/
theorem sum_heavyNbrs (hm : LexMinimal A xs) :
    ∑ v ∈ cubic A xs, heavyNbrs A xs v = ∑ x ∈ heavy A xs, deg A xs x := by
  have hc := hm.1
  unfold heavyNbrs
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [← Finset.card_filter (fun v => A v x)]
  unfold deg
  congr 1
  ext v
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨-, hvx⟩
    exact ⟨cx_mem hc v, cx_symm hc hvx⟩
  · rintro ⟨-, hxv⟩
    exact ⟨(mem_cubic_iff hc).2 (fun h => heavy_indep hm hx h hxv), cx_symm hc hxv⟩

/-- `∑_{x ∈ H} deg x = 4h + E`. -/
theorem sum_deg_heavy (hc : Counterexample A xs) :
    ∑ x ∈ heavy A xs, deg A xs x = 4 * (heavy A xs).card + excess A xs := by
  unfold excess
  have : ∀ x ∈ heavy A xs, deg A xs x = (deg A xs x - 4) + 4 := fun x hx => by
    have := (mem_heavy hc).1 hx
    omega
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ => rfl)]
  omega

/-- `ℓ + ℓ₂ = ℓ₀ + ∑_{v ∈ L} |N(v) ∩ H|`, from `L = L₀ ∪ L₁ ∪ L₂`. -/
theorem cubic_identity (hm : LexMinimal A xs) :
    (cubic A xs).card + ell2 A xs = ell0 A xs + ∑ v ∈ cubic A xs, heavyNbrs A xs v := by
  unfold ell0 ell2
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  have := heavyNbrs_le_two hm hv
  split_ifs <;> omega

/-- `2 ℓ₂` is at most the number of ordered adjacent pairs of `M`: distinct
vertices of `L₂` have distinct pairs of heavy neighbours, since `G` has no
`4`-cycle. -/
theorem two_ell2_le_arcs (hm : LexMinimal A xs) : 2 * ell2 A xs ≤ arcs (Mg A xs) (heavy A xs) := by
  have hc := hm.1
  set L2 := (cubic A xs).filter (fun v => heavyNbrs A xs v = 2) with hL2
  set P := L2.sigma (fun v => ((heavy A xs).filter (A v)).offDiag) with hP
  have hcard : P.card = 2 * L2.card := by
    rw [hP, Finset.card_sigma, Finset.sum_const_nat (m := 2)]
    · ring
    · intro v hv
      rw [Finset.offDiag_card]
      have := (Finset.mem_filter.1 hv).2
      unfold heavyNbrs at this
      rw [this]
  have hle : P.card ≤ arcs (Mg A xs) (heavy A xs) := by
    unfold arcs
    refine Finset.card_le_card_of_injOn (fun s => s.2) ?_ ?_
    · intro s hs
      rcases s with ⟨v, x, y⟩
      simp only [Finset.mem_coe, hP, Finset.mem_sigma, Finset.mem_offDiag,
        Finset.mem_filter] at hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      obtain ⟨_, ⟨hxH, hvx⟩, ⟨hyH, hvy⟩, hxy⟩ := hs
      exact ⟨⟨hxH, hyH⟩, hxH, hyH, hxy, v, cx_symm hc hvx, hvy⟩
    · intro s hs t hs' heq
      rcases s with ⟨v, x, y⟩
      rcases t with ⟨v', x', y'⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [Finset.mem_coe, hP, Finset.mem_sigma, Finset.mem_offDiag,
        Finset.mem_filter] at hs hs'
      by_contra hvv
      have hvv' : v ≠ v' := fun h => hvv (by subst h; rfl)
      obtain ⟨_, ⟨_, hvx⟩, ⟨_, hvy⟩, hxy⟩ := hs
      obtain ⟨_, ⟨_, hv'x⟩, ⟨_, hv'y⟩, _⟩ := hs'
      have n1 : x ≠ v := (cx_ne hc hvx).symm
      have n2 : x ≠ v' := (cx_ne hc hv'x).symm
      have n3 : v ≠ y := cx_ne hc hvy
      have n4 : y ≠ v' := (cx_ne hc hv'y).symm
      apply hc.2.2.2.2.2.2 4 dyadic_four
      refine ⟨by norm_num, x, [v, y, v'], ⟨cx_symm hc hvx, hvy, cx_symm hc hv'y, hv'x⟩, ?_, rfl⟩
      simp [n1, n2, n3, n4, hxy, hvv']
  have : ell2 A xs = L2.card := rfl
  omega

/-- From a certificate bound: if every valid `K`-vertex ordered graph without
`4`- and `8`-cycles has deficit greater than `D`, then
`ℓ ≥ 2h + (D + 1) + ℓ₀ + E` whenever `h ≥ K`. -/
theorem cubic_lower_of_bound (hm : LexMinimal A xs) {K D : ℕ} (hK0 : 0 < K)
    (hb : ∀ E : ℕ → ℕ → Bool, Valid E K → CFree E K → D < deficit E K)
    (hK : K ≤ (heavy A xs).card) :
    2 * (heavy A xs).card + (D + 1) + ell0 A xs + excess A xs ≤ (cubic A xs).card := by
  have hc := hm.1
  have h1 := cubic_identity hm
  have h2 := sum_heavyNbrs hm
  have h3 := sum_deg_heavy hc
  have h4 := two_ell2_le_arcs hm
  have h5 := arcs_bound_of_deficit hK0 hb (Mg A xs) (heavy A xs) (fun x y h => Mg_symm hc h)
    Mg_irrefl (Mg_degenerate hm) (Mg_noDyadic hm 4 dyadic_four) (Mg_noDyadic hm 8 ⟨1, rfl⟩) hK
  omega

end Count

end

#print axioms card_heavy_add_cubic
#print axioms heavy_indep
#print axioms exists_light_nbr
#print axioms heavyNbrs_le_two
#print axioms Mg_cycle_lift
#print axioms Mg_noDyadic
#print axioms Mg_degenerate
#print axioms cubic_identity
#print axioms two_ell2_le_arcs
#print axioms cubic_lower_of_bound

end EGDoubling
