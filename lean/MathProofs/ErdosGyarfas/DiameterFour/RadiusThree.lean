import MathProofs.ErdosGyarfas.DiameterFour.Basic
import MathProofs.ErdosGyarfas.DiameterFour.NonBacktracking

/-!
# The radius-three theorem (PR #140, `single-hub/RADIUS-THREE.md`)

**Theorem** (`radius_three`). Let `G` be a finite connected simple graph and `h` a vertex with
at least one neighbour, such that every vertex other than `h` has degree three and every vertex
is within distance three of `h`. Then `G` has a simple cycle of length four or eight.

No bound on the degree of `h`, on the diameter, or on triangles is assumed.

The proof re-derives `RADIUS-THREE.md`. Assume there is no `C₄` and no `C₈` (the structure
`RadiusThree.Hyp`). Write `P, Q, R` for the vertices at distance `1, 2, 3` from `h`. Every
`q ∈ Q` has a unique neighbour `lab q ∈ P`, its *label* (`Hyp.lab_spec`, `Hyp.port_unique`); no
three vertices of `Q` share a label (`Hyp.lab_three`); and the *four-edge rule*
`Hyp.four_edge` holds: two vertices of `Q` joined by a simple path of four edges through
vertices at distance at least two have the same label, since otherwise the path and the two
labels close a `C₈` through `h`. Then:

1. `Hyp.no_R2`: no vertex of `R` has two neighbours in `R`. Such vertices are two-regular
   inside `R`; around a cycle of them the labels force one second-layer vertex to meet three
   cycle vertices four steps apart, so the cycle has length four or eight.
2. `Hyp.no_QQ_at_paired`: a second-layer neighbour of a vertex of `R` that has an
   `R`-neighbour has no second-layer neighbour.
3. `Hyp.no_paired`: no vertex of `R` has an `R`-neighbour. The "dual" graph `JAdj` on such
   vertices would be two-regular, and its cycles give a `C₈` or three equal labels.
4. `Hyp.no_R`: `R` is empty.
5. `Hyp.triangle`: every second-layer vertex lies in a triangle of `Q`, whose labels are
   distinct (`Hyp.tri_lab`), and every vertex of `P` has a neighbour in `P` (`Hyp.P_matched`).
6. `Hyp.false_of_hyp`: a triangle of `Q` and the `P`-partners of two of its labels close a
   `C₈`.

Steps 1, 3 and 5 use the cycle lemma `exists_cycle` of `NonBacktracking`.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour

open SimpleGraph

universe u

namespace RadiusThree

/-! ### Period arithmetic -/

theorem period_four_or_eight {L : ℕ} (hL : 3 ≤ L) (hm : 4 % L = 0 ∨ 8 % L = 0) :
    L = 4 ∨ L = 8 := by
  rcases hm with hm | hm
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)
    rcases (show L = 3 ∨ L = 4 by omega) with rfl | rfl <;> omega
  · have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hm)
    rcases (show L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem mod_of_coinc {L : ℕ} (h : 0 % L = 4 % L ∨ 0 % L = 8 % L ∨ 4 % L = 8 % L) :
    4 % L = 0 ∨ 8 % L = 0 := by
  rcases h with h | h | h
  · exact Or.inl (by rw [← h, Nat.zero_mod])
  · exact Or.inr (by rw [← h, Nat.zero_mod])
  · exact Or.inl (by simpa using Nat.sub_mod_eq_zero_of_mod_eq h.symm)

theorem period_of_four {L : ℕ} (hL : 3 ≤ L) (h : 4 % L = 0 % L) : L = 4 := by
  rw [Nat.zero_mod] at h
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h)
  rcases (show L = 3 ∨ L = 4 by omega) with rfl | rfl <;> omega

theorem period_of_four_one {L : ℕ} (hL : 3 ≤ L) (h : 4 % L = 1 % L) : L = 3 := by
  have h3 := Nat.sub_mod_eq_zero_of_mod_eq h
  have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
  omega

/-! ### Labels and the auxiliary graphs -/

variable {V : Type u} {G : SimpleGraph V} {h : V}

open Classical in
/-- The *label* of a second-layer vertex `q`: its neighbour at distance one from `h`. -/
noncomputable def lab (G : SimpleGraph V) (h q : V) : V :=
  if hq : ∃ p, G.Adj p q ∧ G.dist h p = 1 then hq.choose else q

/-- `r` is a third-layer vertex with two distinct third-layer neighbours. -/
def IsR2 (G : SimpleGraph V) (h r : V) : Prop :=
  G.dist h r = 3 ∧ ∃ s₁ s₂, s₁ ≠ s₂ ∧ G.dist h s₁ = 3 ∧ G.dist h s₂ = 3 ∧ G.Adj r s₁ ∧ G.Adj r s₂

/-- A *dual* vertex: a second-layer vertex with no second-layer neighbour. -/
def IsDual (G : SimpleGraph V) (h q : V) : Prop :=
  G.dist h q = 2 ∧ ∀ z, G.dist h z = 2 → ¬G.Adj q z

/-- A *paired* vertex: a third-layer vertex with a third-layer neighbour. -/
def IsPaired (G : SimpleGraph V) (h r : V) : Prop :=
  G.dist h r = 3 ∧ ∃ s, G.dist h s = 3 ∧ G.Adj r s

/-- The dual graph `J` on the third layer: distinct `r` and `s` are joined when a dual vertex
is adjacent to both. -/
def JAdj (G : SimpleGraph V) (h r s : V) : Prop :=
  G.dist h r = 3 ∧ G.dist h s = 3 ∧ r ≠ s ∧ ∃ q, IsDual G h q ∧ G.Adj q r ∧ G.Adj q s

open Classical in
/-- A dual vertex adjacent to both `a` and `b`, if there is one. -/
noncomputable def jsel (G : SimpleGraph V) (h a b : V) : V :=
  if hx : ∃ q, IsDual G h q ∧ G.Adj q a ∧ G.Adj q b then hx.choose else a

open Classical in
/-- A second-layer neighbour of `r`, if there is one. -/
noncomputable def qsel (G : SimpleGraph V) (h r : V) : V :=
  if hx : ∃ q, G.dist h q = 2 ∧ G.Adj r q then hx.choose else r

theorem JAdj.symm {r s : V} (hj : JAdj G h r s) : JAdj G h s r := by
  obtain ⟨hr, hs, hne, q, hq, h1, h2⟩ := hj
  exact ⟨hs, hr, hne.symm, q, hq, h2, h1⟩

theorem jsel_spec {a b : V} (hj : JAdj G h a b) :
    IsDual G h (jsel G h a b) ∧ G.Adj (jsel G h a b) a ∧ G.Adj (jsel G h a b) b := by
  obtain ⟨-, -, -, hex⟩ := hj
  unfold jsel
  rw [dite_eq_left hex]
  exact hex.choose_spec

theorem adj_of_dist_one {v : V} (hv : G.dist h v = 1) : G.Adj h v :=
  SimpleGraph.dist_eq_one_iff_adj.mp hv

theorem dist_one_of_adj {v : V} (hv : G.Adj h v) : G.dist h v = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr hv

theorem ne_h_of_pos (G : SimpleGraph V) {v : V} (hv : 0 < G.dist h v) : v ≠ h := by
  rintro rfl
  simp at hv

/-- The hypotheses of the radius-three theorem together with the negation of its conclusion. -/
structure Hyp (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (h : V) : Prop where
  conn : G.Connected
  cubic : ∀ v, v ≠ h → G.degree v = 3
  pos : 0 < G.degree h
  rad : ∀ v, G.dist h v ≤ 3
  no4 : ¬HasCycleOfLength G 4
  no8 : ¬HasCycleOfLength G 8

variable [Fintype V] [DecidableRel G.Adj]

/-- Vertices at different distances from the hub are different. -/
theorem Hyp.ne_of_dist (_ : Hyp G h) {x y : V} (hxy : G.dist h x ≠ G.dist h y) : x ≠ y :=
  fun e => hxy (congrArg (G.dist h) e)

/-- Close a goal `x ≠ y` from a hypothesis, its symmetric form, an adjacency, or two different
distances to the hub (or close a goal `True`). -/
local macro "neq" : tactic => `(tactic| first
  | assumption
  | exact Ne.symm (by assumption)
  | exact SimpleGraph.Adj.ne (by assumption)
  | exact (SimpleGraph.Adj.ne (by assumption)).symm
  | exact Hyp.ne_of_dist ‹Hyp _ _› (by first
      | omega
      | (simp only [SimpleGraph.dist_self] at *; omega))
  | trivial)

/-- Close `l.Nodup` for an explicit list of vertices by `neq` on every pair. -/
local macro "nodup" : tactic => `(tactic| (
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true, not_false_eq_true]
  and_intros
  all_goals neq))

namespace Hyp

variable (H : Hyp G h)
include H

/-! ### Distances and degrees -/

theorem dist_adj {u v : V} (huv : G.Adj u v) : G.dist h v ≤ G.dist h u + 1 :=
  dist_le_dist_add_one_of_adj H.conn h huv

theorem dist_zero {v : V} : G.dist h v = 0 ↔ v = h := by
  rw [(H.conn h v).dist_eq_zero_iff]
  exact eq_comm

theorem parent {v : V} (hv : 0 < G.dist h v) :
    ∃ u, G.Adj u v ∧ G.dist h u + 1 = G.dist h v :=
  exists_parent H.conn h hv

/-- A vertex other than the hub has no neighbours besides three given distinct ones. -/
theorem nbr_cases {v a b c x : V} (hv : v ≠ h) (ha : G.Adj v a) (hb : G.Adj v b)
    (hc : G.Adj v c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hx : G.Adj v x) :
    x = a ∨ x = b ∨ x = c := by
  classical
  by_contra hne
  simp only [not_or] at hne
  obtain ⟨hxa, hxb, hxc⟩ := hne
  have hnd : [a, b, c, x].Nodup := by nodup
  have hsub : [a, b, c, x].toFinset ⊆ G.neighborFinset v := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, SimpleGraph.card_neighborFinset_eq_degree,
    H.cubic v hv] at this
  simp at this

theorem exists_nbrs3 {v : V} (hv : v ≠ h) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c := by
  classical
  have h3 := H.cubic v hv
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_three] at h3
  obtain ⟨a, b, c, hab, hac, hbc, he⟩ := h3
  refine ⟨a, b, c, hab, hac, hbc, ?_, ?_, ?_⟩ <;>
    rw [← SimpleGraph.mem_neighborFinset, he] <;> simp

/-! ### No `C₄`, no `C₈` -/

/-- Two distinct vertices have at most one common neighbour. -/
theorem noC4 {u w x y : V} (huw : u ≠ w) (hxy : x ≠ y) (hux : G.Adj u x) (hxw : G.Adj x w)
    (huy : G.Adj u y) (hyw : G.Adj y w) : False :=
  H.no4 (hasCycleOfLength_four hux hxw hyw.symm huy.symm huw hxy)

theorem noC8 {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V}
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀)
    (hnd : [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup) : False :=
  H.no8 (hasCycleOfLength_eight h01 h12 h23 h34 h45 h56 h67 h70 hnd)

/-! ### Labels -/

theorem lab_spec {q : V} (hq : G.dist h q = 2) :
    G.Adj (lab G h q) q ∧ G.dist h (lab G h q) = 1 := by
  obtain ⟨u, hu, hd⟩ := H.parent (by omega : 0 < G.dist h q)
  have hex : ∃ p, G.Adj p q ∧ G.dist h p = 1 := ⟨u, hu, by omega⟩
  unfold lab
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- A second-layer vertex has a unique neighbour in the first layer. -/
theorem port_unique {q p p' : V} (hq : G.dist h q = 2) (hp : G.dist h p = 1)
    (hp' : G.dist h p' = 1) (hpq : G.Adj p q) (hp'q : G.Adj p' q) : p = p' := by
  by_contra hne
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  exact H.noC4 hne (H.ne_of_dist (by omega)) (adj_of_dist_one hp).symm (adj_of_dist_one hp')
    hpq hp'q.symm

theorem lab_eq {q p : V} (hq : G.dist h q = 2) (hp : G.dist h p = 1) (hpq : G.Adj p q) :
    lab G h q = p :=
  H.port_unique hq (H.lab_spec hq).2 hp (H.lab_spec hq).1 hpq

/-- A first-layer vertex has at most one first-layer neighbour. -/
theorem P_nbr_unique {p a b : V} (hp : G.dist h p = 1) (ha : G.dist h a = 1)
    (hb : G.dist h b = 1) (hpa : G.Adj p a) (hpb : G.Adj p b) : a = b := by
  by_contra hne
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  exact H.noC4 hne (H.ne_of_dist (by omega)) (adj_of_dist_one ha).symm (adj_of_dist_one hb)
    hpa.symm hpb

/-- A first-layer vertex has at most two second-layer neighbours. -/
theorem port_three {p a b c : V} (hp : G.dist h p = 1) (ha : G.dist h a = 2)
    (hb : G.dist h b = 2) (hc : G.dist h c = 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : G.Adj p a) (hpb : G.Adj p b) (hpc : G.Adj p c) : False := by
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  rcases H.nbr_cases (ne_h_of_pos G (by omega)) hpa hpb hpc hab hac hbc
    (adj_of_dist_one hp).symm with e | e | e
  · rw [← e] at ha; omega
  · rw [← e] at hb; omega
  · rw [← e] at hc; omega

/-- Three distinct second-layer vertices never share a label. -/
theorem lab_three {q₁ q₂ q₃ : V} (h1 : G.dist h q₁ = 2) (h2 : G.dist h q₂ = 2)
    (h3 : G.dist h q₃ = 2) (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃)
    (e12 : lab G h q₁ = lab G h q₂) (e13 : lab G h q₁ = lab G h q₃) : False := by
  obtain ⟨a1, d1⟩ := H.lab_spec h1
  obtain ⟨a2, _⟩ := H.lab_spec h2
  obtain ⟨a3, _⟩ := H.lab_spec h3
  rw [← e12] at a2
  rw [← e13] at a3
  exact H.port_three d1 h1 h2 h3 h12 h13 h23 a1 a2 a3

/-! ### The second layer inside `K = Q ∪ R` -/

/-- A second-layer vertex has no three distinct neighbours at distance at least two. -/
theorem Q_K_three {q x y z : V} (hq : G.dist h q = 2) (hx : 2 ≤ G.dist h x)
    (hy : 2 ≤ G.dist h y) (hz : 2 ≤ G.dist h z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hqx : G.Adj q x) (hqy : G.Adj q y) (hqz : G.Adj q z) : False := by
  obtain ⟨al, dl⟩ := H.lab_spec hq
  rcases H.nbr_cases (ne_h_of_pos G (by omega)) hqx hqy hqz hxy hxz hyz al.symm with e | e | e <;>
    rw [e] at dl <;> omega

/-- A second-layer vertex has two distinct neighbours at distance at least two. -/
theorem Q_K_two {q : V} (hq : G.dist h q = 2) :
    ∃ x y, x ≠ y ∧ 2 ≤ G.dist h x ∧ 2 ≤ G.dist h y ∧ G.Adj q x ∧ G.Adj q y := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
    H.exists_nbrs3 (v := q) (ne_h_of_pos G (by omega))
  obtain ⟨al, dl⟩ := H.lab_spec hq
  have port : ∀ x, G.Adj q x → G.dist h x = 1 → x = lab G h q := fun x hx dx =>
    H.port_unique hq dx dl hx.symm al
  have nz : ∀ x, G.Adj q x → G.dist h x ≠ 0 := fun x hx dx => by
    rw [H.dist_zero] at dx
    rw [dx] at hx
    have := dist_one_of_adj hx.symm
    omega
  have na := nz a ha
  have nb := nz b hb
  have nc := nz c hc
  rcases H.nbr_cases (ne_h_of_pos G (by omega)) ha hb hc hab hac hbc al.symm with e | e | e
  · refine ⟨b, c, hbc, ?_, ?_, hb, hc⟩
    · by_contra hlt
      exact hab ((port b hb (by omega)).trans e).symm
    · by_contra hlt
      exact hac ((port c hc (by omega)).trans e).symm
  · refine ⟨a, c, hac, ?_, ?_, ha, hc⟩
    · by_contra hlt
      exact hab ((port a ha (by omega)).trans e)
    · by_contra hlt
      exact hbc ((port c hc (by omega)).trans e).symm
  · refine ⟨a, b, hab, ?_, ?_, ha, hb⟩
    · by_contra hlt
      exact hac ((port a ha (by omega)).trans e)
    · by_contra hlt
      exact hbc ((port b hb (by omega)).trans e)

/-- **The four-edge rule.** Two second-layer vertices joined by a simple path of four edges
through vertices at distance at least two have the same label. -/
theorem four_edge {q₁ a b c q₂ : V} (h1 : G.dist h q₁ = 2) (h2 : G.dist h q₂ = 2)
    (ha : 2 ≤ G.dist h a) (hb : 2 ≤ G.dist h b) (hc : 2 ≤ G.dist h c)
    (e1 : G.Adj q₁ a) (e2 : G.Adj a b) (e3 : G.Adj b c) (e4 : G.Adj c q₂)
    (hnd : [q₁, a, b, c, q₂].Nodup) : lab G h q₁ = lab G h q₂ := by
  by_contra hne
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  obtain ⟨al1, dl1⟩ := H.lab_spec h1
  obtain ⟨al2, dl2⟩ := H.lab_spec h2
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or, and_true, not_false_eq_true] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hnd
  exact H.noC8 (adj_of_dist_one dl1) al1 e1 e2 e3 e4 al2.symm (adj_of_dist_one dl2).symm
    (by nodup)

/-! ### Third-layer vertices -/

theorem R_nbr {r x : V} (hr : G.dist h r = 3) (hx : G.Adj r x) :
    2 ≤ G.dist h x ∧ G.dist h x ≤ 3 :=
  ⟨by have := H.dist_adj hx.symm; omega, H.rad x⟩

theorem R_has_Q {r : V} (hr : G.dist h r = 3) : ∃ q, G.dist h q = 2 ∧ G.Adj r q := by
  obtain ⟨u, hu, hd⟩ := H.parent (by omega : 0 < G.dist h r)
  exact ⟨u, by omega, hu.symm⟩

/-- A third-layer vertex has no three distinct third-layer neighbours. -/
theorem R_three_R {r s₁ s₂ s₃ : V} (hr : G.dist h r = 3) (h1 : G.dist h s₁ = 3)
    (h2 : G.dist h s₂ = 3) (h3 : G.dist h s₃ = 3) (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃)
    (h23 : s₂ ≠ s₃) (a1 : G.Adj r s₁) (a2 : G.Adj r s₂) (a3 : G.Adj r s₃) : False := by
  obtain ⟨q, hq, hrq⟩ := H.R_has_Q hr
  rcases H.nbr_cases (ne_h_of_pos G (by omega)) a1 a2 a3 h12 h13 h23 hrq with e | e | e <;>
    rw [e] at hq <;> omega

/-- A third-layer vertex with at most one third-layer neighbour has two second-layer
neighbours. -/
theorem R_two_Q {r : V} (hr : G.dist h r = 3)
    (hone : ∀ s₁ s₂, G.dist h s₁ = 3 → G.dist h s₂ = 3 → G.Adj r s₁ → G.Adj r s₂ → s₁ = s₂) :
    ∃ q q', q ≠ q' ∧ G.dist h q = 2 ∧ G.dist h q' = 2 ∧ G.Adj r q ∧ G.Adj r q' := by
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
    H.exists_nbrs3 (v := r) (ne_h_of_pos G (by omega))
  obtain ⟨da, da'⟩ := H.R_nbr hr ha
  obtain ⟨db, db'⟩ := H.R_nbr hr hb
  obtain ⟨dc, dc'⟩ := H.R_nbr hr hc
  by_cases ha3 : G.dist h a = 3
  · have hb2 : G.dist h b = 2 := by
      by_contra hb3; exact hab (hone a b ha3 (by omega) ha hb)
    have hc2 : G.dist h c = 2 := by
      by_contra hc3; exact hac (hone a c ha3 (by omega) ha hc)
    exact ⟨b, c, hbc, hb2, hc2, hb, hc⟩
  · by_cases hb3 : G.dist h b = 3
    · have hc2 : G.dist h c = 2 := by
        by_contra hc3; exact hbc (hone b c hb3 (by omega) hb hc)
      exact ⟨a, c, hac, by omega, hc2, ha, hc⟩
    · exact ⟨a, b, hab, by omega, by omega, ha, hb⟩

/-- The end argument: if `r₀ – r₁ – r₂` is a path in the third layer and `r₀` has two
second-layer neighbours, then three second-layer vertices share a label. -/
theorem R_end {r₀ r₁ r₂ q₀ q₀' : V} (h0 : G.dist h r₀ = 3) (h1 : G.dist h r₁ = 3)
    (h2 : G.dist h r₂ = 3) (a01 : G.Adj r₀ r₁) (a12 : G.Adj r₁ r₂) (h02 : r₀ ≠ r₂)
    (hq : q₀ ≠ q₀') (dq : G.dist h q₀ = 2) (dq' : G.dist h q₀' = 2) (aq : G.Adj r₀ q₀)
    (aq' : G.Adj r₀ q₀') : False := by
  obtain ⟨q₂, d2, a2⟩ := H.R_has_Q h2
  have n1 : q₀ ≠ q₂ := by
    rintro rfl
    exact H.noC4 h02 (H.ne_of_dist (by omega)) a01 a12 aq a2.symm
  have n2 : q₀' ≠ q₂ := by
    rintro rfl
    exact H.noC4 h02 (H.ne_of_dist (by omega)) a01 a12 aq' a2.symm
  have l1 := H.four_edge dq d2 (by omega) (by omega) (by omega) aq.symm a01 a12 a2
    (by nodup)
  have l2 := H.four_edge dq' d2 (by omega) (by omega) (by omega) aq'.symm a01 a12 a2
    (by nodup)
  exact H.lab_three dq dq' d2 hq n1 n2 (l1.trans l2.symm) l1

/-- The first vertex of a path of length two in the third layer has two third-layer
neighbours. -/
theorem R2_closed {r₀ r₁ r₂ : V} (h0 : G.dist h r₀ = 3) (h1 : G.dist h r₁ = 3)
    (h2 : G.dist h r₂ = 3) (a01 : G.Adj r₀ r₁) (a12 : G.Adj r₁ r₂) (h02 : r₀ ≠ r₂) :
    IsR2 G h r₀ := by
  by_contra hn
  have hone : ∀ s₁ s₂, G.dist h s₁ = 3 → G.dist h s₂ = 3 → G.Adj r₀ s₁ → G.Adj r₀ s₂ →
      s₁ = s₂ := by
    intro s₁ s₂ d1 d2 e1 e2
    by_contra hs
    exact hn ⟨h0, s₁, s₂, hs, d1, d2, e1, e2⟩
  obtain ⟨q, q', hqq, dq, dq', aq, aq'⟩ := H.R_two_Q h0 hone
  exact H.R_end h0 h1 h2 a01 a12 h02 hqq dq dq' aq aq'

theorem qsel_spec {r : V} (hr : G.dist h r = 3) :
    G.dist h (qsel G h r) = 2 ∧ G.Adj r (qsel G h r) := by
  have hex := H.R_has_Q hr
  unfold qsel
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- **Step 1.** No third-layer vertex has two third-layer neighbours. -/
theorem no_R2 {r : V} : ¬IsR2 G h r := by
  classical
  intro hr2
  let S : Finset V := Finset.univ.filter (IsR2 G h)
  have hS : ∀ x, x ∈ S ↔ IsR2 G h x := fun x => by simp [S]
  have hreg : TwoRegularOn G.Adj S := by
    intro s hs
    obtain ⟨d0, s₁, s₂, hne, d1, d2, a1, a2⟩ := (hS s).mp hs
    refine ⟨s₁, s₂, hne, (hS _).mpr (H.R2_closed d1 d0 d2 a1.symm a2 hne),
      (hS _).mpr (H.R2_closed d2 d0 d1 a2.symm a1 hne.symm), a1, a2, ?_⟩
    intro x hx hsx
    have dx := ((hS x).mp hx).1
    by_contra hx'
    simp only [not_or] at hx'
    exact H.R_three_R d0 d1 d2 dx hne (Ne.symm hx'.1) (Ne.symm hx'.2) a1 a2 hsx
  obtain ⟨d0, s₁, s₂, hne, d1, d2, a1, a2⟩ := hr2
  have hr : r ∈ S := (hS r).mpr ⟨d0, s₁, s₂, hne, d1, d2, a1, a2⟩
  have hs1 : s₁ ∈ S := (hS _).mpr (H.R2_closed d1 d0 d2 a1.symm a2 hne)
  obtain ⟨L, f, hL, -, -, hfS, hfadj, hfne, -, hfper, hfeq⟩ :=
    exists_cycle (adj := G.Adj) (S := S) (fun a b hab => hab.symm) (fun a ha => ha.ne rfl)
      hreg hr hs1 a1
  have hfd : ∀ i, G.dist h (f i) = 3 := fun i => ((hS _).mp (hfS i)).1
  have hfd2 : ∀ i, 2 ≤ G.dist h (f i) := fun i => by have := hfd i; omega
  have hfadj2 : ∀ i, G.Adj (f (i + 1)) (f (i + 2)) := fun i => hfadj (i + 1)
  -- the second-layer neighbour of each `f i`
  let g : ℕ → V := fun i => qsel G h (f i)
  have hgd : ∀ i, G.dist h (g i) = 2 := fun i => (H.qsel_spec (hfd i)).1
  have hga : ∀ i, G.Adj (f i) (g i) := fun i => (H.qsel_spec (hfd i)).2
  have hfg : ∀ i j, f i ≠ g j := fun i j => H.ne_of_dist (by rw [hfd, hgd]; omega)
  have hgne : ∀ i, g i ≠ g (i + 2) := by
    intro i he
    have := hga (i + 2)
    rw [← he] at this
    exact H.noC4 (hfne i).symm (hfg _ _) (hfadj i) (hfadj2 i) (hga i) this.symm
  have hglab : ∀ i, lab G h (g i) = lab G h (g (i + 2)) := by
    intro i
    have n0 := hgne i
    have n1 : f i ≠ f (i + 2) := (hfne i).symm
    have n2 : f i ≠ f (i + 1) := (hfadj i).ne
    have n3 : f (i + 1) ≠ f (i + 2) := (hfadj2 i).ne
    have m0 := hfg i i
    have m1 := hfg (i + 1) i
    have m2 := hfg (i + 2) i
    have m3 := hfg i (i + 2)
    have m4 := hfg (i + 1) (i + 2)
    have m5 := hfg (i + 2) (i + 2)
    exact H.four_edge (q₁ := g i) (a := f i) (b := f (i + 1)) (c := f (i + 2))
      (q₂ := g (i + 2)) (hgd i) (hgd (i + 2)) (hfd2 _) (hfd2 _) (hfd2 _) (hga i).symm
      (hfadj i) (hfadj2 i) (hga (i + 2)) (by nodup)
  -- labels along even steps are all `lab (g 0)`, and the `g (2 j)` alternate between `g 0`
  -- and `g 2`
  have hlab2 : ∀ j, lab G h (g (2 * j)) = lab G h (g 0) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by omega, ← hglab, ih]
  have l2 : lab G h (g 2) = lab G h (g 0) := hlab2 1
  have n02 : g 0 ≠ g 2 := hgne 0
  have halt : ∀ j, g (4 * j) = g 0 ∧ g (4 * j + 2) = g 2 := by
    intro j
    induction j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j ih =>
      have l4 : lab G h (g (4 * j + 4)) = lab G h (g 0) := by
        rw [show 4 * j + 4 = 2 * (2 * j + 2) by omega, hlab2]
      have n42 : g (4 * j + 4) ≠ g 2 := by
        rw [← ih.2]; exact (hgne (4 * j + 2)).symm
      have first : g (4 * j + 4) = g 0 := by
        by_contra hn
        exact H.lab_three (hgd _) (hgd 0) (hgd 2) hn n42 n02 l4 (l4.trans l2.symm)
      have l6 : lab G h (g (4 * j + 6)) = lab G h (g 0) := by
        rw [show 4 * j + 6 = 2 * (2 * j + 3) by omega, hlab2]
      have n60 : g (4 * j + 6) ≠ g 0 := by
        rw [← first]; exact (hgne (4 * j + 4)).symm
      have second : g (4 * j + 6) = g 2 := by
        by_contra hn
        exact H.lab_three (hgd _) (hgd 0) (hgd 2) n60 hn n02 l6 (l6.trans l2.symm)
      exact ⟨by rw [show 4 * (j + 1) = 4 * j + 4 by omega]; exact first,
        by rw [show 4 * (j + 1) + 2 = 4 * j + 6 by omega]; exact second⟩
  -- `g 0` is adjacent to `f 0`, `f 4` and `f 8`, so two of these coincide
  have e4 : g 4 = g 0 := (halt 1).1
  have e8 : g 8 = g 0 := (halt 2).1
  have a4 : G.Adj (g 0) (f 4) := by rw [← e4]; exact (hga 4).symm
  have a8 : G.Adj (g 0) (f 8) := by rw [← e8]; exact (hga 8).symm
  have coinc : f 0 = f 4 ∨ f 0 = f 8 ∨ f 4 = f 8 := by
    by_contra hc
    simp only [not_or] at hc
    exact H.Q_K_three (hgd 0) (hfd2 _) (hfd2 _) (hfd2 _) hc.1 hc.2.1 hc.2.2 (hga 0).symm a4 a8
  rw [hfeq, hfeq, hfeq] at coinc
  have hdist : ∀ i j, i < L → j < L → i ≠ j → f i ≠ f j := by
    intro i j hi hj hij e
    rw [hfeq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
    exact hij e
  rcases period_four_or_eight hL (mod_of_coinc coinc) with hL4 | hL8
  · subst hL4
    have a30 : G.Adj (f 3) (f 0) := by
      have h1 := hfadj 3
      have h2 : f (3 + 1) = f 0 := hfper 0
      rwa [h2] at h1
    have e01 : G.Adj (f 0) (f 1) := hfadj 0
    have e12 : G.Adj (f 1) (f 2) := hfadj 1
    have e23 : G.Adj (f 2) (f 3) := hfadj 2
    exact H.noC4 (hdist 0 2 (by omega) (by omega) (by omega))
      (hdist 1 3 (by omega) (by omega) (by omega)) e01 e12 a30.symm e23.symm
  · subst hL8
    have a70 : G.Adj (f 7) (f 0) := by
      have h1 := hfadj 7
      have h2 : f (7 + 1) = f 0 := hfper 0
      rwa [h2] at h1
    have e01 : G.Adj (f 0) (f 1) := hfadj 0
    have e12 : G.Adj (f 1) (f 2) := hfadj 1
    have e23 : G.Adj (f 2) (f 3) := hfadj 2
    have e34 : G.Adj (f 3) (f 4) := hfadj 3
    have e45 : G.Adj (f 4) (f 5) := hfadj 4
    have e56 : G.Adj (f 5) (f 6) := hfadj 5
    have e67 : G.Adj (f 6) (f 7) := hfadj 6
    exact H.noC8 e01 e12 e23 e34 e45 e56 e67 a70 (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
        not_or, and_true, not_false_eq_true]
      and_intros <;> exact hdist _ _ (by omega) (by omega) (by omega))

/-- A third-layer vertex has at most one third-layer neighbour. -/
theorem R_le_one {r : V} (hr : G.dist h r = 3) :
    ∀ s₁ s₂, G.dist h s₁ = 3 → G.dist h s₂ = 3 → G.Adj r s₁ → G.Adj r s₂ → s₁ = s₂ := by
  intro s₁ s₂ d1 d2 e1 e2
  by_contra hs
  exact H.no_R2 ⟨hr, s₁, s₂, hs, d1, d2, e1, e2⟩

/-! ### Step 2: paired vertices -/

/-- **Step 2.** If `r, r'` are adjacent third-layer vertices and `q₁` is a second-layer
neighbour of `r`, then `q₁` has no second-layer neighbour. -/
theorem no_QQ_at_paired {r r' q₁ q₂ : V} (hr : G.dist h r = 3) (hr' : G.dist h r' = 3)
    (hrr' : G.Adj r r') (hq₁ : G.dist h q₁ = 2) (hq₂ : G.dist h q₂ = 2) (a1 : G.Adj r q₁)
    (a12 : G.Adj q₁ q₂) : False := by
  obtain ⟨g₁, g₂, hg, dg₁, dg₂, ag₁, ag₂⟩ := H.R_two_Q hr' (H.R_le_one hr')
  have key : ∀ g, G.dist h g = 2 → G.Adj r' g → g ≠ q₂ ∧ lab G h g = lab G h q₂ := by
    intro g dg ag
    have n1 : g ≠ q₁ := by
      rintro rfl
      exact H.Q_K_three hq₁ (by omega) (by omega) (by omega) hrr'.ne
        (H.ne_of_dist (by omega)) (H.ne_of_dist (by omega)) a1.symm ag.symm a12
    have n2 : g ≠ q₂ := by
      rintro rfl
      exact H.noC4 (H.ne_of_dist (by omega)) (H.ne_of_dist (by omega)) hrr' ag a1 a12
    refine ⟨n2, ?_⟩
    exact H.four_edge dg hq₂ (by omega) (by omega) (by omega) ag.symm hrr'.symm a1 a12
      (by nodup)
  obtain ⟨n2, l1⟩ := key g₁ dg₁ ag₁
  obtain ⟨n2', l2⟩ := key g₂ dg₂ ag₂
  exact H.lab_three dg₁ dg₂ hq₂ hg n2 n2' (l1.trans l2.symm) l1

/-- A second-layer neighbour of a paired vertex is dual. -/
theorem dual_of_paired {r r' q : V} (hr : G.dist h r = 3) (hr' : G.dist h r' = 3)
    (hrr' : G.Adj r r') (hq : G.dist h q = 2) (a : G.Adj r q) : IsDual G h q :=
  ⟨hq, fun _ hz hqz => H.no_QQ_at_paired hr hr' hrr' hq hz a hqz⟩

/-- A dual vertex has two distinct third-layer neighbours. -/
theorem dual_two_R {q : V} (hd : IsDual G h q) :
    ∃ r s, r ≠ s ∧ G.dist h r = 3 ∧ G.dist h s = 3 ∧ G.Adj q r ∧ G.Adj q s := by
  obtain ⟨x, y, hxy, dx, dy, ax, ay⟩ := H.Q_K_two hd.1
  have dx3 : G.dist h x = 3 := by
    have := H.rad x
    by_contra hx
    exact hd.2 x (by omega) ax
  have dy3 : G.dist h y = 3 := by
    have := H.rad y
    by_contra hy
    exact hd.2 y (by omega) ay
  exact ⟨x, y, hxy, dx3, dy3, ax, ay⟩

/-- The third-layer neighbour of a dual vertex other than a given one. -/
theorem dual_other {q r : V} (hd : IsDual G h q) (hr : G.dist h r = 3) (a : G.Adj q r) :
    ∃ s, s ≠ r ∧ G.dist h s = 3 ∧ G.Adj q s ∧
      ∀ t, 2 ≤ G.dist h t → G.Adj q t → t = r ∨ t = s := by
  obtain ⟨x, y, hxy, dx, dy, ax, ay⟩ := H.dual_two_R hd
  have hall : ∀ t, 2 ≤ G.dist h t → G.Adj q t → t = x ∨ t = y := by
    intro t dt at'
    by_contra hn
    simp only [not_or] at hn
    exact H.Q_K_three hd.1 (by omega) (by omega) dt hxy (Ne.symm hn.1) (Ne.symm hn.2) ax ay at'
  rcases hall r (by omega) a with rfl | rfl
  · exact ⟨y, Ne.symm hxy, dy, ay, fun t dt at' => hall t dt at'⟩
  · exact ⟨x, hxy, dx, ax, fun t dt at' => (hall t dt at').symm⟩

/-! ### Step 3: no paired vertex -/

/-- Both third-layer neighbours of a dual vertex are paired. -/
theorem paired_of_dual {q r s : V} (hd : IsDual G h q) (hr : G.dist h r = 3)
    (hs : G.dist h s = 3) (hrs : r ≠ s) (ar : G.Adj q r) (as : G.Adj q s) :
    IsPaired G h r := by
  have dq := hd.1
  by_contra hn
  have hnoR : ∀ t, G.Adj r t → G.dist h t = 2 := by
    intro t at'
    have := H.R_nbr hr at'
    by_contra ht
    exact hn ⟨hr, t, by omega, at'⟩
  -- the core: two further second-layer neighbours `a, b` of `r`
  have core : ∀ a b, a ≠ b → a ≠ q → b ≠ q → G.Adj r a → G.Adj r b → False := by
    intro a b hab haq hbq ara arb
    have da := hnoR a ara
    have db := hnoR b arb
    obtain ⟨c, c', hcc, dc, dc', asc, asc'⟩ := H.R_two_Q hs (H.R_le_one hs)
    -- a second-layer neighbour `x` of `s` other than `q`
    obtain ⟨x, dx, asx, hxq⟩ : ∃ x, G.dist h x = 2 ∧ G.Adj s x ∧ x ≠ q := by
      by_cases hc : c = q
      · exact ⟨c', dc', asc', fun e => hcc (hc.trans e.symm)⟩
      · exact ⟨c, dc, asc, hc⟩
    have hxa : x ≠ a := by
      rintro rfl
      exact H.noC4 hrs hxq.symm ar.symm as ara asx.symm
    have hxb : x ≠ b := by
      rintro rfl
      exact H.noC4 hrs hxq.symm ar.symm as arb asx.symm
    have l1 := H.four_edge da dx (by omega) (by omega) (by omega) ara.symm ar.symm as asx
      (by nodup)
    have l2 := H.four_edge db dx (by omega) (by omega) (by omega) arb.symm ar.symm as asx
      (by nodup)
    exact H.lab_three da db dx hab (Ne.symm hxa) (Ne.symm hxb) (l1.trans l2.symm) l1
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
    H.exists_nbrs3 (v := r) (ne_h_of_pos G (by omega))
  rcases H.nbr_cases (ne_h_of_pos G (by omega)) ha hb hc hab hac hbc ar.symm with e | e | e
  · exact core b c hbc (by rw [e]; exact Ne.symm hab) (by rw [e]; exact Ne.symm hac) hb hc
  · exact core a c hac (by rw [e]; exact hab) (by rw [e]; exact Ne.symm hbc) ha hc
  · exact core a b hab (by rw [e]; exact hac) (by rw [e]; exact hbc) ha hb

/-- **Step 3.** No third-layer vertex has a third-layer neighbour. -/
theorem no_paired {r : V} : ¬IsPaired G h r := by
  classical
  intro hp
  let S : Finset V := Finset.univ.filter (IsPaired G h)
  have hS : ∀ x, x ∈ S ↔ IsPaired G h x := fun x => by simp [S]
  -- the `J`-neighbours of a paired vertex
  have nbrs : ∀ r, IsPaired G h r → ∃ s₁ s₂, s₁ ≠ s₂ ∧ IsPaired G h s₁ ∧ IsPaired G h s₂ ∧
      JAdj G h r s₁ ∧ JAdj G h r s₂ ∧ ∀ t, JAdj G h r t → t = s₁ ∨ t = s₂ := by
    rintro r ⟨dr, r', dr', arr'⟩
    obtain ⟨g₁, g₂, hg, dg₁, dg₂, ag₁, ag₂⟩ := H.R_two_Q dr (H.R_le_one dr)
    have du₁ := H.dual_of_paired dr dr' arr' dg₁ ag₁
    have du₂ := H.dual_of_paired dr dr' arr' dg₂ ag₂
    obtain ⟨s₁, hs₁r, ds₁, as₁, hall₁⟩ := H.dual_other du₁ dr ag₁.symm
    obtain ⟨s₂, hs₂r, ds₂, as₂, hall₂⟩ := H.dual_other du₂ dr ag₂.symm
    have hs : s₁ ≠ s₂ := by
      rintro rfl
      exact H.noC4 (Ne.symm hs₁r) hg ag₁ as₁ ag₂ as₂
    refine ⟨s₁, s₂, hs, H.paired_of_dual du₁ ds₁ dr hs₁r as₁ ag₁.symm,
      H.paired_of_dual du₂ ds₂ dr hs₂r as₂ ag₂.symm,
      ⟨dr, ds₁, Ne.symm hs₁r, g₁, du₁, ag₁.symm, as₁⟩,
      ⟨dr, ds₂, Ne.symm hs₂r, g₂, du₂, ag₂.symm, as₂⟩, ?_⟩
    rintro t ⟨-, dt, hrt, g, dug, agr, agt⟩
    -- `g` is one of the two second-layer neighbours `g₁, g₂` of `r`
    have hg12 : g = g₁ ∨ g = g₂ := by
      rcases H.nbr_cases (ne_h_of_pos G (by omega)) arr' ag₁ ag₂ (H.ne_of_dist (by omega))
        (H.ne_of_dist (by omega)) hg agr.symm with e | e | e
      · rw [e] at dug; have := dug.1; omega
      · exact Or.inl e
      · exact Or.inr e
    rcases hg12 with rfl | rfl
    · rcases hall₁ t (by omega) agt with e | e
      · exact absurd e.symm hrt
      · exact Or.inl e
    · rcases hall₂ t (by omega) agt with e | e
      · exact absurd e.symm hrt
      · exact Or.inr e
  have hreg : TwoRegularOn (JAdj G h) S := by
    intro s hs
    obtain ⟨s₁, s₂, hne, p1, p2, j1, j2, hall⟩ := nbrs s ((hS s).mp hs)
    exact ⟨s₁, s₂, hne, (hS _).mpr p1, (hS _).mpr p2, j1, j2, fun x _ hx => hall x hx⟩
  obtain ⟨s₁, -, -, p1, -, j1, -, -⟩ := nbrs r hp
  obtain ⟨L, f, hL, -, -, hfS, hfadj, hfne, -, hfper, hfeq⟩ :=
    exists_cycle (adj := JAdj G h) (S := S) (fun a b hab => hab.symm)
      (fun a hj => hj.2.2.1 rfl) hreg ((hS r).mpr hp) ((hS s₁).mpr p1) j1
  have hfd : ∀ i, G.dist h (f i) = 3 := fun i => ((hS _).mp (hfS i)).1
  have hfd2 : ∀ i, 2 ≤ G.dist h (f i) := fun i => by have := hfd i; omega
  have hfn : ∀ i, f i ≠ f (i + 1) := fun i => (hfadj i).2.2.1
  have hfn' : ∀ i, f (i + 1) ≠ f (i + 2) := fun i => hfn (i + 1)
  -- the dual vertex joining `f i` and `f (i + 1)`
  let g : ℕ → V := fun i => jsel G h (f i) (f (i + 1))
  have hgs : ∀ i, IsDual G h (g i) ∧ G.Adj (g i) (f i) ∧ G.Adj (g i) (f (i + 1)) :=
    fun i => jsel_spec (hfadj i)
  have hgd : ∀ i, G.dist h (g i) = 2 := fun i => (hgs i).1.1
  have hgper : ∀ i, g (i + L) = g i := by
    intro i
    simp only [g]
    rw [hfper, show i + L + 1 = (i + 1) + L by omega, hfper]
  -- a second-layer vertex is adjacent to at most two of `f i, f (i + 1), f (i + 2)`
  have three : ∀ i, ∀ x, G.Adj x (f i) → G.Adj x (f (i + 1)) → G.Adj x (f (i + 2)) →
      G.dist h x = 2 → False := by
    intro i x a0 a1 a2 dx
    exact H.Q_K_three dx (hfd2 _) (hfd2 _) (hfd2 _) (hfn i) (hfne i).symm (hfn' i) a0 a1 a2
  have hg1 : ∀ i, g i ≠ g (i + 1) := by
    intro i he
    have a2 := (hgs (i + 1)).2.2
    rw [← he] at a2
    exact three i (g i) (hgs i).2.1 (hgs i).2.2 a2 (hgd i)
  have hg2 : ∀ i, g i ≠ g (i + 2) := by
    intro i he
    have a2 := (hgs (i + 2)).2.1
    rw [← he] at a2
    exact three i (g i) (hgs i).2.1 (hgs i).2.2 a2 (hgd i)
  have hglab : ∀ i, lab G h (g i) = lab G h (g (i + 2)) := by
    intro i
    have n0 := hg1 i
    have n1 : g (i + 1) ≠ g (i + 2) := hg1 (i + 1)
    have n2 := hg2 i
    have n3 := hfn' i
    have e0 := hfd (i + 1)
    have e1 := hfd (i + 2)
    have e2 := hgd i
    have e3 := hgd (i + 1)
    have e4 := hgd (i + 2)
    exact H.four_edge (q₁ := g i) (a := f (i + 1)) (b := g (i + 1)) (c := f (i + 2))
      (q₂ := g (i + 2)) (hgd i) (hgd (i + 2)) (hfd2 _) (by omega) (hfd2 _) (hgs i).2.2
      (hgs (i + 1)).2.1.symm (hgs (i + 1)).2.2 (hgs (i + 2)).2.1.symm (by nodup)
  have hlab2 : ∀ j, lab G h (g (2 * j)) = lab G h (g 0) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by omega, ← hglab, ih]
  -- `g 4 = g 0`
  have hg4 : g 4 = g 0 := by
    have l4 : lab G h (g 4) = lab G h (g 0) := hlab2 2
    have l2 : lab G h (g 2) = lab G h (g 0) := hlab2 1
    have n42 : g 4 ≠ g 2 := (hg2 2).symm
    by_contra hn
    exact H.lab_three (hgd 4) (hgd 0) (hgd 2) hn n42 (hg2 0) l4 (l4.trans l2.symm)
  -- `g 0` is adjacent to `f 0`, `f 1` and `f 4`
  have a4 : G.Adj (g 0) (f 4) := by rw [← hg4]; exact (hgs 4).2.1
  have h4 : f 4 = f 0 ∨ f 4 = f 1 := by
    by_contra hn
    simp only [not_or] at hn
    exact H.Q_K_three (hgd 0) (hfd2 _) (hfd2 _) (hfd2 _) (hfn 0) (Ne.symm hn.1)
      (Ne.symm hn.2) (hgs 0).2.1 (hgs 0).2.2 a4
  rcases h4 with e | e
  · -- `L = 4`: an eight-cycle `f 0, g 0, f 1, g 1, f 2, g 2, f 3, g 3`
    rw [hfeq] at e
    have hL4 : L = 4 := period_of_four hL e
    subst hL4
    have hdist : ∀ i j, i < 4 → j < 4 → i ≠ j → f i ≠ f j := by
      intro i j hi hj hij e'
      rw [hfeq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e'
      exact hij e'
    have a30 : G.Adj (g 3) (f 0) := by
      have h1 := (hgs 3).2.2
      have h2 : f (3 + 1) = f 0 := hfper 0
      rwa [h2] at h1
    have e01 : G.Adj (f 0) (g 0) := (hgs 0).2.1.symm
    have e12 : G.Adj (g 0) (f 1) := (hgs 0).2.2
    have e23 : G.Adj (f 1) (g 1) := (hgs 1).2.1.symm
    have e34 : G.Adj (g 1) (f 2) := (hgs 1).2.2
    have e45 : G.Adj (f 2) (g 2) := (hgs 2).2.1.symm
    have e56 : G.Adj (g 2) (f 3) := (hgs 2).2.2
    have e67 : G.Adj (f 3) (g 3) := (hgs 3).2.1.symm
    have n01 := hdist 0 1 (by omega) (by omega) (by omega)
    have n02 := hdist 0 2 (by omega) (by omega) (by omega)
    have n03 := hdist 0 3 (by omega) (by omega) (by omega)
    have n12 := hdist 1 2 (by omega) (by omega) (by omega)
    have n13 := hdist 1 3 (by omega) (by omega) (by omega)
    have n23 := hdist 2 3 (by omega) (by omega) (by omega)
    have m01 : g 0 ≠ g 1 := hg1 0
    have m12 : g 1 ≠ g 2 := hg1 1
    have m23 : g 2 ≠ g 3 := hg1 2
    have m02 : g 0 ≠ g 2 := hg2 0
    have m13 : g 1 ≠ g 3 := hg2 1
    have m03 : g 0 ≠ g 3 := by rw [← hg4]; exact (hg1 3).symm
    have f0 := hfd 0
    have f1 := hfd 1
    have f2 := hfd 2
    have f3 := hfd 3
    have q0 := hgd 0
    have q1 := hgd 1
    have q2 := hgd 2
    have q3 := hgd 3
    exact H.noC8 e01 e12 e23 e34 e45 e56 e67 a30 (by nodup)
  · -- `L = 3`: then `g 4 = g 1`, so `g 1 = g 0`
    rw [hfeq] at e
    have hL3 : L = 3 := period_of_four_one hL e
    subst hL3
    have : g 4 = g 1 := hgper 1
    exact hg1 0 (hg4.symm.trans this)

/-! ### Step 4: the third layer is empty -/

/-- A second-layer neighbour of a third-layer vertex has a second-layer neighbour. -/
theorem has_mate {q r : V} (hq : G.dist h q = 2) (hr : G.dist h r = 3) (a : G.Adj q r) :
    ∃ w, G.dist h w = 2 ∧ G.Adj q w := by
  by_contra hn
  simp only [not_exists, not_and] at hn
  have hd : IsDual G h q := ⟨hq, fun z hz haz => hn z hz haz⟩
  obtain ⟨s, hsr, ds, as, -⟩ := H.dual_other hd hr a
  exact H.no_paired (H.paired_of_dual hd hr ds (Ne.symm hsr) a as)

/-- **Step 4.** The third layer is empty. -/
theorem no_R {r : V} (hr : G.dist h r = 3) : False := by
  -- all three neighbours of `r` are in the second layer
  have hQ : ∀ t, G.Adj r t → G.dist h t = 2 := by
    intro t at'
    have := H.R_nbr hr at'
    by_contra ht
    exact H.no_paired ⟨hr, t, by omega, at'⟩
  obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
    H.exists_nbrs3 (v := r) (ne_h_of_pos G (by omega))
  have da := hQ a ha
  have db := hQ b hb
  have dc := hQ c hc
  -- if two of them are adjacent, the third one's mate closes three equal labels
  have adjcase : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → G.Adj r x → G.Adj r y → G.Adj r z →
      G.dist h x = 2 → G.dist h y = 2 → G.dist h z = 2 → G.Adj x y → False := by
    intro x y z hxy hxz hyz ax ay az dx dy dz axy
    obtain ⟨w, dw, azw⟩ := H.has_mate dz hr az.symm
    have hwz : w ≠ z := azw.ne.symm
    have hwx : w ≠ x := by
      rintro rfl
      exact H.Q_K_three dx (by omega) (by omega) (by omega) (H.ne_of_dist (by omega))
        (H.ne_of_dist (by omega)) hyz ax.symm axy azw.symm
    have hwy : w ≠ y := by
      rintro rfl
      exact H.Q_K_three dy (by omega) (by omega) (by omega) (H.ne_of_dist (by omega))
        (H.ne_of_dist (by omega)) hxz ay.symm axy.symm azw.symm
    have l1 := H.four_edge dx dw (by omega) (by omega) (by omega) axy ay.symm az azw (by nodup)
    have l2 := H.four_edge dy dw (by omega) (by omega) (by omega) axy.symm ax.symm az azw
      (by nodup)
    exact H.lab_three dx dy dw hxy (Ne.symm hwx) (Ne.symm hwy) (l1.trans l2.symm) l1
  by_cases hab' : G.Adj a b
  · exact adjcase a b c hab hac hbc ha hb hc da db dc hab'
  by_cases hac' : G.Adj a c
  · exact adjcase a c b hac hab (Ne.symm hbc) ha hc hb da dc db hac'
  by_cases hbc' : G.Adj b c
  · exact adjcase b c a hbc (Ne.symm hab) (Ne.symm hac) hb hc ha db dc da hbc'
  -- otherwise the three mates are new, distinct, and share a label
  obtain ⟨wa, dwa, awa⟩ := H.has_mate da hr ha.symm
  obtain ⟨wb, dwb, awb⟩ := H.has_mate db hr hb.symm
  obtain ⟨wc, dwc, awc⟩ := H.has_mate dc hr hc.symm
  have hmate : ∀ x y w, G.Adj x w → ¬G.Adj x y → w ≠ y := fun x y w axw hxy e => hxy (e ▸ axw)
  have ma_b := hmate a b wa awa hab'
  have ma_c := hmate a c wa awa hac'
  have mb_a := hmate b a wb awb (fun e => hab' e.symm)
  have mb_c := hmate b c wb awb hbc'
  have mc_a := hmate c a wc awc (fun e => hac' e.symm)
  have mc_b := hmate c b wc awc (fun e => hbc' e.symm)
  have ma_a : wa ≠ a := awa.ne.symm
  have mb_b : wb ≠ b := awb.ne.symm
  have mc_c : wc ≠ c := awc.ne.symm
  have mab : wa ≠ wb := by
    rintro rfl
    exact H.noC4 hab (H.ne_of_dist (by omega)) ha.symm hb awa awb.symm
  have mac : wa ≠ wc := by
    rintro rfl
    exact H.noC4 hac (H.ne_of_dist (by omega)) ha.symm hc awa awc.symm
  have mbc : wb ≠ wc := by
    rintro rfl
    exact H.noC4 hbc (H.ne_of_dist (by omega)) hb.symm hc awb awc.symm
  have l1 := H.four_edge dwa dwb (by omega) (by omega) (by omega) awa.symm ha.symm hb awb
    (by nodup)
  have l2 := H.four_edge dwa dwc (by omega) (by omega) (by omega) awa.symm ha.symm hc awc
    (by nodup)
  exact H.lab_three dwa dwb dwc mab mac mbc l1 l2

/-! ### Step 5: triangles in the second layer and the matching in the first -/

theorem dist_le_two (v : V) : G.dist h v ≤ 2 := by
  have := H.rad v
  by_contra hv
  exact H.no_R (by omega : G.dist h v = 3)

/-- A second-layer vertex has two distinct second-layer neighbours. -/
theorem Q_two_Q {q : V} (hq : G.dist h q = 2) :
    ∃ x y, x ≠ y ∧ G.dist h x = 2 ∧ G.dist h y = 2 ∧ G.Adj q x ∧ G.Adj q y := by
  obtain ⟨x, y, hxy, dx, dy, ax, ay⟩ := H.Q_K_two hq
  have := H.dist_le_two x
  have := H.dist_le_two y
  exact ⟨x, y, hxy, by omega, by omega, ax, ay⟩

/-- Every second-layer vertex lies in a triangle of the second layer: its two second-layer
neighbours are adjacent. -/
theorem triangle {q x y : V} (hq : G.dist h q = 2) (hx : G.dist h x = 2) (hy : G.dist h y = 2)
    (hxy : x ≠ y) (ax : G.Adj q x) (ay : G.Adj q y) : G.Adj x y := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => G.dist h v = 2)
  have hS : ∀ v, v ∈ S ↔ G.dist h v = 2 := fun v => by simp [S]
  have hreg : TwoRegularOn G.Adj S := by
    intro s hs
    obtain ⟨a, b, hab, da, db, aa, ab⟩ := H.Q_two_Q ((hS s).mp hs)
    refine ⟨a, b, hab, (hS a).mpr da, (hS b).mpr db, aa, ab, ?_⟩
    intro t ht at'
    have dt := (hS t).mp ht
    by_contra hn
    simp only [not_or] at hn
    exact H.Q_K_three ((hS s).mp hs) (by omega) (by omega) (by omega) hab
      (Ne.symm hn.1) (Ne.symm hn.2) aa ab at'
  obtain ⟨L, f, hL, hf0, hf1, hfS, hfadj, -, -, hfper, hfeq⟩ :=
    exists_cycle (adj := G.Adj) (S := S) (fun a b hab => hab.symm) (fun a ha => ha.ne rfl)
      hreg ((hS q).mpr hq) ((hS x).mpr hx) ax
  have hfd : ∀ i, G.dist h (f i) = 2 := fun i => (hS _).mp (hfS i)
  have hfd2 : ∀ i, 2 ≤ G.dist h (f i) := fun i => by have := hfd i; omega
  have hdist : ∀ i j, i < L → j < L → i ≠ j → f i ≠ f j := by
    intro i j hi hj hij e
    rw [hfeq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e
    exact hij e
  by_cases hL5 : 5 ≤ L
  · -- labels repeat with period four, which forces an eight-cycle
    exfalso
    have hne5 : ∀ i a b, a < b → b ≤ 4 → f (i + a) ≠ f (i + b) := by
      intro i a b hab hb e
      rw [hfeq] at e
      have h1 := Nat.sub_mod_eq_zero_of_mod_eq e.symm
      rw [show i + b - (i + a) = b - a by omega,
        Nat.mod_eq_of_lt (show b - a < L by omega)] at h1
      omega
    have hlab4 : ∀ i, lab G h (f i) = lab G h (f (i + 4)) := by
      intro i
      have n01 : f i ≠ f (i + 1) := hne5 i 0 1 (by omega) (by omega)
      have n02 : f i ≠ f (i + 2) := hne5 i 0 2 (by omega) (by omega)
      have n03 : f i ≠ f (i + 3) := hne5 i 0 3 (by omega) (by omega)
      have n04 : f i ≠ f (i + 4) := hne5 i 0 4 (by omega) (by omega)
      have n12 := hne5 i 1 2 (by omega) (by omega)
      have n13 := hne5 i 1 3 (by omega) (by omega)
      have n14 := hne5 i 1 4 (by omega) (by omega)
      have n23 := hne5 i 2 3 (by omega) (by omega)
      have n24 := hne5 i 2 4 (by omega) (by omega)
      have n34 := hne5 i 3 4 (by omega) (by omega)
      exact H.four_edge (q₁ := f i) (a := f (i + 1)) (b := f (i + 2)) (c := f (i + 3))
        (q₂ := f (i + 4)) (hfd i) (hfd (i + 4)) (hfd2 _) (hfd2 _) (hfd2 _) (hfadj i)
        (hfadj (i + 1)) (hfadj (i + 2)) (hfadj (i + 3)) (by nodup)
    have l4 : lab G h (f 0) = lab G h (f 4) := hlab4 0
    have l8 : lab G h (f 0) = lab G h (f 8) := l4.trans (hlab4 4)
    have coinc : f 0 = f 4 ∨ f 0 = f 8 ∨ f 4 = f 8 := by
      by_contra hc
      simp only [not_or] at hc
      exact H.lab_three (hfd 0) (hfd 4) (hfd 8) hc.1 hc.2.1 hc.2.2 l4 l8
    rw [hfeq, hfeq, hfeq] at coinc
    rcases period_four_or_eight hL (mod_of_coinc coinc) with hL4 | hL8
    · omega
    · subst hL8
      have a70 : G.Adj (f 7) (f 0) := by
        have h1 := hfadj 7
        have h2 : f (7 + 1) = f 0 := hfper 0
        rwa [h2] at h1
      have e01 : G.Adj (f 0) (f 1) := hfadj 0
      have e12 : G.Adj (f 1) (f 2) := hfadj 1
      have e23 : G.Adj (f 2) (f 3) := hfadj 2
      have e34 : G.Adj (f 3) (f 4) := hfadj 3
      have e45 : G.Adj (f 4) (f 5) := hfadj 4
      have e56 : G.Adj (f 5) (f 6) := hfadj 5
      have e67 : G.Adj (f 6) (f 7) := hfadj 6
      exact H.noC8 e01 e12 e23 e34 e45 e56 e67 a70 (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
          not_or, and_true, not_false_eq_true]
        and_intros <;> exact hdist _ _ (by omega) (by omega) (by omega))
  · have hL34 : L = 3 ∨ L = 4 := by omega
    rcases hL34 with hL3 | hL4
    · -- a triangle `q = f 0, x = f 1, f 2`; and `f 2 = y`
      subst hL3
      have a20 : G.Adj (f 2) (f 0) := by
        have h1 := hfadj 2
        have h2 : f (2 + 1) = f 0 := hfper 0
        rwa [h2] at h1
      have a02 : G.Adj q (f 2) := by rw [← hf0]; exact a20.symm
      have al := H.lab_spec hq
      have hf2 : f 2 = y := by
        rcases H.nbr_cases (ne_h_of_pos G (by omega)) ax ay al.1.symm hxy
          (H.ne_of_dist (by rw [hx, al.2]; omega)) (H.ne_of_dist (by rw [hy, al.2]; omega))
          a02 with e | e | e
        · exact absurd (e.trans hf1.symm) (hdist 2 1 (by omega) (by omega) (by omega))
        · exact e
        · have := al.2
          rw [← e, hfd] at this
          omega
      rw [← hf1, ← hf2]
      exact hfadj 1
    · subst hL4
      exfalso
      have a30 : G.Adj (f 3) (f 0) := by
        have h1 := hfadj 3
        have h2 : f (3 + 1) = f 0 := hfper 0
        rwa [h2] at h1
      have e01 : G.Adj (f 0) (f 1) := hfadj 0
      have e12 : G.Adj (f 1) (f 2) := hfadj 1
      have e23 : G.Adj (f 2) (f 3) := hfadj 2
      exact H.noC4 (hdist 0 2 (by omega) (by omega) (by omega))
        (hdist 1 3 (by omega) (by omega) (by omega)) e01 e12 a30.symm e23.symm

/-- In a triangle of the second layer, the labels of two of its vertices differ. -/
theorem tri_lab {q x y : V} (hq : G.dist h q = 2) (hx : G.dist h x = 2) (hy : G.dist h y = 2)
    (aqx : G.Adj q x) (aqy : G.Adj q y) (axy : G.Adj x y) : lab G h q ≠ lab G h x := by
  intro e
  obtain ⟨al, dl⟩ := H.lab_spec hq
  obtain ⟨alx, -⟩ := H.lab_spec hx
  rw [← e] at alx
  exact H.noC4 aqx.ne (H.ne_of_dist (by omega)) al.symm alx aqy axy.symm

/-- Every first-layer vertex has a first-layer neighbour. -/
theorem P_matched {p : V} (hp : G.dist h p = 1) : ∃ p', G.dist h p' = 1 ∧ G.Adj p p' := by
  by_contra hn
  simp only [not_exists, not_and] at hn
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  -- the two second-layer neighbours `c₁, c₂` of `p`
  have hQ : ∀ t, G.Adj p t → t ≠ h → G.dist h t = 2 := by
    intro t at' hth
    have h1 := H.dist_adj at'
    have h2 := H.dist_le_two t
    have h3 : G.dist h t ≠ 0 := fun e => hth (H.dist_zero.mp e)
    have h4 : G.dist h t ≠ 1 := fun e => hn t e at'
    omega
  obtain ⟨c₁, c₂, hc, dc₁, dc₂, ac₁, ac₂⟩ : ∃ c₁ c₂, c₁ ≠ c₂ ∧ G.dist h c₁ = 2 ∧
      G.dist h c₂ = 2 ∧ G.Adj p c₁ ∧ G.Adj p c₂ := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
      H.exists_nbrs3 (v := p) (ne_h_of_pos G (by omega))
    rcases H.nbr_cases (ne_h_of_pos G (by omega)) ha hb hc hab hac hbc (adj_of_dist_one hp).symm
      with e | e | e
    · exact ⟨b, c, hbc, hQ b hb (by rw [e]; exact Ne.symm hab),
        hQ c hc (by rw [e]; exact Ne.symm hac), hb, hc⟩
    · exact ⟨a, c, hac, hQ a ha (by rw [e]; exact hab),
        hQ c hc (by rw [e]; exact Ne.symm hbc), ha, hc⟩
    · exact ⟨a, b, hab, hQ a ha (by rw [e]; exact hac), hQ b hb (by rw [e]; exact hbc), ha, hb⟩
  have lc₁ : lab G h c₁ = p := H.lab_eq dc₁ hp ac₁
  have lc₂ : lab G h c₂ = p := H.lab_eq dc₂ hp ac₂
  -- the triangles of `c₁` and `c₂`
  obtain ⟨x₁, y₁, hxy₁, dx₁, dy₁, ax₁, ay₁⟩ := H.Q_two_Q dc₁
  obtain ⟨x₂, y₂, hxy₂, dx₂, dy₂, ax₂, ay₂⟩ := H.Q_two_Q dc₂
  have t₁ := H.triangle dc₁ dx₁ dy₁ hxy₁ ax₁ ay₁
  have t₂ := H.triangle dc₂ dx₂ dy₂ hxy₂ ax₂ ay₂
  -- labels within each triangle are distinct
  have lx₁ : lab G h x₁ ≠ p := by rw [← lc₁]; exact (H.tri_lab dc₁ dx₁ dy₁ ax₁ ay₁ t₁).symm
  have ly₁ : lab G h y₁ ≠ p := by
    rw [← lc₁]; exact (H.tri_lab dc₁ dy₁ dx₁ ay₁ ax₁ t₁.symm).symm
  have lxy₁ : lab G h x₁ ≠ lab G h y₁ := H.tri_lab dx₁ dy₁ dc₁ t₁ ax₁.symm ay₁.symm
  have lx₂ : lab G h x₂ ≠ p := by rw [← lc₂]; exact (H.tri_lab dc₂ dx₂ dy₂ ax₂ ay₂ t₂).symm
  -- choose `X₁ ∈ {x₁, y₁}` with a label different from `lab x₂`
  obtain ⟨X₁, dX₁, aX₁, lX₁, lX₁₂⟩ : ∃ X₁, G.dist h X₁ = 2 ∧ G.Adj c₁ X₁ ∧ lab G h X₁ ≠ p ∧
      lab G h X₁ ≠ lab G h x₂ := by
    by_cases hl : lab G h x₁ = lab G h x₂
    · exact ⟨y₁, dy₁, ay₁, ly₁, fun e => lxy₁ (hl.trans e.symm)⟩
    · exact ⟨x₁, dx₁, ax₁, lx₁, hl⟩
  obtain ⟨al₁, dl₁⟩ := H.lab_spec dX₁
  obtain ⟨al₂, dl₂⟩ := H.lab_spec dx₂
  have n1 : X₁ ≠ c₂ := fun e => lX₁ (by rw [e]; exact lc₂)
  have n2 : X₁ ≠ x₂ := fun e => lX₁₂ (by rw [e])
  have n3 : c₁ ≠ x₂ := fun e => lx₂ (by rw [← e]; exact lc₁)
  exact H.noC8 (adj_of_dist_one dl₁) al₁ aX₁.symm ac₁.symm ac₂ ax₂ al₂.symm
    (adj_of_dist_one dl₂).symm (by nodup)

/-! ### Step 6: the closing eight-cycle -/

/-- **The radius-three contradiction.** -/
theorem false_of_hyp : False := by
  have hh : G.dist h h = 0 := SimpleGraph.dist_self
  -- a first-layer vertex `p` and a second-layer neighbour `q` of it
  obtain ⟨p, hp⟩ : ∃ p, G.Adj h p := by
    have := H.pos
    rwa [SimpleGraph.degree_pos_iff_exists_adj] at this
  have dp : G.dist h p = 1 := dist_one_of_adj hp
  obtain ⟨q, dq, -⟩ : ∃ q, G.dist h q = 2 ∧ G.Adj p q := by
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ :=
      H.exists_nbrs3 (v := p) (ne_h_of_pos G (by omega))
    have cls : ∀ t, G.Adj p t → t = h ∨ G.dist h t = 1 ∨ G.dist h t = 2 := by
      intro t at'
      have h1 := H.dist_adj at'
      have h2 := H.dist_le_two t
      by_cases h0 : G.dist h t = 0
      · exact Or.inl (H.dist_zero.mp h0)
      · right; omega
    -- at most one of `a, b, c` is `h` and at most one is in the first layer
    rcases cls a ha with ea | ea | ea
    · rcases cls b hb with eb | eb | eb
      · exact absurd (ea.trans eb.symm) hab
      · rcases cls c hc with ec | ec | ec
        · exact absurd (ea.trans ec.symm) hac
        · exact absurd (H.P_nbr_unique dp eb ec hb hc) hbc
        · exact ⟨c, ec, hc⟩
      · exact ⟨b, eb, hb⟩
    · rcases cls b hb with eb | eb | eb
      · rcases cls c hc with ec | ec | ec
        · exact absurd (eb.trans ec.symm) hbc
        · exact absurd (H.P_nbr_unique dp ea ec ha hc) hac
        · exact ⟨c, ec, hc⟩
      · exact absurd (H.P_nbr_unique dp ea eb ha hb) hab
      · exact ⟨b, eb, hb⟩
    · exact ⟨a, ea, ha⟩
  -- the triangle `q, x, y` of the second layer, with three distinct labels
  obtain ⟨x, y, hxy, dx, dy, ax, ay⟩ := H.Q_two_Q dq
  have txy := H.triangle dq dx dy hxy ax ay
  have lqx := H.tri_lab dq dx dy ax ay txy
  have lqy := H.tri_lab dq dy dx ay ax txy.symm
  have lxy := H.tri_lab dx dy dq txy ax.symm ay.symm
  have dlq := (H.lab_spec dq).2
  have dlx := (H.lab_spec dx).2
  have dly := (H.lab_spec dy).2
  -- two vertices `a, b` of a triangle `a, c, b` whose labels are not adjacent close a `C₈`
  -- through the `P`-partners of their labels
  have close : ∀ a b c, G.dist h a = 2 → G.dist h b = 2 → G.dist h c = 2 → G.Adj a c →
      G.Adj c b → a ≠ b → lab G h a ≠ lab G h b → ¬G.Adj (lab G h a) (lab G h b) → False := by
    intro a b c da db dc aac acb hab lne nadj
    obtain ⟨ala, dla⟩ := H.lab_spec da
    obtain ⟨alb, dlb⟩ := H.lab_spec db
    obtain ⟨ma, dma, ama⟩ := H.P_matched dla
    obtain ⟨mb, dmb, amb⟩ := H.P_matched dlb
    have n1 : ma ≠ lab G h b := fun e => nadj (by rw [e] at ama; exact ama)
    have n2 : mb ≠ lab G h a := fun e => nadj (by rw [e] at amb; exact amb.symm)
    have n3 : ma ≠ mb := by
      rintro rfl
      exact lne (H.P_nbr_unique dma dla dlb ama.symm amb.symm)
    exact H.noC8 (adj_of_dist_one dma) ama.symm ala aac acb alb.symm amb
      (adj_of_dist_one dmb).symm (by nodup)
  by_cases hqx : G.Adj (lab G h q) (lab G h x)
  · exact close q y x dq dy dx ax txy ay.ne lqy
      (fun hqy => lxy (H.P_nbr_unique dlq dlx dly hqx hqy))
  · exact close q x y dq dx dy ay txy.symm ax.ne lqx hqx

end Hyp

end RadiusThree

/-- **The radius-three theorem** (`single-hub/RADIUS-THREE.md`). Let `G` be a finite connected
simple graph and `h` a vertex with at least one neighbour such that every vertex other than `h`
has degree three and every vertex is within distance three of `h`. Then `G` has a simple cycle
of length four or eight. -/
theorem radius_three {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : V)
    (hconn : G.Connected) (hcubic : ∀ v, v ≠ h → G.degree v = 3) (hpos : 0 < G.degree h)
    (hrad : ∀ v, G.dist h v ≤ 3) : HasCycleOfLength G 4 ∨ HasCycleOfLength G 8 := by
  by_contra hn
  exact (RadiusThree.Hyp.mk hconn hcubic hpos hrad (fun h4 => hn (Or.inl h4))
    (fun h8 => hn (Or.inr h8))).false_of_hyp

end MathProofs.ErdosGyarfas.DiameterFour
