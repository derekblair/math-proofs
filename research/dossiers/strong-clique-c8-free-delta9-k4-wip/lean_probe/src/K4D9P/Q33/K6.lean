module

public import K4D10M.SL
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
K4D9P.Q33.K6 — hand lemma `k6_in_33` (DESIGN_NU §4.2; cell (3,3) at Δ = 9; native, Neon review pending). Mathlib.
G C₈-free, C ⊆ G a strong clique, U = {x, y, z} G-independent with n_u = |N_C(u) \ U| ≥ 9, and a 6-set K outside U
complete in C: contradiction. Step 2: for u ∉ K and a C-edge uw with w ∉ K, no a ≠ b in K have u ~ a, w ~ b (C₈
u a c c c c b w). Step 3: a vertex u ∉ K with two C-neighbours outside K misses at most one vertex of K (else u has no
K-neighbour, both C-neighbours see ≥ 5 of K, and u w₁ a c c c b w₂ is a C₈). Step 4: SL on y ≁ z gives w ∉ U ∪ K with
y ~ w ~ z (up to swapping y, z), and x a₁ a₂ a₃ y w z a₄ is a C₈.
-/

@[expose] public section
namespace K4D9P.Q33
open SimpleGraph K4D10M Finset

variable {V : Type*} [DecidableEq V] {G C : SimpleGraph V}

theorem pick {S : Finset V} (T : List V) (h : T.length < S.card) : ∃ x ∈ S, ∀ y ∈ T, x ≠ y := by
  by_contra hn
  push Not at hn
  have hsub : S ⊆ T.toFinset := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := hn x hx
    exact List.mem_toFinset.2 (hxy ▸ hy)
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le T)
  omega

/-- step 2: the C₈ u a c₀ c₁ c₂ c₃ b w -/
theorem k6_ab (hfree : ¬ cycleGraph 8 ⊑ G) {K : Finset V} (hK : K.card = 6)
    (hKG : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) {u w a b : V} (hu : u ∉ K) (hw : w ∉ K) (huw : u ≠ w)
    (hwu : G.Adj w u) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) (hua : G.Adj u a) (hwb : G.Adj w b) : False := by
  obtain ⟨c0, h0, n0⟩ := pick (S := K) [a, b] (by simp [hK])
  obtain ⟨c1, h1, n1⟩ := pick (S := K) [a, b, c0] (by simp [hK])
  obtain ⟨c2, h2, n2⟩ := pick (S := K) [a, b, c0, c1] (by simp [hK])
  obtain ⟨c3, h3, n3⟩ := pick (S := K) [a, b, c0, c1, c2] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at n0 n1 n2 n3
  obtain ⟨n0a, n0b⟩ := n0
  obtain ⟨n1a, n1b, n10⟩ := n1
  obtain ⟨n2a, n2b, n20, n21⟩ := n2
  obtain ⟨n3a, n3b, n30, n31, n32⟩ := n3
  apply hfree
  refine c8_list G u a c0 c1 c2 c3 b w ?_ hua (hKG _ ha _ h0 (Ne.symm n0a)) (hKG _ h0 _ h1 (Ne.symm n10))
    (hKG _ h1 _ h2 (Ne.symm n21)) (hKG _ h2 _ h3 (Ne.symm n32)) (hKG _ h3 _ hb n3b) hwb.symm hwu
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
  repeat' constructor
  all_goals first | (intro h; subst h; contradiction) | (intro h; exact h.elim)

/-- step 3, the C₈ u w₁ a c₀ c₁ c₂ b w₂ -/
theorem k6_two (hfree : ¬ cycleGraph 8 ⊑ G) {K : Finset V} (hK : K.card = 6)
    (hKG : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) {u w1 w2 a b : V} (hu : u ∉ K) (h1 : w1 ∉ K) (h2 : w2 ∉ K)
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (h12 : w1 ≠ w2) (g1 : G.Adj u w1) (g2 : G.Adj w2 u) (ha : a ∈ K) (hb : b ∈ K)
    (hab : a ≠ b) (hwa : G.Adj w1 a) (hwb : G.Adj b w2) : False := by
  obtain ⟨c0, k0, n0⟩ := pick (S := K) [a, b] (by simp [hK])
  obtain ⟨c1, k1, n1⟩ := pick (S := K) [a, b, c0] (by simp [hK])
  obtain ⟨c2, k2, n2⟩ := pick (S := K) [a, b, c0, c1] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at n0 n1 n2
  obtain ⟨n0a, n0b⟩ := n0
  obtain ⟨n1a, n1b, n10⟩ := n1
  obtain ⟨n2a, n2b, n20, n21⟩ := n2
  apply hfree
  refine c8_list G u w1 a c0 c1 c2 b w2 ?_ g1 hwa (hKG _ ha _ k0 (Ne.symm n0a)) (hKG _ k0 _ k1 (Ne.symm n10))
    (hKG _ k1 _ k2 (Ne.symm n21)) (hKG _ k2 _ hb n2b) hwb g2
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
  repeat' constructor
  all_goals first | (intro h; subst h; contradiction) | (intro h; exact h.elim)

omit [DecidableEq V] in
/-- the cover step: for a C-edge uw with u, w ∉ K and a C-edge ab inside K, one of u, w sees a or b -/
theorem k6_cov (hsc : SC G C) {K : Finset V} (hKC : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → C.Adj a b) {u w a b : V}
    (hu : u ∉ K) (hw : w ∉ K) (huw : C.Adj u w) (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b) :
    G.Adj u a ∨ G.Adj u b ∨ G.Adj w a ∨ G.Adj w b := by
  rcases hsc.2 _ _ _ _ huw (hKC a ha b hb hab) with h | h | h | h | h | h | h | h
  · exact absurd (h ▸ ha) hu
  · exact absurd (h ▸ hb) hu
  · exact absurd (h ▸ ha) hw
  · exact absurd (h ▸ hb) hw
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- step 3: a vertex outside K with two C-neighbours outside K misses at most one vertex of K -/
theorem k6_miss (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) {K : Finset V} (hK : K.card = 6)
    (hKC : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → C.Adj a b) {u w1 w2 : V} (hu : u ∉ K) (h1 : w1 ∉ K) (h2 : w2 ∉ K)
    (h12 : w1 ≠ w2) (hc1 : C.Adj u w1) (hc2 : C.Adj u w2) :
    ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj u a ∨ G.Adj u b := by
  have hKG : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := fun a ha b hb hab => hsc.1 (hKC a ha b hb hab)
  have hu1 : u ≠ w1 := C.ne_of_adj hc1
  have hu2 : u ≠ w2 := C.ne_of_adj hc2
  intro a ha b hb hab
  by_contra hn
  push Not at hn
  obtain ⟨na, nb⟩ := hn
  -- u has no neighbour in K
  have hnone : ∀ c ∈ K, ¬ G.Adj u c := by
    intro c hc huc
    have hca : c ≠ a := fun h => na (h ▸ huc)
    have hcb : c ≠ b := fun h => nb (h ▸ huc)
    rcases k6_cov hsc hKC hu h1 hc1 ha hb hab with h | h | h | h
    · exact na h
    · exact nb h
    · exact k6_ab hfree hK hKG hu h1 hu1 (hsc.1 hc1).symm hc ha hca huc h
    · exact k6_ab hfree hK hKG hu h1 hu1 (hsc.1 hc1).symm hc hb hcb huc h
  -- hence each w_i misses at most one vertex of K
  have hw : ∀ w, w ∉ K → C.Adj u w → ∀ c ∈ K, ∀ d ∈ K, c ≠ d → G.Adj w c ∨ G.Adj w d := by
    intro w hw huw c hc d hd hcd
    rcases k6_cov hsc hKC hu hw huw hc hd hcd with h | h | h | h
    · exact absurd h (hnone c hc)
    · exact absurd h (hnone d hd)
    · exact Or.inl h
    · exact Or.inr h
  -- a neighbour a' of w₁ in K
  obtain ⟨a', ha', hwa'⟩ : ∃ a' ∈ K, G.Adj w1 a' := by
    rcases hw w1 h1 hc1 a ha b hb hab with h | h
    · exact ⟨a, ha, h⟩
    · exact ⟨b, hb, h⟩
  -- a neighbour b' ≠ a' of w₂ in K
  obtain ⟨d1, k1, n1⟩ := pick (S := K) [a'] (by simp [hK])
  obtain ⟨d2, k2, n2⟩ := pick (S := K) [a', d1] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at n1 n2
  rcases hw w2 h2 hc2 d1 k1 d2 k2 (Ne.symm n2.2) with h | h
  · exact k6_two hfree hK hKG hu h1 h2 hu1 hu2 h12 (hsc.1 hc1) (hsc.1 hc2).symm ha' k1 (Ne.symm n1) hwa' h.symm
  · exact k6_two hfree hK hKG hu h1 h2 hu1 hu2 h12 (hsc.1 hc1) (hsc.1 hc2).symm ha' k2 (Ne.symm n2.1) hwa' h.symm

/-- step 4: the C₈ x a₁ a₂ a₃ y w z a₄ -/
theorem k6_fin (hfree : ¬ cycleGraph 8 ⊑ G) {K : Finset V} (hK : K.card = 6)
    (hKG : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) {x y z w : V} (hx : x ∉ K) (hy : y ∉ K) (hz : z ∉ K) (hw : w ∉ K)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (mx : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj x a ∨ G.Adj x b) (my : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj y a ∨ G.Adj y b)
    (mz : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj z a ∨ G.Adj z b) (gyw : G.Adj y w) (gwz : G.Adj w z) : False := by
  -- a₄ ∈ N(x) ∩ N(z) ∩ K
  obtain ⟨d1, k1, -⟩ := pick (S := K) [] (by simp [hK])
  obtain ⟨d2, k2, n2⟩ := pick (S := K) [d1] (by simp [hK])
  obtain ⟨d3, k3, n3⟩ := pick (S := K) [d1, d2] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at n2 n3
  obtain ⟨a4, k4, x4, z4⟩ : ∃ a4 ∈ K, G.Adj x a4 ∧ G.Adj z a4 := by
    have p1 := mx d1 k1 d2 k2 (Ne.symm n2); have p2 := mx d1 k1 d3 k3 (Ne.symm n3.1)
    have p3 := mx d2 k2 d3 k3 (Ne.symm n3.2)
    have q1 := mz d1 k1 d2 k2 (Ne.symm n2); have q2 := mz d1 k1 d3 k3 (Ne.symm n3.1)
    have q3 := mz d2 k2 d3 k3 (Ne.symm n3.2)
    have : (G.Adj x d1 ∧ G.Adj z d1) ∨ (G.Adj x d2 ∧ G.Adj z d2) ∨ (G.Adj x d3 ∧ G.Adj z d3) := by tauto
    rcases this with h | h | h
    · exact ⟨d1, k1, h⟩
    · exact ⟨d2, k2, h⟩
    · exact ⟨d3, k3, h⟩
  -- a₁ ∈ N(x) ∩ K, a₁ ≠ a₄
  obtain ⟨e1, l1, m1⟩ := pick (S := K) [a4] (by simp [hK])
  obtain ⟨e2, l2, m2⟩ := pick (S := K) [a4, e1] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at m1 m2
  obtain ⟨a1, k1', x1, n14⟩ : ∃ a1 ∈ K, G.Adj x a1 ∧ a1 ≠ a4 := by
    rcases mx e1 l1 e2 l2 (Ne.symm m2.2) with h | h
    · exact ⟨e1, l1, h, m1⟩
    · exact ⟨e2, l2, h, m2.1⟩
  -- a₃ ∈ N(y) ∩ K, a₃ ≠ a₄, a₁
  obtain ⟨f1, o1, r1⟩ := pick (S := K) [a4, a1] (by simp [hK])
  obtain ⟨f2, o2, r2⟩ := pick (S := K) [a4, a1, f1] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at r1 r2
  obtain ⟨a3, k3', y3, n34, n31⟩ : ∃ a3 ∈ K, G.Adj y a3 ∧ a3 ≠ a4 ∧ a3 ≠ a1 := by
    rcases my f1 o1 f2 o2 (Ne.symm r2.2.2) with h | h
    · exact ⟨f1, o1, h, r1.1, r1.2⟩
    · exact ⟨f2, o2, h, r2.1, r2.2.1⟩
  -- a₂ ∈ K, distinct from a₄, a₁, a₃
  obtain ⟨a2, k2', s2⟩ := pick (S := K) [a4, a1, a3] (by simp [hK])
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at s2
  obtain ⟨n24, n21, n23⟩ := s2
  apply hfree
  refine c8_list G x a1 a2 a3 y w z a4 ?_ x1 (hKG _ k1' _ k2' (Ne.symm n21)) (hKG _ k2' _ k3' n23) y3.symm gyw gwz
    z4 x4.symm
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or, List.nodup_nil, and_true]
  repeat' constructor
  all_goals first | (intro h; subst h; contradiction) | (intro h; exact h.elim)

variable [Fintype V] [DecidableRel G.Adj] [DecidableRel C.Adj]

/-- Theorem `k6_in_33` (DESIGN_NU §4.2) -/
theorem k6_in_33 (hsc : SC G C) (hfree : ¬ cycleGraph 8 ⊑ G) (U K : Finset V) (hU : U.card = 3) (hK : K.card = 6)
    (hKU : ∀ v ∈ K, v ∉ U) (hKC : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → C.Adj a b) (hind : ∀ y ∈ U, ∀ z ∈ U, ¬ G.Adj y z)
    (hn : ∀ x ∈ U, 9 ≤ ((C.neighborFinset x).filter fun w => w ∉ U).card) : False := by
  have hKG : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := fun a ha b hb hab => hsc.1 (hKC a ha b hb hab)
  have hUK : ∀ u ∈ U, u ∉ K := fun u hu hk => hKU u hk hu
  -- each u ∈ U misses at most one vertex of K
  have hm : ∀ u ∈ U, ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj u a ∨ G.Adj u b := by
    intro u hu
    obtain ⟨w1, i1, j1⟩ := pick (S := (C.neighborFinset u).filter fun w => w ∉ U) K.toList
      (by have := hn u hu; simp [hK]; omega)
    obtain ⟨w2, i2, j2⟩ := pick (S := (C.neighborFinset u).filter fun w => w ∉ U) (w1 :: K.toList)
      (by have := hn u hu; simp [hK]; omega)
    simp only [List.mem_cons, forall_eq_or_imp] at j2
    have o1 : w1 ∉ K := fun h => j1 w1 (Finset.mem_toList.2 h) rfl
    have o2 : w2 ∉ K := fun h => j2.2 w2 (Finset.mem_toList.2 h) rfl
    simp only [Finset.mem_filter, mem_neighborFinset] at i1 i2
    exact k6_miss hsc hfree hK hKC (hUK u hu) o1 o2 (Ne.symm j2.1) i1.1 i2.1
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hU
  have mx := hm x (by simp); have my := hm y (by simp); have mz := hm z (by simp)
  have hx : x ∉ K := hUK x (by simp)
  have hy : y ∉ K := hUK y (by simp)
  have hz : z ∉ K := hUK z (by simp)
  -- SL on y ≁ z
  let A := ((C.neighborFinset y).filter fun w => w ∉ ({x, y, z} : Finset V)).filter fun w => ¬ G.Adj w z
  let B := ((C.neighborFinset z).filter fun w => w ∉ ({x, y, z} : Finset V)).filter fun w => ¬ G.Adj w y
  have hA : ∀ a ∈ A, C.Adj y a ∧ ¬ G.Adj a z := fun a ha => by
    simp only [A, Finset.mem_filter, mem_neighborFinset] at ha; exact ⟨ha.1.1, ha.2⟩
  have hB : ∀ b ∈ B, C.Adj z b ∧ ¬ G.Adj b y := fun b hb => by
    simp only [B, Finset.mem_filter, mem_neighborFinset] at hb; exact ⟨hb.1.1, hb.2⟩
  have hnyz : ¬ G.Adj y z := hind y (by simp) z (by simp)
  by_cases hA3 : 2 < A.card
  · by_cases hB3 : 2 < B.card
    · exact hfree (sl G C hsc y z hyz hnyz A B hA hB hA3 hB3)
    · -- w ∈ N_C(z) \ (U ∪ K ∪ B): z ~ w ~ y; cycle with y, z swapped
      obtain ⟨w, iw, jw⟩ := pick (S := (C.neighborFinset z).filter fun w => w ∉ ({x, y, z} : Finset V))
        (K.toList ++ B.toList) (by have := hn z (by simp); rw [List.length_append, Finset.length_toList, Finset.length_toList, hK]; omega)
      simp only [List.mem_append, Finset.mem_toList] at jw
      have wK : w ∉ K := fun h => jw w (Or.inl h) rfl
      have wB : w ∉ B := fun h => jw w (Or.inr h) rfl
      have iw' := iw
      simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at iw'
      obtain ⟨czw, wx, wy, wz⟩ := iw'
      have gwy : G.Adj w y := by
        by_contra h
        exact wB (Finset.mem_filter.2 ⟨iw, h⟩)
      exact k6_fin hfree hK hKG hx hz hy wK hxz hxy (Ne.symm hyz) wx wz wy mx mz my (hsc.1 czw) gwy
  · obtain ⟨w, iw, jw⟩ := pick (S := (C.neighborFinset y).filter fun w => w ∉ ({x, y, z} : Finset V))
      (K.toList ++ A.toList) (by have := hn y (by simp); rw [List.length_append, Finset.length_toList, Finset.length_toList, hK]; omega)
    simp only [List.mem_append, Finset.mem_toList] at jw
    have wK : w ∉ K := fun h => jw w (Or.inl h) rfl
    have wA : w ∉ A := fun h => jw w (Or.inr h) rfl
    have iw' := iw
    simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at iw'
    obtain ⟨cyw, wx, wy, wz⟩ := iw'
    have gwz : G.Adj w z := by
      by_contra h
      exact wA (Finset.mem_filter.2 ⟨iw, h⟩)
    exact k6_fin hfree hK hKG hx hy hz wK hxy hxz hyz wx wy wz mx my mz (hsc.1 cyw) gwz

end K4D9P.Q33
end
