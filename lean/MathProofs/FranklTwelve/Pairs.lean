import MathProofs.FranklTwelve.Fives
import MathProofs.FranklTwelve.Staircase

/-!
# Small pairs forced by negative shares

Apply the supports and weights of Vučković–Živković (2017), Table I, rows 25 and 32.
The forbidden pairs used here are a subset of the earlier configurations in their
table. The argument gives a necessary condition on any twelve-point obstruction.
-/

namespace FranklHeightSix.VZ

open Finset Poonen VaughanCert BM11Cert

variable {F : Finset (Finset ℕ)} {h : ℕ}

/-- The three arguments are the two sizes and the size of the union.
The alternatives are two distinct triples,
two quadruples whose union has five points, or a quadruple in a five-set. -/
def pattern (a b u : ℕ) : Bool :=
  (a == 3 && b == 3 && 3 < u) ||
  (a == 4 && b == 4 && u == 5) ||
  (a == 4 && b == 5 && u == 5)

def HasPair (F : Finset (Finset ℕ)) : Prop :=
  ∃ A ∈ F, ∃ D ∈ F, pattern A.card D.card (A ∪ D).card = true

namespace Row

variable (r : Row)

/-- A code which would yield a forbidden pair with the whole support. -/
def initial (k : ℕ) : List ℕ :=
  r.order.filter fun x => pattern r.m (k + r.size x) (k + r.m)

/-- Codes which would yield a forbidden pair with the chosen member. -/
def conflicts (k x : ℕ) : List ℕ :=
  r.order.filter fun y => pattern (k + r.size x) (k + r.size y) (k + r.size (Nat.lor x y))

/-- Split on a short list of codes before running the share test. -/
def splitCheck (k d tp tn : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], ban, req => r.checkAt k d tp tn ban req
  | x :: xs, ban, req =>
    splitCheck k d tp tn xs (x :: ban) req &&
      (ban.contains x || splitCheck k d tp tn xs (r.conflicts k x ++ ban) (x :: req))

def pairCheck (k d : ℕ) (xs : List ℕ) :=
  r.splitCheck k d (r.target k) 0 xs (r.initial k ++ []) []

variable {r} {k d : ℕ} {B : Finset ℕ}

theorem Cube.split (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    {tp tn : ℕ} {xs : List ℕ}
    (hconf : ∀ x ∈ xs, x ∈ B → ∀ y ∈ r.conflicts k x, y ∉ B) :
    ∀ ban req, r.splitCheck k d tp tn xs ban req = true →
      (∀ x ∈ ban, x ∉ B) → (∀ x ∈ req, x ∈ B) → (tp : ℤ) - tn ≤ r.share k B := by
  induction xs with
  | nil => exact fun _ _ => c.lowerAt v hd
  | cons x xs ih =>
    have hcurr := hconf x (List.mem_cons_self ..)
    have next := ih (fun y hy => hconf y (List.mem_cons_of_mem _ hy))
    intro ban req good hn hi
    rw [splitCheck, Bool.and_eq_true] at good
    by_cases hx : x ∈ B
    · have ha : x ∉ ban := fun hm => hn _ hm hx
      have ht := good.2
      simp only [List.contains_eq_mem, decide_eq_false ha, Bool.false_or] at ht
      refine next _ _ ht ?_ ?_
      · intro y hy
        exact (List.mem_append.mp hy).elim (hcurr hx y) (hn y)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact hi _ h
    · refine next _ _ good.1 ?_ hi
      intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      · exact hn _ h

theorem Cube.pairsAt (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    (none : ¬HasPair F) {tp tn : ℕ} {xs extra : List ℕ}
    (test : r.splitCheck k d tp tn xs (r.initial k ++ extra) [] = true)
    (forbid : ∀ x ∈ extra, x ∉ B) : (tp : ℤ) - tn ≤ r.share k B := by
  have hstart : ∀ x ∈ r.initial k, x ∉ B := by
    intro x hx hxB
    obtain ⟨S, hs, A, ha, hS, hA, hu⟩ := c.sizes x hxB
    apply none
    refine ⟨_, hs, _, ha, ?_⟩
    rw [hS, hA, hu]
    exact (List.mem_filter.mp hx).2
  have hconf : ∀ x ∈ B, ∀ y ∈ r.conflicts k x, y ∉ B := by
    intro x hx y hy hyB
    obtain ⟨f, -, hf, hun⟩ := c.realization
    apply none
    refine ⟨_, (hf x hx).1, _, (hf y hyB).1, ?_⟩
    rw [(hf x hx).2, (hf y hyB).2, hun x hx y hyB, (hf _ (c.unions x hx y hyB)).2]
    exact (List.mem_filter.mp hy).2
  exact c.split v hd (xs := xs) (fun x _ => hconf x) _ _ test
    (fun x hx => (List.mem_append.mp hx).elim (hstart x) (forbid x)) (by simp)

theorem Cube.pairs (c : r.Cube F k B) (v : r.Valid) (hd : ∀ A ∈ F, d ≤ A.card)
    (none : ¬HasPair F) {xs : List ℕ} (test : r.pairCheck k d xs = true) :
    (r.target k : ℤ) ≤ r.share k B := by
  simpa only [Nat.cast_zero, sub_zero] using c.pairsAt v hd none (tp := r.target k)
    (tn := 0) (xs := xs) (extra := []) test (by simp)

end Row

abbrev row25 : Row := ⟨3, 3, 1, wt3 1 1 1, [7], ord_unif3⟩

abbrev row32 : Row := ⟨4, 5, 2, wt4 1 1 1 1, [15], ord_unif4⟩

theorem valid25 : row25.Valid := by
  refine ⟨?_, hord_unif3, by decide⟩
  intro s
  change wt3 1 1 1 (encFin (m := 3) s) = s.card
  rw [sum_fin_eq_wt3]
  have h : (![1, 1, 1] : Fin 3 → ℕ) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  simp [h]

theorem valid32 : row32.Valid := by
  refine ⟨?_, hord_unif4, by decide⟩
  intro s
  change wt4 1 1 1 1 (encFin (m := 4) s) = s.card
  rw [Vaughan.sum_fin_eq_wt4]
  have h : (![1, 1, 1, 1] : Fin 4 → ℕ) = fun _ => 1 := by
    funext i
    fin_cases i <;> rfl
  simp [h]

/-- A family of four-subsets of a nine-set with no common triple uses four
distinct triples per member out of a total of 84. -/
private theorem packing (hn : ¬HasPair F) {D : Finset (Finset ℕ)} {R : Finset ℕ}
    (hr : R.card = 9) (hd : ∀ X ∈ D, X ∈ F ∧ X.card = 4 ∧ X ⊆ R) : D.card ≤ 21 := by
  let pairs := fun X : Finset ℕ => X.powersetCard 3
  have disj : (D : Set (Finset ℕ)).PairwiseDisjoint pairs := by
    intro X hx Y hy hne
    obtain ⟨hX, h4, -⟩ := hd X hx
    obtain ⟨hY, h4', -⟩ := hd Y hy
    apply disjoint_left.mpr
    intro P hp hq
    obtain ⟨hpx, h2⟩ := mem_powersetCard.mp hp
    have hi := card_le_card (subset_inter hpx (mem_powersetCard.mp hq).1)
    have hu := card_union_add_card_inter X Y
    have hu' : 4 < (X ∪ Y).card := by
      by_contra! h
      exact hne ((eq_of_subset_of_card_le subset_union_left
         (by omega : (X ∪ Y).card ≤ X.card)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega : (X ∪ Y).card ≤ Y.card)).symm)
    have h5 : (X ∪ Y).card = 5 := by omega
    apply hn
    exact ⟨_, hX, _, hY, by simp [pattern, h4, h4', h5]⟩
  have sub : D.biUnion pairs ⊆ R.powersetCard 3 := by
    intro P hp
    obtain ⟨X, hx, hm⟩ := mem_biUnion.mp hp
    obtain ⟨hsub, h2⟩ := mem_powersetCard.mp hm
    exact mem_powersetCard.mpr ⟨hsub.trans (hd _ hx).2.2, h2⟩
  have hs := card_le_card sub
  rw [card_biUnion disj, card_powersetCard, hr] at hs
  have he : ∑ X ∈ D, (pairs X).card = ∑ _ ∈ D, 4 := by
    refine sum_congr rfl fun X hx => ?_
    rw [show pairs X = X.powersetCard 3 from rfl, card_powersetCard, (hd _ hx).2.1]
    decide
  rw [he, sum_const, smul_eq_mul] at hs
  change D.card * 4 ≤ 84 at hs
  omega

/-- A negative share at a four-point base requires the base itself to be in F.
In that case singleton traces would give a four-set inside a five-set. -/
private theorem four25 (hd : ∀ A ∈ F, 3 ≤ A.card) (hn : ¬HasPair F)
    {B : Finset ℕ} (c : row25.Cube F 4 B) :
    0 ≤ row25.share 4 B ∨ (0 ∈ B ∧ -2 ≤ row25.share 4 B) := by
  by_cases h0 : 0 ∈ B
  · right
    refine ⟨h0, ?_⟩
    have ban : ∀ y ∈ [1, 2, 4], y ∉ B := by
      obtain ⟨f, -, hf, hun⟩ := c.realization
      intro y hy hyB
      apply hn
      refine ⟨_, (hf 0 h0).1, _, (hf y hyB).1, ?_⟩
      rw [(hf 0 h0).2, (hf y hyB).2, hun 0 h0 y hyB, (hf _ (c.unions 0 h0 y hyB)).2]
      have ok : ∀ i ∈ [1, 2, 4], pattern (4 + row25.size 0) (4 + row25.size i)
          (4 + row25.size (Nat.lor 0 i)) = true := by decide
      exact ok y hy
    exact c.lowerAt (tp := 0) (tn := 2) valid25 hd (forced := []) rfl ban (by simp)
  · left
    exact c.lower valid25 hd (extra := [0]) (forced := []) rfl (by simpa) (by simp)

private def price25 (i : ℕ) : ℤ := if 6 ≤ i then 4 * (i : ℤ) - 18 else 0

private theorem other25 (hd : ∀ A ∈ F, 3 ≤ A.card) (hn : ¬HasPair F)
    {k : ℕ} (hk : k ≤ 9) (hn4 : k ≠ 4) {B : Finset ℕ} (c : row25.Cube F k B) :
    price25 k ≤ row25.share k B := by
  interval_cases k
  · exact c.simple valid25 hd rfl
  · exact c.pairs valid25 hd hn (xs := []) rfl
  · exact c.pairs valid25 hd hn (xs := [3, 5, 6]) rfl
  · exact c.pairs valid25 hd hn (xs := [1, 2, 4]) rfl
  · exact (hn4 rfl).elim
  · exact c.simple valid25 hd rfl
  · exact c.lowerAt (tp := 6) (tn := 0) valid25 hd (extra := []) (forced := []) rfl
      (by simp) (by simp)
  · exact c.lowerAt (tp := 10) (tn := 0) valid25 hd (extra := []) (forced := []) rfl
      (by simp) (by simp)
  · exact c.lowerAt (tp := 14) (tn := 0) valid25 hd (extra := []) (forced := []) rfl
      (by simp) (by simp)
  · exact c.lowerAt (tp := 18) (tn := 0) valid25 hd (extra := []) (forced := []) rfl
      (by simp) (by simp)

/-- Four large bases contribute at least 48. At most 21 four-point bases
can each lose two, so their combined loss cannot cancel this contribution. -/
private theorem exclude25 (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (hd : ∀ A ∈ F, 3 ≤ A.card) (hn : ¬HasPair F) {e : Fin 3 → ℕ}
    (he : Function.Injective e) (hm : univ.image e ∈ F) : False := by
  let S := univ.image e
  let R := ground F \ S
  let bases := F.image (· \ S)
  let gain := fun K : Finset ℕ => row25.share K.card (row25.codes e F K)
  have hr : R.card = 9 := by
    rw [show R = ground F \ S from rfl, card_sdiff, inter_eq_left.2 (subset_ground hm),
      h12, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have sub : ∀ K ∈ bases, K ⊆ R := by
    intro K hk
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hk
    exact sdiff_subset_sdiff (subset_ground ha) subset_rfl
  have cube : ∀ K ∈ bases, row25.Cube F K.card (row25.codes e F K) := by
    intro K hk
    refine Row.make_cube valid25 he hc.closed hm (by decide) ?_ hk
    intro x hx
    change x ∈ [7] at hx
    rw [List.mem_singleton] at hx
    exact gen he univ hm (by rw [hx]; decide)
  let bad := fun K : Finset ℕ => K.card = 4 ∧ K ∈ F
  have hb : (bases.filter bad).card ≤ 21 := by
    apply packing hn hr
    intro K hk
    obtain ⟨hk, h4, hF⟩ := mem_filter.mp hk
    exact ⟨hF, h4, sub K hk⟩
  have lb : ∀ K ∈ bases, ∀ i ≤ K.card, price25 i ≤ gain K + (if bad K then 2 else 0) := by
    intro K hK i hi
    have c := cube K hK
    have hle : 0 ≤ (if bad K then (2 : ℤ) else 0) := by split <;> decide
    have mono : price25 i ≤ price25 K.card := by unfold price25; split_ifs <;> omega
    apply mono.trans
    unfold gain
    by_cases h4 : K.card = 4
    · rw [h4] at c
      conv_lhs => rw [h4]
      conv_rhs => lhs; rw [h4]
      rcases four25 hd hn c with h | ⟨h0, h⟩
      · exact le_add_of_le_of_nonneg h hle
      have hdis : Disjoint K S := by
        obtain ⟨A, -, rfl⟩ := mem_image.mp hK
        exact disjoint_sdiff.symm
      obtain ⟨X, hx, hx0⟩ := mem_image.mp h0
      obtain ⟨hxs, hmem⟩ := (BM11.mem_slice_iff_union hdis).mp hx
      have hp : pullFin e X = ∅ := encFin_inj (by simpa [encFin] using hx0)
      have heq := (BM11.BM11Ctx.pullFin_eq_empty_iff hxs).mp hp
      have hbK : bad K := ⟨h4, by simpa [heq] using hmem⟩
      simp only [hbK, ite_true]
      change (0 : ℤ) ≤ _ + 2
      omega
    · exact le_add_of_le_of_nonneg
        (other25 hd hn ((card_le_card (sub _ hK)).trans hr.le) h4 c) hle
  have hu := budget hc h12 S gain price25 bad 2 lb (by decide) (Row.sum_nonpos valid25 hc h12 he hm)
  change ∑ i ∈ range (R.card + 1), price25 i ≤ ((bases.filter bad).card : ℤ) * 2 at hu
  rw [hr, show ∑ i ∈ range (9 + 1), price25 i = 48 by decide] at hu
  omega

private def price32 (i : ℕ) : ℤ := if 8 ≤ i then 32 else if 7 ≤ i then 24 else 0

private theorem other32 (hd : ∀ A ∈ F, 4 ≤ A.card) (hn : ¬HasPair F)
    {k : ℕ} (hk : k ≤ 8) (hn2 : k ≠ 2) {B : Finset ℕ} (c : row32.Cube F k B) :
    price32 k ≤ row32.share k B := by
  interval_cases k
  · exact c.simple valid32 hd rfl
  · exact c.simple valid32 hd rfl
  · exact (hn2 rfl).elim
  · exact c.pairs valid32 hd hn (xs := [1, 2, 4, 8]) rfl
  · exact c.pairs valid32 hd hn (xs := [0]) rfl
  · exact c.simple valid32 hd rfl
  · exact c.simple valid32 hd rfl
  · exact c.lowerAt (tp := 24) (tn := 0) valid32 hd (extra := []) (forced := []) rfl
      (by simp) (by simp)
  · exact c.lowerAt (tp := 32) (tn := 0) valid32 hd (extra := []) (forced := []) rfl
      (by simp) (by simp)

/-- Any negative two-point base has a trace of size two containing the first point.
These are codes 3, 5 and 9. -/
private theorem two32 (hd : ∀ A ∈ F, 4 ≤ A.card) (hn : ¬HasPair F)
    {B : Finset ℕ} (c : row32.Cube F 2 B) :
    0 ≤ row32.share 2 B ∨ ((∃ x ∈ [3, 5, 9], x ∈ B) ∧ -4 ≤ row32.share 2 B) := by
  by_cases h : ∃ x ∈ [3, 5, 9], x ∈ B
  · right
    exact ⟨h, c.pairsAt valid32 hd hn (xs := [3, 5, 6, 9, 10, 12]) (extra := [])
      (tp := 0) (tn := 4) rfl (by simp)⟩
  · left
    push Not at h
    exact c.pairsAt valid32 hd hn (xs := [6, 10, 12]) (tp := 0) (tn := 0) rfl h

/-- For any fixed two-point trace, its two-point bases must be disjoint.
Otherwise the corresponding two four-sets would have a five-point union. -/
private theorem pack32 (hn : ¬HasPair F) {e : Fin 4 → ℕ} (he : Function.Injective e)
    {R : Finset ℕ} (hr : R.card = 8) (hdis : Disjoint R (univ.image e))
    {D : Finset (Finset ℕ)} (hd : ∀ K ∈ D, K.card = 2 ∧ K ⊆ R)
    (x : ℕ) (hx : x ∈ [3, 5, 9]) :
    (D.filter fun K => x ∈ row32.codes e F K).card ≤ 4 := by
  let T := D.filter fun K => x ∈ row32.codes e F K
  have hit : ∀ K ∈ T, ∃ X ⊆ univ.image e, encFin (pullFin e X) = x ∧ X ∪ K ∈ F := by
    intro K hk
    obtain ⟨hk, h⟩ := mem_filter.mp hk
    obtain ⟨X, hX, hx⟩ := mem_image.mp h
    obtain ⟨hs, hm⟩ := (BM11.mem_slice_iff_union (hdis.mono_left (hd _ hk).2)).mp hX
    exact ⟨X, hs, hx, hm⟩
  have disj : (T : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro K hk L hl hne
    obtain ⟨X, hs, heq, ha⟩ := hit K hk
    obtain ⟨Y, hs', heq', hb⟩ := hit L hl
    have hy : X = Y := pullFin_injOn hs hs' (encFin_inj (heq.trans heq'.symm))
    subst Y
    obtain ⟨hK, sk⟩ := hd K (mem_filter.mp hk).1
    obtain ⟨hL, sl⟩ := hd L (mem_filter.mp hl).1
    apply disjoint_left.mpr
    intro i hi hj
    change i ∈ K at hi
    change i ∈ L at hj
    have hi' := card_pos.mpr (show (K ∩ L).Nonempty from ⟨i, mem_inter.mpr ⟨hi, hj⟩⟩)
    have h3 : (K ∪ L).card = 3 := by
      have := card_union_add_card_inter K L
      by_contra hn3
      exact hne ((eq_of_subset_of_card_le subset_union_left
        (by omega : (K ∪ L).card ≤ K.card)).trans
          (eq_of_subset_of_card_le subset_union_right (by omega : (K ∪ L).card ≤ L.card)).symm)
    have h2 : X.card = 2 := by
      rw [← Row.size_code valid32 he hs, heq]
      exact (show ∀ x ∈ [3, 5, 9], row32.size x = 2 by decide) x hx
    have hh := hdis.symm.mono_left hs
    apply hn
    refine ⟨_, ha, _, hb, ?_⟩
    rw [card_union_of_disjoint (hh.mono_right sk), card_union_of_disjoint (hh.mono_right sl),
      show X ∪ K ∪ (X ∪ L) = X ∪ (K ∪ L) by ext; simp; tauto,
      card_union_of_disjoint (hh.mono_right (union_subset sk sl)), h2, hK, hL, h3]
    decide
  have hl := BM11.sum_card_le_of_pairwiseDisjoint disj
    (fun K hk => (hd K (mem_filter.mp hk).1).2)
  have eq : ∑ K ∈ T, K.card = ∑ _ ∈ T, 2 :=
    sum_congr rfl fun K hk => (hd K (mem_filter.mp hk).1).1
  rw [eq, sum_const, smul_eq_mul, hr] at hl
  change T.card ≤ 4
  omega

/-- At most twelve two-point bases can be negative, losing at most four each.
The largest two bases contribute at least 56. -/
private theorem exclude32 (hc : Counterexample h F) (h12 : (ground F).card = 12)
    (hd : ∀ A ∈ F, 4 ≤ A.card) (hn : ¬HasPair F) {e : Fin 4 → ℕ}
    (he : Function.Injective e) (hm : univ.image e ∈ F) : False := by
  let S := univ.image e
  let R := ground F \ S
  let bases := F.image (· \ S)
  let gain := fun K : Finset ℕ => row32.share K.card (row32.codes e F K)
  have hr : R.card = 8 := by
    rw [show R = ground F \ S from rfl, card_sdiff, inter_eq_left.2 (subset_ground hm),
      h12, card_image_of_injective _ he, card_univ, Fintype.card_fin]
  have sub : ∀ K ∈ bases, K ⊆ R := by
    intro K hk
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hk
    exact sdiff_subset_sdiff (subset_ground ha) subset_rfl
  have cube : ∀ K ∈ bases, row32.Cube F K.card (row32.codes e F K) := by
    intro K hk
    refine Row.make_cube valid32 he hc.closed hm (by decide) ?_ hk
    intro x hx
    change x ∈ [15] at hx
    rw [List.mem_singleton] at hx
    exact gen he univ hm (by rw [hx]; decide)
  let bad := fun K : Finset ℕ => K.card = 2 ∧ ∃ x ∈ [3, 5, 9], x ∈ row32.codes e F K
  have hb : (bases.filter bad).card ≤ 12 := by
    let D := bases.filter (fun K => K.card = 2)
    let T := fun x => D.filter (fun K => x ∈ row32.codes e F K)
    have hD : ∀ K ∈ D, K.card = 2 ∧ K ⊆ R :=
      fun K hk => ⟨(mem_filter.mp hk).2, sub K (mem_filter.mp hk).1⟩
    have b := pack32 hn he hr disjoint_sdiff.symm hD
    have incl : bases.filter bad ⊆ T 3 ∪ T 5 ∪ T 9 := by
      intro K hk
      obtain ⟨hk, h2, x, hx, hmem⟩ := mem_filter.mp hk
      have ht : K ∈ T x := mem_filter.mpr ⟨mem_filter.mpr ⟨hk, h2⟩, hmem⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [ht]
    refine (card_le_card incl).trans ((card_union_le _ _).trans ?_)
    have b3 : (T 3).card ≤ 4 := b _ (by decide)
    have b5 : (T 5).card ≤ 4 := b _ (by decide)
    have b9 : (T 9).card ≤ 4 := b _ (by decide)
    have := card_union_le (T 3) (T 5)
    omega
  have lb : ∀ K ∈ bases, ∀ i ≤ K.card, price32 i ≤ gain K + (if bad K then 4 else 0) := by
    intro K hK i hi
    have c := cube K hK
    have hle : 0 ≤ (if bad K then (4 : ℤ) else 0) := by split <;> decide
    have mono : price32 i ≤ price32 K.card := by unfold price32; split_ifs <;> omega
    apply mono.trans
    unfold gain
    by_cases h2 : K.card = 2
    · rw [h2] at c
      conv_lhs => rw [h2]
      conv_rhs => lhs; rw [h2]
      rcases two32 hd hn c with h | ⟨hm, h⟩
      · exact le_add_of_le_of_nonneg h hle
      have hbK : bad K := ⟨h2, hm⟩
      simp only [hbK, ite_true]
      change (0 : ℤ) ≤ _ + 4
      omega
    · exact le_add_of_le_of_nonneg
        (other32 hd hn ((card_le_card (sub _ hK)).trans hr.le) h2 c) hle
  have hu := budget hc h12 S gain price32 bad 4 lb (by decide) (Row.sum_nonpos valid32 hc h12 he hm)
  change ∑ i ∈ range (R.card + 1), price32 i ≤ ((bases.filter bad).card : ℤ) * 4 at hu
  rw [hr, show ∑ i ∈ range (8 + 1), price32 i = 56 by decide] at hu
  omega

/-- A counterexample has a pair of one of the three indicated types. -/
theorem forced_pair (hc : Counterexample h F) (h12 : (ground F).card = 12) :
    HasPair F := by
  by_contra hn
  have hd : ∀ A ∈ F, 3 ≤ A.card := fun _ ha => hc.three_le_card ha
  by_cases ht : ∃ A ∈ F, A.card = 3
  · obtain ⟨A, ha, heq⟩ := ht
    obtain ⟨e, he, hs⟩ := enumerate heq
    have hm : univ.image e ∈ F := hs.symm ▸ ha
    exact exclude25 hc h12 hd hn he hm
  have hd' : ∀ A ∈ F, 4 ≤ A.card := by
    intro A ha
    have := hd A ha
    have : A.card ≠ 3 := fun h => ht ⟨A, ha, h⟩
    omega
  obtain ⟨A, ha, hA⟩ := small_member hc h12
  obtain ⟨e, he, hs⟩ := enumerate (hA.resolve_left fun h => ht ⟨A, ha, h⟩)
  have hm : univ.image e ∈ F := hs.symm ▸ ha
  exact exclude32 hc h12 hd' hn he hm

/-- Union closure turns two four-sets on five points into a four-set in a five-set. -/
def SmallObstruction (F : Finset (Finset ℕ)) : Prop :=
  (∃ A ∈ F, ∃ D ∈ F, A.card = 3 ∧ D.card = 3 ∧ A ≠ D) ∨
    (∃ A ∈ F, ∃ D ∈ F, A.card = 4 ∧ D.card = 5 ∧ A ⊆ D)

theorem obstruction (hc : Counterexample h F) (h12 : (ground F).card = 12) :
    SmallObstruction F := by
  obtain ⟨A, ha, D, hd, hp⟩ := forced_pair hc h12
  simp only [pattern, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
  rcases hp with ((⟨⟨hA, hD⟩, hu⟩ | ⟨⟨hA, _⟩, hu⟩) | ⟨⟨hA, hD⟩, hu⟩)
  · left
    refine ⟨_, ha, _, hd, hA, hD, ?_⟩
    rintro rfl
    simp [hA] at hu
  · exact Or.inr ⟨_, ha, _, hc.closed _ ha _ hd, hA, hu, subset_union_left⟩
  · have eq : A ∪ D = D := eq_of_subset_of_card_le subset_union_right (by omega) |>.symm
    exact Or.inr ⟨_, ha, _, hd, hA, hD, union_eq_right.mp eq⟩

end FranklHeightSix.VZ
