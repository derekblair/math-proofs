import MathProofs.HasseJump.BagSelectPrefixOffers

/-! # Exact prefix counts by screening the bounded offers

For each prefix check just the prefix offers. Counting distinct
full components both recognizes minimal cuts and supplies their weights.
The wide search occurs only in the specification. The number of offers
examined can still exceed the number of selected cuts.
-/

namespace HasseJump.Frontier.Detour.Select
open Finset Patch

variable {n b k p : ℕ} {G : Fin n → Fin n → Bool} {U S : Area n}
  {L : Finset (Area n)} {F : Source n}

theorem minimal_iff_sides (sym : ∀ x y, G x y = G y x) :
    Minimal G U S ↔ S ⊆ U ∧ 2 ≤ (sides G U S).card := by
  refine ⟨fun m => ⟨m.1,two_sides m⟩,?_⟩
  rintro ⟨sub,many⟩
  obtain ⟨A,hA,B,hB,diff⟩ := one_lt_card.mp many
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hB
  obtain ⟨ma,fullA⟩ := mem_filter.mp ha
  obtain ⟨mb,fullB⟩ := mem_filter.mp hb
  refine ⟨sub,a,ma,b,mb,fun e => diff (congrArg (sideOf G U S) e),?_,fun x mx =>
    ⟨linkBit_iff.mp (fullA x mx),linkBit_iff.mp (fullB x mx)⟩⟩
  intro ab
  apply diff
  ext w
  rw [mem_sideOf,mem_sideOf]
  constructor
  · rintro ⟨mw,eq | aw⟩
    · exact ⟨mw,.inr (eq ▸ ab.flip sym)⟩
    exact ⟨mw,.inr ((ab.flip sym).trans aw ma)⟩
  rintro ⟨mw,eq | bw⟩
  · exact ⟨mw,.inr (eq ▸ ab)⟩
  exact ⟨mw,.inr (ab.trans bw mb)⟩

/-- Restrict to the current prefix before testing for two full sides. -/
def screen (G : Fin n → Fin n → Bool) (L : Finset (Area n)) (b k : ℕ) : Source n :=
  fun U => (prefixOffers L b k U).filter fun S =>
    S ⊆ U ∧ S.card ≤ k ∧ nearBit L b S = true ∧ 2 ≤ (fullParts G U S).card

theorem mem_screen (sym : ∀ x y, G x y = G y x) :
    S ∈ screen G L b k U ↔ Minimal G U S ∧ S.card ≤ k ∧ nearBit L b S = true := by
  rw [screen,mem_filter,fullParts_eq sym,minimal_iff_sides sym]
  constructor
  · rintro ⟨_,sub,small,near,many⟩
    exact ⟨⟨sub,many⟩,small,near⟩
  rintro ⟨⟨sub,many⟩,small,near⟩
  exact ⟨prefixOffers_mem sub small (near_iff.mp near),sub,small,near,many⟩

theorem screen_eq (sym : ∀ x y, G x y = G y x) :
    screen G L b k U = retained G k (nearBit L b) U := by
  ext S
  rw [mem_screen sym,retained,mem_filter]
  constructor
  · rintro ⟨m,sz,near⟩
    exact ⟨mem_cuts_wide sym m sz (by omega),near⟩
  rintro ⟨hit,near⟩
  obtain ⟨m,sz⟩ := minimal_of_mem_cuts sym hit
  exact ⟨m,sz,near⟩

theorem screen_card (size : ∀ C ∈ L, C.card ≤ p) :
    (screen G L b k U).card ≤ prefixBound n L.card p b k :=
  (card_filter_le _ _).trans ((prefixOffers_card size).trans
    (prefixBound_le _ _ ((card_le_univ _).trans_eq (Fintype.card_fin n))))

/-- A census for arbitrary block lists, including overlapping blocks.
Evaluate the component count once per eligible offer. Zero weights
make a separate minimality test unnecessary. -/
def screenWeight (G : Fin n → Fin n → Bool) (L : Finset (Area n)) (b k : ℕ)
    (U : Area n) : ℕ :=
  ∑ S ∈ (prefixOffers L b k U).filter (fun S => S ⊆ U ∧ S.card ≤ k ∧ nearBit L b S = true),
    let f := (fullParts G U S).card
    f * (f - 1)

theorem screenWeight_total (sym : ∀ u v, G u v = G v u) :
    screenWeight G L b k U = total G U (screen G L b k U) := by
  symm
  simp only [total,screenWeight,screen,fullParts_eq sym]
  refine sum_subset ?_ ?_
  · intro T h
    obtain ⟨m,sub,sz,near,_⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,sub,sz,near⟩
  intro T h miss
  obtain ⟨m,sub,sz,near⟩ := mem_filter.mp h
  have low : ¬ 2 ≤ (sides G U T).card := fun many =>
    miss (mem_filter.mpr ⟨m,sub,sz,near,many⟩)
  change weight G U T = 0
  rw [weight,show (sides G U T).card - 1 = 0 by omega,mul_zero]

theorem screenWeight_eq (sym : ∀ x y, G x y = G y x) :
    screenWeight G L b k U = total G U (retained G k (nearBit L b) U) := by
  rw [screenWeight_total sym,screen_eq sym]

theorem screenWeight_bounds (sym : ∀ x y, G x y = G y x) :
    (screen G L b k U).card * 2 ≤ screenWeight G L b k U ∧
    screenWeight G L b k U ≤ (screen G L b k U).card * (n*n) := by
  rw [screenWeight_total sym]
  let R := screen G L b k U
  have bounds (T) (h : T ∈ R) := weight_bounds ((mem_screen sym).mp h).1
  have lo : (∑ _T ∈ R, 2 : ℕ) ≤ ∑ T ∈ R, weight G U T :=
    sum_le_sum fun T h => (bounds T h).1
  have hi : (∑ T ∈ R, weight G U T) ≤ ∑ _T ∈ R, n*n :=
    sum_le_sum fun T h => (bounds T h).2
  simp only [sum_const,smul_eq_mul] at lo hi
  exact ⟨lo,hi⟩

/-- Certify any submitted finite family using a bounded reference sum. -/
theorem counted_iff_screenWeight (sym : ∀ x y, G x y = G y x) :
    Counted G k F (nearBit L b) U ↔
      F U ⊆ screen G L b k U ∧ total G U (F U) = screenWeight G L b k U := by
  rw [Counted,screenWeight_eq sym]
  exact and_congr (Iff.intro
    (fun h _ m => (mem_screen sym).mpr (h _ m))
    (fun h _ m => (mem_screen sym).mp (h m))) Iff.rfl

theorem screen_along (sym : ∀ x y, G x y = G y x) (L : Finset (Area n)) (b k : ℕ)
    (vs : List (Fin n)) :
    Along (Counted G k (screen G L b k) (nearBit L b)) vs := by
  have step (V) : Counted G k (screen G L b k) (nearBit L b) V :=
    (counted_iff sym).mpr (screen_eq sym)
  induction vs with
  | nil => exact step ∅
  | cons v vs ih => exact ⟨step _,ih⟩

/-- Include the empty prefix even when the order is empty. -/
def peakWeight (G : Fin n → Fin n → Bool) (L : Finset (Area n)) (b k : ℕ) : List (Fin n) → ℕ
  | [] => screenWeight G L b k ∅
  | v :: vs => max (screenWeight G L b k (insert v vs.toFinset))
      (peakWeight G L b k vs)

theorem peakWeight_le_iff (vs : List (Fin n)) (c : ℕ) :
    peakWeight G L b k vs ≤ c ↔ Along (fun V => screenWeight G L b k V ≤ c) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [peakWeight,Along,max_le_iff,ih]

end HasseJump.Frontier.Detour.Select

namespace HasseJump.Frontier.Exact.Corridor
open HasseTreedepth Param Finset Detour.Patch Detour.Select Detour.Guide
open Transfer.Traversal (Solution)

variable {P : Poset} {b k p : ℕ} {L : Finset (Detour.Area P.code.N)}
  {vs : List (Fin P.code.N)}

theorem screen_decides (tree : Layout (graph P) b L univ)
    (nd : vs.Nodup) (all : vs.toFinset = univ) :
    accepts P (panel P vs k (screen (graph P) L b k)) k = true ↔
      treewidth (HasseAdj P.code.rel) ≤ k :=
  selected_iff (linked_down _) (linked_empty _) linked_compatible nd all
    ((screen_along (graph_sym P) L b k vs).imp fun _ h => tree.counted (graph_sym P) h)

/-- The weighted peak controls the size of the subsequent directory.
The cost of testing the prefix offers is separate. -/
theorem screen_length (size : ∀ C ∈ L, C.card ≤ p) :
    let F := screen (graph P) L b k
    let q := min (prefixBound P.code.N L.card p b k) (peakWeight (graph P) L b k vs / 2)
    (panel P vs k F).length ≤ (1 + vs.length * (q + q*q)) * 2^(k+1) + 1 := by
  let F := screen (graph P) L b k
  have peak := (peakWeight_le_iff (G := graph P) (L := L) (b := b) (k := k) vs _).mp le_rfl
  apply panel_length
  refine peak.imp fun U h => le_min (screen_card size) ?_
  have lo := (screenWeight_bounds (G := graph P) (L := L) (b := b) (k := k) (U := U)
    (graph_sym P)).1
  have le : (F U).card * 2 ≤ peakWeight (graph P) L b k vs := lo.trans h
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr le

theorem screen_both (tree : Layout (graph P) b L univ)
    (nd : vs.Nodup) (all : vs.toFinset = univ) :
    Both P (recover P vs (screen (graph P) L b)) :=
  counted_both (offer := screen (graph P) L b) tree nd all
    (screen_along (graph_sym P) L b _ vs)

def guidedScreen (P : Poset) (t p : ℕ) : Option Solution :=
  (guide (graph P) t p).map fun h =>
    recover P (List.finRange P.code.N) (screen (graph P) (h.blocks p) (5*t+1))

theorem guidedScreen_spec (P : Poset) (t : ℕ) (pos : 0 < p) :
    match guidedScreen P t p with
    | none => ∀ M, Layout (graph P) t M univ → ¬ (∀ C ∈ M, C.card ≤ p)
    | some s => Both P s := by
  unfold guidedScreen
  cases e : guide (graph P) t p with
  | none =>
    have h := guide_spec (t := t) (graph_sym P) pos
    rw [e] at h
    exact h
  | some h =>
    exact screen_both (guide_blocks pos e).1 (List.nodup_finRange _) (by ext; simp)

end HasseJump.Frontier.Exact.Corridor
