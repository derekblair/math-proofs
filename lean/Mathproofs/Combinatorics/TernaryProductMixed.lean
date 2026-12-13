import Mathproofs.Combinatorics.TernaryProductCheck

/-!
# The mixed test: a joint block over several column types

The product test (`ProductHist.blocked_of_product`) fixes a histogram on every column type of
the first three centres. On some profiles no single choice is good enough: the types with few
columns allow only small product sets. The mixed test fixes the histograms `ms` of the large
types only. On the small types `ks`, with block sizes `ps`, it takes every joint histogram `g`
whose symbols of the first three centres stay within the caps `c` (`jointList ks ps c`). Its
test set is the union of the product sets of the histograms `ms ++ g`. The union is disjoint
(`blocked_of_mixedFit`).

* **Joint banks.** Ball `4 + i` meets the union in `Σ_g tail(…)`. That is a tail of the
  product of the large blocks' distributions with the joint distribution
  `Σ_g ∏_j distL g_j h_j` of the small types (packed: `jointP`). `JointBankFor` is a bank that
  holds it for every centre. `jointBankFor_of_checks` gets the bank from the kernel evaluator
  `jointSum`, which walks the joint histograms as a tree and reads the block distributions
  from tables (`distRow`, checked a few rows at a time by `tableRowsOK`). A row of a table
  holds values only; the histograms come from `simplex`, so a subtree's sum depends on the
  path's caps and the deeper rows alone, and the kernel's cache can share it across all
  choices of the outer rows.
* **Mixed shapes.** A mixed shape (`MixedShape`) is a shape with one joint block.
  `mixedSound_of_banks` proves its bounds (`MixedSound`) from the banks of the large blocks,
  the joint bank and one run of `PackedConv.shapeOK`, with the joint bank at position `jpos`
  of the packed order.
* **Profiles.** `mixedFitOK` checks that a mixed shape fits a profile; `blocked_of_mixedFit`
  turns that into `Blocked`, and `blocked_of_mixedCerts` does it for a list of profiles with
  their certificates. `mixedUpTo_seg` and `blocked_of_mixedUpTo` check the list segment by
  segment, which keeps each kernel evaluation small.

Nothing here is specific to a dimension.
-/

namespace ProductMixed
open TernaryCover HammingCover TernaryContingency TernaryNumericRows PackedConv BlockDist
open BlockProduct ProductHist TwoCentre ProductCheck

/-! ## Lists -/

theorem forall2_length {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, Forall2 R l₁ l₂ → l₁.length = l₂.length
  | _, _, Forall2.nil => rfl
  | _, _, Forall2.cons _ h => by simp only [List.length_cons, forall2_length h]

theorem forall2_take {α β : Type} {R : α → β → Prop} :
    ∀ (k : Nat) {l₁ : List α} {l₂ : List β}, Forall2 R l₁ l₂ →
      Forall2 R (l₁.take k) (l₂.take k)
  | 0, _, _, _ => Forall2.nil
  | _ + 1, _, _, Forall2.nil => Forall2.nil
  | k + 1, _, _, Forall2.cons h t => Forall2.cons h (forall2_take k t)

theorem forall2_drop {α β : Type} {R : α → β → Prop} :
    ∀ (k : Nat) {l₁ : List α} {l₂ : List β}, Forall2 R l₁ l₂ →
      Forall2 R (l₁.drop k) (l₂.drop k)
  | 0, _, _, h => h
  | _ + 1, _, _, Forall2.nil => Forall2.nil
  | k + 1, _, _, Forall2.cons _ t => forall2_drop k t

theorem forall2_append {α β : Type} {R : α → β → Prop} :
    ∀ {a₁ : List α} {a₂ : List β} {b₁ : List α} {b₂ : List β}, Forall2 R a₁ a₂ →
      Forall2 R b₁ b₂ → Forall2 R (a₁ ++ b₁) (a₂ ++ b₂)
  | _, _, _, _, Forall2.nil, h => h
  | _, _, _, _, Forall2.cons h t, h' => Forall2.cons h (forall2_append t h')

/-- Two relations on a common list give a relation between the related entries. -/
theorem forall2_zip {α β γ : Type} {R : α → β → Prop} {S : α → γ → Prop}
    {T : β → γ → Prop} (H : ∀ a b c, R a b → S a c → T b c) :
    ∀ {l : List α} {l₁ : List β} {l₂ : List γ}, Forall2 R l l₁ → Forall2 S l l₂ →
      Forall2 T l₁ l₂
  | _, _, _, Forall2.nil, Forall2.nil => Forall2.nil
  | _, _, _, Forall2.cons h t, Forall2.cons h' t' =>
    Forall2.cons (H _ _ _ h h') (forall2_zip H t t')

/-- Entries of the form `f K` against a list `l` with `l.map size = σ.map g`. -/
theorem forall2_of_map {σ : List TripleKind} {ms : List ColorCounts} {f g : TripleKind → Nat}
    {hx : TripleKind → ColorCounts} (hf : ∀ K, hx K ∈ simplex (f K)) (hfg : ∀ K, f K = g K) :
    σ.map g = ms.map size → Forall2 (fun m h => h ∈ simplex (size m)) ms (σ.map hx) := by
  induction σ generalizing ms with
  | nil =>
    intro h
    cases ms with
    | nil => exact Forall2.nil
    | cons _ _ => simp at h
  | cons K σ ih =>
    intro h
    cases ms with
    | nil => simp at h
    | cons m ms =>
      simp only [List.map_cons, List.cons.injEq] at h
      refine Forall2.cons ?_ (ih h.2)
      rw [← h.1, ← hfg K]
      exact hf K

theorem sum_flatMap_map {α β : Type} (G : α → List β) (Φ : β → Nat) :
    ∀ l : List α, ((l.flatMap G).map Φ).sum = (l.map fun x => ((G x).map Φ).sum).sum
  | [] => by simp
  | x :: l => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, sum_flatMap_map G Φ l]

theorem sum_perm {l₁ l₂ : List Nat} (h : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l =>
    simp only [List.sum_cons]
    omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem prod_append' : ∀ l₁ l₂ : List Nat, (l₁ ++ l₂).prod = l₁.prod * l₂.prod
  | [], l₂ => by simp
  | x :: l₁, l₂ => by
    simp only [List.cons_append, List.prod_cons, prod_append' l₁ l₂, Nat.mul_assoc]

/-- Inserting `x` at position `k` multiplies the product by `x`. -/
theorem prod_insert (l : List Nat) (k x : Nat) : (l.take k ++ x :: l.drop k).prod = x * l.prod := by
  have e : l.prod = (l.take k).prod * (l.drop k).prod := by
    rw [← prod_append', List.take_append_drop]
  rw [prod_append', List.prod_cons, e, Nat.mul_left_comm]

theorem mem_insert {α : Type} {l : List α} {k : Nat} {x y : α}
    (h : y ∈ l.take k ++ x :: l.drop k) : y = x ∨ y ∈ l := by
  rcases List.mem_append.mp h with h | h
  · exact Or.inr (List.mem_of_mem_take h)
  · rcases List.mem_cons.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_drop h)

/-- A product of bank elements, times an element of a bank inserted at position `k`. -/
theorem prods_insert {b : List Nat} {q : Nat} (hq : q ∈ b) :
    ∀ (k : Nat) (bs : List (List Nat)) {x : Nat}, x ∈ prods bs →
      q * x ∈ prods (bs.take k ++ b :: bs.drop k)
  | 0, bs, x, hx => mem_mulMap.mpr ⟨q, hq, x, hx, rfl⟩
  | _ + 1, [], x, hx => mem_mulMap.mpr ⟨q, hq, x, hx, rfl⟩
  | k + 1, b0 :: bs, x, hx => by
    obtain ⟨q0, hq0, y, hy, rfl⟩ := mem_mulMap.mp hx
    have h := prods_insert hq k bs hy
    refine mem_mulMap.mpr ⟨q0, hq0, q * y, h, ?_⟩
    exact Nat.mul_left_comm q q0 y

/-! ## Counting a disjoint union -/

theorem count_or_disjoint {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, p x = true → q x = false) →
      count (fun x => p x || q x) xs = count p xs + count q xs
  | [], _ => rfl
  | x :: xs, h => by
    have ih := count_or_disjoint p q xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hb : bit (p x || q x) = bit (p x) + bit (q x) := by
      cases hp : p x
      · simp [bit]
      · simp [bit, h x (by simp) hp]
    simp only [count]
    omega

theorem count_any_disjoint {α β : Type} (P : β → α → Bool) (xs : List α) :
    ∀ G : List β, G.Nodup →
      (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → ∀ x ∈ xs, P g x = true → P g' x = false) →
        count (fun x => G.any fun g => P g x) xs = (G.map fun g => count (P g) xs).sum
  | [], _, _ => by
    simp only [List.any_nil, List.map_nil, List.sum_nil]
    exact count_false xs
  | g :: G, hnd, hdis => by
    obtain ⟨hg, hnd'⟩ := List.nodup_cons.mp hnd
    have e : count (fun x => (g :: G).any fun g' => P g' x) xs =
        count (fun x => P g x || G.any fun g' => P g' x) xs := rfl
    have hsplit := count_or_disjoint (P g) (fun x => G.any fun g' => P g' x) xs (by
      intro x hx hp
      cases h : G.any fun g' => P g' x
      · rfl
      · obtain ⟨g', hg', hP⟩ := List.any_eq_true.mp h
        have hne : g ≠ g' := fun e => hg (e ▸ hg')
        rw [hdis g (by simp) g' (List.mem_cons_of_mem _ hg') hne x hx hp] at hP
        exact absurd hP (by decide))
    rw [e, hsplit, count_any_disjoint P xs G hnd' fun a ha b hb hab =>
      hdis a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab]
    simp only [List.map_cons, List.sum_cons]

theorem bool_or_and (a b c : Bool) : ((a || b) && c) = ((a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The union bound. -/
theorem count_any_and_le {α β : Type} (P : β → α → Bool) (Q : α → Bool) (xs : List α) :
    ∀ G : List β, count (fun x => (G.any fun g => P g x) && Q x) xs ≤
      (G.map fun g => count (fun x => P g x && Q x) xs).sum
  | [] => by
    have h : count (fun x => (([] : List β).any fun g => P g x) && Q x) xs = 0 := by
      simp only [List.any_nil, Bool.false_and]
      exact count_false xs
    omega
  | g :: G => by
    have h1 : count (fun x => ((g :: G).any fun g' => P g' x) && Q x) xs =
        count (fun x => (P g x && Q x) || ((G.any fun g' => P g' x) && Q x)) xs :=
      count_congr_mem fun x _ => bool_or_and _ _ _
    have h2 : count (fun x => (P g x && Q x) || ((G.any fun g' => P g' x) && Q x)) xs ≤
        count (fun x => P g x && Q x) xs + count (fun x => (G.any fun g' => P g' x) && Q x) xs :=
      count_or_le _ _ xs
    have h3 := count_any_and_le P Q xs G
    simp only [List.map_cons, List.sum_cons]
    omega

/-! ## Histograms by column type -/

theorem map_histOf : ∀ {σ : List TripleKind} {l : List ColorCounts}, σ.Nodup →
    l.length = σ.length → σ.map (histOf σ l) = l
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | K :: σ, x :: l, hnd, hl => by
    obtain ⟨hK, hnd'⟩ := List.nodup_cons.mp hnd
    have ih := map_histOf (σ := σ) (l := l) hnd' (by simpa using hl)
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨by simp [histOf], (List.map_inj_left.mpr ?_).trans ih⟩
    intro K' hK'
    have hne : (K == K') = false := by
      cases h : K == K'
      · rfl
      · exact absurd (beq_iff_eq.mp h ▸ hK') hK
    simp only [histOf, List.idxOf_cons, hne, Bool.false_eq_true, ite_false,
      List.getD_cons_succ]

theorem inS_unique {a b c w : List Digit} {m m' : TripleKind → ColorCounts}
    (h : inS a b c m w = true) (h' : inS a b c m' w = true) (K : TripleKind) : m K = m' K := by
  have e := List.all_eq_true.mp h K (mem_allKinds K)
  have e' := List.all_eq_true.mp h' K (mem_allKinds K)
  rw [decide_eq_true_eq] at e e'
  rw [← e, ← e']

/-- The caps used by the histograms `σ.map m = ms ++ g`, split between `ms` and `g`. -/
theorem capSum_split {σb ks : List TripleKind} {ms g : List ColorCounts}
    (hperm : (σb ++ ks).Perm allKinds) (hl : σb.length = ms.length)
    {m : TripleKind → ColorCounts} (hm : (σb ++ ks).map m = ms ++ g) (s : TripleKind → Digit) :
    capSum m s = (List.zipWith (fun K x => comp x (s K)) σb ms).sum +
      (List.zipWith (fun K x => comp x (s K)) ks g).sum := by
  have hb : σb.map m = ms ∧ ks.map m = g := by
    rw [List.map_append] at hm
    exact List.append_inj hm (by rw [List.length_map]; exact hl)
  unfold capSum
  rw [← sum_perm (List.Perm.map (fun K => comp (m K) (s K)) hperm), List.map_append,
    List.sum_append, ← hb.1, ← hb.2, List.zipWith_map_right, List.zipWith_map_right,
    List.zipWith_self, List.zipWith_self]

/-! ## Joint histograms -/

/-- The symbols of the first three centres on a column of type `K`, counted in `x`. -/
def use (K : TripleKind) (x : ColorCounts) : Nat × Nat × Nat :=
  (comp x (representative K).1, comp x (representative K).2.1, comp x (representative K).2.2)

/-- `u ≤ c` in every coordinate. -/
def fits (u c : Nat × Nat × Nat) : Bool :=
  decide (u.1 ≤ c.1) && decide (u.2.1 ≤ c.2.1) && decide (u.2.2 ≤ c.2.2)

theorem fits_iff {u c : Nat × Nat × Nat} :
    fits u c = true ↔ u.1 ≤ c.1 ∧ u.2.1 ≤ c.2.1 ∧ u.2.2 ≤ c.2.2 := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- `c - u` in every coordinate. -/
def sub3 (c u : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 - u.1, c.2.1 - u.2.1, c.2.2 - u.2.2)

/-- The joint histograms on the column types `ks`, with block sizes `ps`, that use at most
`c` of the first three centres' symbols. -/
def jointList : List TripleKind → List Nat → Nat × Nat × Nat → List (List ColorCounts)
  | [], [], _ => [[]]
  | K :: ks, p :: ps, c => (simplex p).flatMap fun x =>
      cond (fits (use K x) c) ((jointList ks ps (sub3 c (use K x))).map (x :: ·)) []
  | _, _, _ => []

theorem jointList_nil (c : Nat × Nat × Nat) : jointList [] [] c = [[]] := rfl

theorem jointList_cons (K : TripleKind) (ks : List TripleKind) (p : Nat) (ps : List Nat)
    (c : Nat × Nat × Nat) :
    jointList (K :: ks) (p :: ps) c = (simplex p).flatMap fun x =>
      cond (fits (use K x) c) ((jointList ks ps (sub3 c (use K x))).map (x :: ·)) [] := rfl

theorem mem_jointList_cons {K : TripleKind} {ks : List TripleKind} {p : Nat} {ps : List Nat}
    {c : Nat × Nat × Nat} {g : List ColorCounts} :
    g ∈ jointList (K :: ks) (p :: ps) c ↔ ∃ x ∈ simplex p, fits (use K x) c = true ∧
      ∃ g' ∈ jointList ks ps (sub3 c (use K x)), g = x :: g' := by
  rw [jointList_cons, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hg⟩
    cases hf : fits (use K x) c with
    | false => simp [hf] at hg
    | true =>
      simp only [hf, Bool.cond_true, List.mem_map] at hg
      obtain ⟨g', hg', rfl⟩ := hg
      exact ⟨x, hx, hf, g', hg', rfl⟩
  · rintro ⟨x, hx, hf, g', hg', rfl⟩
    refine ⟨x, hx, ?_⟩
    simp only [hf, Bool.cond_true, List.mem_map]
    exact ⟨g', hg', rfl⟩

/-- A joint histogram has one histogram of the right size per column type. -/
theorem jointList_sizes : ∀ {ks : List TripleKind} {ps : List Nat} {c : Nat × Nat × Nat}
    {g : List ColorCounts}, g ∈ jointList ks ps c →
      Forall2 (fun p x => x ∈ simplex p) ps g ∧ g.length = ks.length
  | [], [], c, g, h => by
    rw [jointList_nil, List.mem_singleton] at h
    subst h
    exact ⟨Forall2.nil, rfl⟩
  | _ :: _, _ :: _, _, _, h => by
    obtain ⟨x, hx, _, g', hg', rfl⟩ := mem_jointList_cons.mp h
    obtain ⟨h1, h2⟩ := jointList_sizes hg'
    exact ⟨Forall2.cons hx h1, by simp [h2]⟩
  | [], _ :: _, _, _, h => by simp [jointList] at h
  | _ :: _, [], _, _, h => by simp [jointList] at h

/-- A joint histogram stays within the caps. -/
theorem jointList_caps : ∀ {ks : List TripleKind} {ps : List Nat} {c : Nat × Nat × Nat}
    {g : List ColorCounts}, g ∈ jointList ks ps c →
      (List.zipWith (fun K x => comp x (representative K).1) ks g).sum ≤ c.1 ∧
      (List.zipWith (fun K x => comp x (representative K).2.1) ks g).sum ≤ c.2.1 ∧
      (List.zipWith (fun K x => comp x (representative K).2.2) ks g).sum ≤ c.2.2
  | [], [], c, g, h => by
    rw [jointList_nil, List.mem_singleton] at h
    subst h
    simp
  | _ :: _, _ :: _, _, _, h => by
    obtain ⟨x, _, hf, g', hg', rfl⟩ := mem_jointList_cons.mp h
    obtain ⟨h1, h2, h3⟩ := jointList_caps hg'
    obtain ⟨f1, f2, f3⟩ := fits_iff.mp hf
    simp only [use, sub3] at f1 f2 f3 h1 h2 h3
    simp only [List.zipWith_cons_cons, List.sum_cons]
    exact ⟨by omega, by omega, by omega⟩
  | [], _ :: _, _, _, h => by simp [jointList] at h
  | _ :: _, [], _, _, h => by simp [jointList] at h

theorem head_of_mem_branch {K : TripleKind} {x : ColorCounts} {c : Nat × Nat × Nat}
    {L : List (List ColorCounts)} {g : List ColorCounts}
    (h : g ∈ cond (fits (use K x) c) (L.map (x :: ·)) []) : g.head? = some x := by
  cases hf : fits (use K x) c with
  | false => simp [hf] at h
  | true =>
    simp only [hf, Bool.cond_true, List.mem_map] at h
    obtain ⟨g', _, rfl⟩ := h
    rfl

theorem jointList_nodup : ∀ (ks : List TripleKind) (ps : List Nat) (c : Nat × Nat × Nat),
    (jointList ks ps c).Nodup
  | [], [], _ => by simp [jointList_nil]
  | K :: ks, p :: ps, c => by
    rw [jointList_cons]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x _
      cases fits (use K x) c with
      | false => exact List.Pairwise.nil
      | true =>
        exact List.pairwise_map.mpr
          (List.Pairwise.imp (fun h e => h (List.cons.inj e).2) (jointList_nodup ks ps _))
    · refine List.Pairwise.imp ?_ (simplex_nodup p)
      intro x₁ x₂ hne g₁ hg₁ g₂ hg₂ e
      have h1 := head_of_mem_branch hg₁
      have h2 := head_of_mem_branch hg₂
      subst e
      rw [h1] at h2
      exact hne (Option.some.inj h2)
  | [], _ :: _, _ => by simp [jointList]
  | _ :: _, [], _ => by simp [jointList]

/-! ## The joint evaluator -/

/-- `Σ_g ∏_i rows[i][g_i]` over the joint histograms `g` on the types `ks` with block sizes
`ps` within the caps `c`. Row `i` lists one value per histogram of `simplex ps[i]`, in the
order of `simplex`. -/
def jointSum : List TripleKind → List Nat → Nat × Nat × Nat → List (List Nat) → Nat
  | [], [], _, [] => 1
  | K :: ks, p :: ps, c, row :: rows =>
    (List.zipWith (fun x v => cond (fits (use K x) c)
      (v * jointSum ks ps (sub3 c (use K x)) rows) 0) (simplex p) row).sum
  | _, _, _, _ => 0

/-- Rows given by functions: the evaluator sums the products over the joint histograms. -/
theorem jointSum_rows : ∀ (ks : List TripleKind) (ps : List Nat) (φs : List (ColorCounts → Nat))
    (c : Nat × Nat × Nat), ks.length = ps.length → ps.length = φs.length →
    jointSum ks ps c (List.zipWith (fun p φ => (simplex p).map φ) ps φs) =
      ((jointList ks ps c).map fun g => (List.zipWith (fun x φ => φ x) g φs).prod).sum
  | [], [], [], _, _, _ => rfl
  | K :: ks, p :: ps, φ :: φs, c, h1, h2 => by
    have ih := fun c' => jointSum_rows ks ps φs c' (by simpa using h1) (by simpa using h2)
    rw [List.zipWith_cons_cons, jointList_cons, sum_flatMap_map]
    simp only [jointSum, List.zipWith_map_right, List.zipWith_self]
    congr 1
    apply map_congr_mem
    intro x _
    cases fits (use K x) c with
    | false => simp
    | true =>
      simp only [Bool.cond_true, ih, List.map_map]
      rw [← PackedBox.sum_map_mul_left]
      simp only [Function.comp_def, List.zipWith_cons_cons, List.prod_cons]
  | [], _ :: _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, h1, _ => by simp at h1
  | [], [], _ :: _, _, _, h2 => by simp at h2
  | _ :: _, _ :: _, [], _, _, h2 => by simp at h2

/-- The packed joint distribution of the joint histograms `G` against block centres `hs`. -/
def jointP (B : Nat) (G : List (List ColorCounts)) (hs : List ColorCounts) : Nat :=
  (G.map fun g => (List.zipWith (distP B) g hs).prod).sum

/-- The packed distributions of the histograms of size `p`, in the order of `simplex`,
against a centre with histogram `h`. -/
def distRow (B p : Nat) (h : ColorCounts) : List Nat :=
  (simplex p).map fun x => distP B x h

theorem jointSum_distRow {B : Nat} {ks : List TripleKind} {ps : List Nat}
    {hs : List ColorCounts} (c : Nat × Nat × Nat) (h1 : ks.length = ps.length)
    (h2 : ps.length = hs.length) :
    jointSum ks ps c (List.zipWith (distRow B) ps hs) = jointP B (jointList ks ps c) hs := by
  have e := jointSum_rows ks ps (hs.map fun h x => distP B x h) c h1 (by simpa using h2)
  rw [List.zipWith_map_right] at e
  refine e.trans ?_
  unfold jointP
  congr 1
  apply map_congr_mem
  intro g _
  rw [List.zipWith_map_right]

theorem zipWith_tau_prod : ∀ (g : List ColorCounts) (ps : List Nat), g.length = ps.length →
    (List.zipWith (fun x φ => φ x) g (ps.map fun _ => tau)).prod = (g.map tau).prod
  | [], [], _ => rfl
  | x :: g, p :: ps, h => by
    simp only [List.map_cons, List.zipWith_cons_cons, List.prod_cons,
      zipWith_tau_prod g ps (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem jointSum_tau {ks : List TripleKind} {ps : List Nat} (c : Nat × Nat × Nat)
    (h1 : ks.length = ps.length) :
    jointSum ks ps c (ps.map fun p => (simplex p).map tau) =
      ((jointList ks ps c).map fun g => (g.map tau).prod).sum := by
  have e := jointSum_rows ks ps (ps.map fun _ => tau) c h1 (by simp)
  rw [List.zipWith_map_right, List.zipWith_self] at e
  refine e.trans ?_
  congr 1
  apply map_congr_mem
  intro g hg
  exact zipWith_tau_prod g ps ((jointList_sizes hg).2.trans h1)

/-! ## Tables -/

/-- Rows `a, …, a + k - 1` of the table `tab` of size `p` are right. -/
def tableRowsOK (B p : Nat) (tab : List (List Nat)) (a k : Nat) : Bool :=
  (List.range k).all fun i => decide (tab[a + i]? = ((simplex p)[a + i]?).map (distRow B p))

/-- Rows `0, …, a - 1` of the table are right. -/
def TableRowsUpTo (B p : Nat) (tab : List (List Nat)) (a : Nat) : Prop :=
  ∀ i, i < a → tab[i]? = ((simplex p)[i]?).map (distRow B p)

theorem tableRowsUpTo_zero (B p : Nat) (tab : List (List Nat)) : TableRowsUpTo B p tab 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem tableRowsUpTo_shard {B p : Nat} {tab : List (List Nat)} {a k : Nat}
    (h : TableRowsUpTo B p tab a) (hs : tableRowsOK B p tab a k = true) :
    TableRowsUpTo B p tab (a + k) := by
  intro i hi
  by_cases hia : i < a
  · exact h i hia
  · have := List.all_eq_true.mp hs (i - a) (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq, show a + (i - a) = i by omega] at this
    exact this

/-- A table checked row by row is the table of the block distributions. -/
theorem table_eq {B p : Nat} {tab : List (List Nat)}
    (h : TableRowsUpTo B p tab (simplex p).length) (hlen : tab.length = (simplex p).length) :
    tab = (simplex p).map (distRow B p) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases hi : i < (simplex p).length
  · exact h i hi
  · have h1 : tab[i]? = none := List.getElem?_eq_none (by omega)
    have h2 : (simplex p)[i]? = none := List.getElem?_eq_none (by omega)
    simp [h1, h2]

/-! ## Joint banks -/

/-- Check `f` on every choice of one row from each table. -/
def allChoices (f : List (List Nat) → Bool) : List (List (List Nat)) → Bool
  | [] => f []
  | tab :: tabs => tab.all fun row => allChoices (fun rows => f (row :: rows)) tabs

theorem allChoices_sound {B : Nat} : ∀ {ps : List Nat} {tabs : List (List (List Nat))}
    {f : List (List Nat) → Bool},
    Forall2 (fun p tab => tab = (simplex p).map (distRow B p)) ps tabs →
    allChoices f tabs = true → ∀ hs : List ColorCounts,
      Forall2 (fun p h => h ∈ simplex p) ps hs → f (List.zipWith (distRow B) ps hs) = true
  | [], [], _, Forall2.nil, h, _, Forall2.nil => h
  | _ :: _, _ :: _, _, Forall2.cons htab hrest, h, _ :: hs, Forall2.cons hh hhs => by
    subst htab
    simp only [allChoices, List.all_map, List.all_eq_true, Function.comp_apply] at h
    exact allChoices_sound hrest (h _ hh) hs hhs

/-- `bank` holds the packed joint distribution for every centre, its elements pack
distributions of mass `τ`, and `τ` is the number of words of the joint block. -/
def JointBankFor (B : Nat) (ks : List TripleKind) (ps : List Nat) (c : Nat × Nat × Nat)
    (τ : Nat) (bank : List Nat) : Prop :=
  (∀ hs : List ColorCounts, Forall2 (fun p h => h ∈ simplex p) ps hs →
      jointP B (jointList ks ps c) hs ∈ bank) ∧
    (∀ q ∈ bank, Valid B τ q) ∧ τ = ((jointList ks ps c).map fun g => (g.map tau).prod).sum

/-- **Joint banks from kernel checks.** -/
theorem jointBankFor_of_checks {B τ : Nat} {ks : List TripleKind} {ps : List Nat}
    {c : Nat × Nat × Nat} {bank : List Nat} {tabs : List (List (List Nat))}
    (hlen : ks.length = ps.length)
    (htabs : Forall2 (fun p tab => tab = (simplex p).map (distRow B p)) ps tabs)
    (hrows : allChoices (fun rows => bank.contains (jointSum ks ps c rows)) tabs = true)
    (hvalid : bank.all (validOK B τ (ps.sum + 1)) = true)
    (hτ : jointSum ks ps c (ps.map fun p => (simplex p).map tau) = τ) :
    JointBankFor B ks ps c τ bank := by
  refine ⟨?_, fun q hq => valid_of_validOK (List.all_eq_true.mp hvalid q hq), ?_⟩
  · intro hs hhs
    have h := allChoices_sound htabs hrows hs hhs
    rw [jointSum_distRow c hlen (forall2_length hhs)] at h
    exact List.elem_iff.mp h
  · rw [← hτ, jointSum_tau c hlen]

/-! ## Mixed shapes -/

/-- A shape with one joint block. `ms` are the histograms of the large blocks in the packed
order, without the joint block, which sits at position `jpos`; the joint block has the
column types `ks`, the block sizes `ps` and the caps `caps`. -/
structure MixedShape where
  ms : List ColorCounts
  jpos : Nat
  ks : List TripleKind
  ps : List Nat
  caps : Nat × Nat × Nat
  bound : List Nat

/-- The number of words of the joint block. -/
def jointSize (s : MixedShape) : Nat :=
  ((jointList s.ks s.ps s.caps).map fun g => (g.map tau).prod).sum

/-- Whatever the block centres, the tails `T0 + i` of the agreement distribution of the
union are at most `bound[i]`. -/
def MixedBound (T0 : Nat) (s : MixedShape) : Prop :=
  ∀ hb hs : List ColorCounts, Forall2 (fun m h => h ∈ simplex (size m)) s.ms hb →
    Forall2 (fun p h => h ∈ simplex p) s.ps hs → ∀ i, i < s.bound.length →
      ((jointList s.ks s.ps s.caps).map fun g =>
        tail (T0 + i) (convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs)))).sum ≤
          s.bound.getD i 0

def MixedSound (T0 : Nat) (s : MixedShape) : Prop :=
  MixedBound T0 s ∧ s.bound.sum < (s.ms.map tau).prod * jointSize s

theorem sum_addL : ∀ A C : List Nat, (addL A C).sum = A.sum + C.sum
  | [], C => by simp [addL]
  | x :: xs, [] => by simp [addL]
  | x :: xs, y :: ys => by
    simp only [addL, List.sum_cons, sum_addL xs ys]
    omega

/-- Tails of packed distributions add up while the masses stay below `B - 1`. -/
theorem sum_tail_eq_ptail {B : Nat} (hB : 2 ≤ B) (t : Nat) (Ds : List (List Nat))
    (h : (Ds.map List.sum).sum < B - 1) :
    (Ds.map (tail t)).sum = ptail B t ((Ds.map (enc B)).sum) := by
  have key : ∀ Ds : List (List Nat), enc B (Ds.foldr addL []) = (Ds.map (enc B)).sum ∧
      (Ds.foldr addL []).sum = (Ds.map List.sum).sum ∧
      tail t (Ds.foldr addL []) = (Ds.map (tail t)).sum := by
    intro Ds
    induction Ds with
    | nil => exact ⟨rfl, rfl, tail_nil t⟩
    | cons D Ds ih =>
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, enc_addL, sum_addL, tail_addL,
        ih.1, ih.2.1, ih.2.2, and_self]
  obtain ⟨e1, e2, e3⟩ := key Ds
  rw [← e1, ← e3, ptail_enc hB (by rw [e2]; exact h)]

theorem size_of_mem_simplex {p : Nat} {x : ColorCounts} (h : x ∈ simplex p) : size x = p :=
  total_of_mem_simplex h

theorem map_size_of_forall2 : ∀ {ps : List Nat} {g : List ColorCounts},
    Forall2 (fun p x => x ∈ simplex p) ps g → g.map size = ps
  | [], [], Forall2.nil => rfl
  | _ :: _, _ :: _, Forall2.cons hx rest => by
    rw [List.map_cons, size_of_mem_simplex hx, map_size_of_forall2 rest]

theorem sums_joint {g hs : List ColorCounts} {ps : List Nat}
    (hg : Forall2 (fun p x => x ∈ simplex p) ps g) (hh : Forall2 (fun p h => h ∈ simplex p) ps hs) :
    (List.zipWith distL g hs).map List.sum = g.map tau :=
  sums_zipWith (forall2_zip (fun _ x _ hx hh' => by rw [size_of_mem_simplex hx]; exact hh') hg hh)

theorem map_enc_distL (B : Nat) (g hs : List ColorCounts) :
    (List.zipWith distL g hs).map (enc B) = List.zipWith (distP B) g hs := by
  rw [List.map_zipWith]
  congr 1
  funext a b
  exact (distP_eq B a b).symm

/-- **Mixed shapes from banks.** -/
theorem mixedSound_of_banks {B T T0 τ : Nat} (hB : 2 ≤ B) {s : MixedShape}
    {banks : List (List Nat)} {jbank : List Nat}
    (hbanks : Forall2 (fun m b => BankFor B m (tau m) b) s.ms banks)
    (hjoint : JointBankFor B s.ks s.ps s.caps τ jbank)
    (hpos : ∀ m ∈ s.ms, 1 ≤ tau m) (hτ : 1 ≤ τ) (hprod : (s.ms.map tau).prod * τ < B - 1)
    (hT : T0 + s.bound.length ≤ T + 1)
    (hok : shapeOK B T T0 (banks.take s.jpos ++ jbank :: banks.drop s.jpos) s.bound = true)
    (hsum : s.bound.sum < (s.ms.map tau).prod * τ) : MixedSound T0 s := by
  obtain ⟨hmem, hvalid, hτeq⟩ := hjoint
  refine ⟨?_, by rw [jointSize, ← hτeq]; exact hsum⟩
  intro hb hs hhb hhs i hi
  have hlb : s.ms.length = hb.length := forall2_length hhb
  -- the products of the large blocks and of the joint block
  have hA : enc B (convNest (List.zipWith distL s.ms hb)) ∈ prods banks :=
    enc_mem_prods (enc_mem_banks hbanks hhb)
  have hJ := hmem hs hhs
  have hτs : Forall2 (fun b τ => ∀ q ∈ b, Valid B τ q)
      (banks.take s.jpos ++ jbank :: banks.drop s.jpos)
      ((s.ms.map tau).take s.jpos ++ τ :: (s.ms.map tau).drop s.jpos) :=
    forall2_append (forall2_take _ (valid_banks hbanks))
      (Forall2.cons hvalid (forall2_drop _ (valid_banks hbanks)))
  have hposs : ∀ τ' ∈ (s.ms.map tau).take s.jpos ++ τ :: (s.ms.map tau).drop s.jpos, 1 ≤ τ' := by
    intro τ' h
    rcases mem_insert h with rfl | h
    · exact hτ
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
      exact hpos m hm
  have hprods : ((s.ms.map tau).take s.jpos ++ τ :: (s.ms.map tau).drop s.jpos).prod < B - 1 := by
    rw [prod_insert, Nat.mul_comm]
    exact hprod
  have hbound := shapeOK_sound hB hτs hposs hprods hT hok _
    (prods_insert hJ s.jpos banks hA) i hi
  -- the union's distribution, block by block
  have hsplit : ∀ g ∈ jointList s.ks s.ps s.caps,
      List.zipWith distL (s.ms ++ g) (hb ++ hs) =
        List.zipWith distL s.ms hb ++ List.zipWith distL g hs :=
    fun _ _ => List.zipWith_append hlb
  have henc : ∀ g ∈ jointList s.ks s.ps s.caps,
      enc B (convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs))) =
        enc B (convNest (List.zipWith distL s.ms hb)) * (List.zipWith (distP B) g hs).prod := by
    intro g hg
    rw [hsplit g hg, enc_convNest, enc_convNest, List.map_append, prod_append',
      map_enc_distL B g hs]
  have hsums : ∀ g ∈ jointList s.ks s.ps s.caps,
      (convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs))).sum =
        (s.ms.map tau).prod * (g.map tau).prod := by
    intro g hg
    rw [hsplit g hg, sum_convNest, List.map_append, prod_append', sums_zipWith hhb,
      sums_joint (jointList_sizes hg).1 hhs]
  have htotal : ((jointList s.ks s.ps s.caps).map fun g =>
      (convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs))).sum).sum < B - 1 := by
    rw [map_congr_mem hsums, PackedBox.sum_map_mul_left, ← hτeq]
    exact hprod
  have hsum_enc : ((jointList s.ks s.ps s.caps).map fun g =>
      enc B (convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs)))).sum =
        jointP B (jointList s.ks s.ps s.caps) hs * enc B (convNest (List.zipWith distL s.ms hb)) := by
    unfold jointP
    rw [map_congr_mem henc, PackedBox.sum_map_mul_left, Nat.mul_comm]
  have e := sum_tail_eq_ptail hB (T0 + i)
    ((jointList s.ks s.ps s.caps).map fun g => convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs)))
    (by rw [List.map_map]; exact htotal)
  rw [List.map_map, List.map_map] at e
  calc ((jointList s.ks s.ps s.caps).map fun g =>
        tail (T0 + i) (convNest (List.zipWith distL (s.ms ++ g) (hb ++ hs)))).sum
      = ptail B (T0 + i) (jointP B (jointList s.ks s.ps s.caps) hs *
          enc B (convNest (List.zipWith distL s.ms hb))) := by
        rw [← hsum_enc]
        exact e
    _ ≤ s.bound.getD i 0 := hbound

/-! ## Profiles -/

/-- The mixed shape `s`, with its large blocks on the column types `σb` and its joint block
on `s.ks`, fits the profile `p`: the types are all five, the block sizes are those of `p`, the
caps of the joint block leave room for the large blocks, and there are `L - 3` bounds. -/
def mixedFitOK (n L : Nat) (s : MixedShape) (p : TripleMultiplicity) (σb : List TripleKind) :
    Bool :=
  (σb ++ s.ks).isPerm allKinds && decide (σb.map (kindCount p) = s.ms.map size) &&
    decide (s.ks.map (kindCount p) = s.ps) &&
    decide ((List.zipWith (fun K x => comp x (representative K).1) σb s.ms).sum + s.caps.1 ≤
      n - L) &&
    decide ((List.zipWith (fun K x => comp x (representative K).2.1) σb s.ms).sum + s.caps.2.1 ≤
      n - L + 1) &&
    decide ((List.zipWith (fun K x => comp x (representative K).2.2) σb s.ms).sum + s.caps.2.2 ≤
      n - L + 2) &&
    decide (s.bound.length = L - 3)

/-- **The mixed test.** -/
theorem blocked_of_mixedFit {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {s : MixedShape}
    (hs : MixedSound (n - L + 4) s) {p : TripleMultiplicity} {σb : List TripleKind}
    (h : mixedFitOK n L s p σb = true) : Blocked n L p := by
  simp only [mixedFitOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hperm, hsz⟩, hpsz⟩, hc0⟩, hc1⟩, hc2⟩, hlen⟩ := h
  have hperm' : (σb ++ s.ks).Perm allKinds := List.isPerm_iff.mp hperm
  have hnd : (σb ++ s.ks).Nodup := hperm'.nodup_iff.mpr allKinds_nodup
  have hσl : σb.length = s.ms.length := by
    have := congrArg List.length hsz
    simpa using this
  have hksl : s.ks.length = s.ps.length := by rw [← hpsz, List.length_map]
  -- the histograms of a joint histogram `g`
  let mg : List ColorCounts → TripleKind → ColorCounts := fun g => histOf (σb ++ s.ks) (s.ms ++ g)
  have hmap : ∀ g ∈ jointList s.ks s.ps s.caps, (σb ++ s.ks).map (mg g) = s.ms ++ g := by
    intro g hg
    apply map_histOf hnd
    simp only [List.length_append, (jointList_sizes hg).2, hσl]
  have hcaps : ∀ g ∈ jointList s.ks s.ps s.caps,
      capSum (mg g) (fun K => (representative K).1) ≤ n - L ∧
      capSum (mg g) (fun K => (representative K).2.1) ≤ n - L + 1 ∧
      capSum (mg g) (fun K => (representative K).2.2) ≤ n - L + 2 := by
    intro g hg
    obtain ⟨g1, g2, g3⟩ := jointList_caps hg
    rw [capSum_split hperm' hσl (hmap g hg), capSum_split hperm' hσl (hmap g hg),
      capSum_split hperm' hσl (hmap g hg)]
    omega
  -- block sizes
  have hsizes : ∀ g ∈ jointList s.ks s.ps s.caps, ∀ K, size (mg g K) = kindCount p K := by
    intro g hg K
    have e1 : (σb ++ s.ks).map (fun K => size (mg g K)) = ((σb ++ s.ks).map (mg g)).map size := by
      simp only [List.map_map, Function.comp_def]
    have hmapsz : (σb ++ s.ks).map (fun K => size (mg g K)) = (σb ++ s.ks).map (kindCount p) := by
      rw [e1, hmap g hg, List.map_append, List.map_append, hsz, hpsz,
        map_size_of_forall2 (jointList_sizes hg).1]
    exact List.map_inj_left.mp hmapsz K (hperm'.mem_iff.mpr (mem_allKinds K))
  refine blocked_of_testSet hL hLn
    (fun a b c w => (jointList s.ks s.ps s.caps).any fun g => inS a b c (mg g) w)
    (fun i => s.bound.getD i 0) ?_ ?_ ?_
  · -- the union misses the first three balls
    intro a b c ha hb hc _ w hw hS
    obtain ⟨g, hg, hSg⟩ := List.any_eq_true.mp hS
    obtain ⟨h0, h1, h2⟩ := hcaps g hg
    exact inS_outside_three a b c ha hb hc (mg g) h0 h1 h2 w hw hSg
  · -- each further ball
    intro a b c ha hb hc hprof x hx i hi
    subst hprof
    let hx' : TripleKind → ColorCounts := fun K => wordCounts (esub K (ncolsOf a b c x))
    have hhx : ∀ K, hx' K ∈ simplex (kindCount (profileOf a b c) K) :=
      fun K => esub_mem_simplex a b c x (hx.trans ha.symm) K
    refine Nat.le_trans (count_any_and_le _ _ _ _) ?_
    have hterm : ∀ g ∈ jointList s.ks s.ps s.caps,
        count (fun w => inS a b c (mg g) w && inHammingBall x (L - 4 - i) w) (words n) =
          tail (n - L + 4 + i)
            (convNest (List.zipWith distL (s.ms ++ g) (σb.map hx' ++ s.ks.map hx'))) := by
      intro g hg
      rw [count_inS_ball a b c x ha hb hc hx (mg g) _ (by omega),
        show n - (L - 4 - i) = n - L + 4 + i by omega,
        tail_convNest_perm (List.Perm.map (fun K => distL (mg g K) (hx' K)) hperm'.symm),
        ← zipWith_map_map, hmap g hg, List.map_append]
    rw [map_congr_mem hterm]
    apply hs.1 _ _ (forall2_of_map hhx (fun _ => rfl) hsz) ?_ i (by omega)
    rw [← hpsz]
    exact forall2_map_map _ _ s.ks fun K _ => hhx K
  · -- the size of the union
    intro a b c ha hb hc hprof
    subst hprof
    rw [show sumTo (fun i => s.bound.getD i 0) (L - 3) = s.bound.sum by rw [← hlen]; exact sumTo_getD _]
    rw [count_any_disjoint _ _ _ (jointList_nodup _ _ _) (by
      intro g hg g' hg' hne w _ hw
      cases h' : inS a b c (mg g') w
      · rfl
      · exfalso
        apply hne
        have e : (σb ++ s.ks).map (mg g) = (σb ++ s.ks).map (mg g') :=
          List.map_inj_left.mpr fun K _ => inS_unique hw h' K
        rw [hmap g hg, hmap g' hg'] at e
        exact List.append_cancel_left e)]
    have hcount : ∀ g ∈ jointList s.ks s.ps s.caps,
        count (inS a b c (mg g)) (words n) = (s.ms.map tau).prod * (g.map tau).prod := by
      intro g hg
      have h := count_inS a b c (hb.trans ha.symm) (hc.trans ha.symm) (mg g)
      rw [ha] at h
      rw [h]
      have e1 : allKinds.map (blockCount (profileOf a b c) (mg g)) = allKinds.map (tau ∘ mg g) :=
        List.map_inj_left.mpr fun K _ => by
          simp only [blockCount, Function.comp_apply, tau, hsizes g hg K]
      rw [e1, prod_perm (List.Perm.map (tau ∘ mg g) hperm'.symm), ← List.map_map, hmap g hg,
        List.map_append, prod_append']
    rw [map_congr_mem hcount, PackedBox.sum_map_mul_left]
    exact hs.2

/-- Each profile of `profiles` with its certificate `(σb, j)`: mixed shape `j` of `table`,
with its large blocks on the column types `σb`. -/
def mixedCertsOK (n L : Nat) (table : List MixedShape) :
    List TripleMultiplicity → List (List TripleKind × Nat) → Bool
  | [], [] => true
  | p :: ps, (σb, j) :: cs =>
    decide (j < table.length) && mixedFitOK n L (table.getD j ⟨[], 0, [], [], (0, 0, 0), []⟩) p σb &&
      mixedCertsOK n L table ps cs
  | _, _ => false

/-- **Certified mixed criterion.** -/
theorem blocked_of_mixedCerts {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {table : List MixedShape}
    (htable : ∀ s ∈ table, MixedSound (n - L + 4) s) :
    ∀ {profiles : List TripleMultiplicity} {certs : List (List TripleKind × Nat)},
      mixedCertsOK n L table profiles certs = true → ∀ p ∈ profiles, Blocked n L p
  | [], [], _ => fun _ h => nomatch h
  | p :: ps, (σb, j) :: cs, h => by
    simp only [mixedCertsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hj, hfit⟩, hrest⟩ := h
    intro p' hp'
    rcases List.mem_cons.mp hp' with rfl | hp'
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hfit
      exact blocked_of_mixedFit hL hLn (htable _ (List.getElem_mem hj)) hfit
    · exact blocked_of_mixedCerts hL hLn htable hrest p' hp'
  | [], _ :: _, h => by simp [mixedCertsOK] at h
  | _ :: _, [], h => by simp [mixedCertsOK] at h

/-- The first `a` profiles are blocked. Certificates are checked segment by segment
(`mixedUpTo_seg`), which keeps each kernel evaluation small. -/
def MixedUpTo (n L : Nat) (profiles : List TripleMultiplicity) (a : Nat) : Prop :=
  ∀ p ∈ profiles.take a, Blocked n L p

theorem mixedUpTo_zero (n L : Nat) (profiles : List TripleMultiplicity) :
    MixedUpTo n L profiles 0 := by
  intro p hp
  simp at hp

theorem mixedUpTo_seg {n L : Nat} (hL : 3 ≤ L) (hLn : L ≤ n) {table : List MixedShape}
    (htable : ∀ s ∈ table, MixedSound (n - L + 4) s) {profiles : List TripleMultiplicity}
    {certs : List (List TripleKind × Nat)} {a k : Nat} (hprev : MixedUpTo n L profiles a)
    (h : mixedCertsOK n L table ((profiles.drop a).take k) ((certs.drop a).take k) = true) :
    MixedUpTo n L profiles (a + k) := by
  intro p hp
  rw [List.take_add, List.mem_append] at hp
  rcases hp with hp | hp
  · exact hprev p hp
  · exact blocked_of_mixedCerts hL hLn htable h p hp

theorem blocked_of_mixedUpTo {n L : Nat} {profiles : List TripleMultiplicity} {a : Nat}
    (h : MixedUpTo n L profiles a) (ha : profiles.length ≤ a) : ∀ p ∈ profiles, Blocked n L p := by
  intro p hp
  exact h p (by rw [List.take_of_length_le ha]; exact hp)

theorem msound_nil (T0 : Nat) : ∀ s ∈ ([] : List MixedShape), MixedSound T0 s :=
  fun _ h => nomatch h

theorem msound_cons {T0 : Nat} {s : MixedShape} {l : List MixedShape} (h : MixedSound T0 s)
    (t : ∀ s' ∈ l, MixedSound T0 s') : ∀ s' ∈ s :: l, MixedSound T0 s' := by
  intro s' hs'
  rcases List.mem_cons.mp hs' with rfl | h'
  · exact h
  · exact t s' h'

theorem msound_append {T0 : Nat} {l₁ l₂ : List MixedShape}
    (h₁ : ∀ s ∈ l₁, MixedSound T0 s) (h₂ : ∀ s ∈ l₂, MixedSound T0 s) :
    ∀ s ∈ l₁ ++ l₂, MixedSound T0 s := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h₁ s h
  · exact h₂ s h

end ProductMixed

#print axioms ProductMixed.jointBankFor_of_checks
#print axioms ProductMixed.mixedSound_of_banks
#print axioms ProductMixed.blocked_of_mixedFit
#print axioms ProductMixed.blocked_of_mixedCerts
#print axioms ProductMixed.mixedUpTo_seg
#print axioms ProductMixed.blocked_of_mixedUpTo
