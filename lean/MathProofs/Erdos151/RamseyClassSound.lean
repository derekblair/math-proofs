import MathProofs.Erdos151.RamseyClassRows

/-! Every row follows from the frozen layer conditions, and a checked
tree of cases refutes its configuration. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151
open Frozen

variable {A : SimpleGraph (Fin 34)} {L : Fin 34 → Finset (Fin 6)} {cfg : Config}

/-- The value of an unknown: the edges from one class to another. -/
def val (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (cfg : Config)
    (p : Fin cfg.n × Fin cfg.n) : ℤ :=
  links A (cls L (cfg.lab p.1)) (cls L (cfg.lab p.2))

/-- The unknowns as a finite set. -/
def Config.unknowns (cfg : Config) : Finset (Fin cfg.n × Fin cfg.n) := cfg.unknownList.toFinset

/-- A row holds when the values of the configuration satisfy it. -/
def Holds (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (cfg : Config)
    (r : Row cfg.n) : Prop :=
  (r.row cfg).bound ≤ ∑ p ∈ cfg.unknowns, (r.row cfg).coeff p * val A L cfg p

/-- The facts about a labeling that every row uses. -/
structure Ctx (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (cfg : Config) :
    Prop extends Rows A L where
  covers : CoversBlanks A L
  sees : SeesRows A L
  labels : ∀ x, L x ∈ univ.image cfg.lab
  inj : Function.Injective cfg.lab
  sizes : ∀ i, (cls L (cfg.lab i)).card = cfg.size i
  mass : mass A univ = cfg.total

section Facts

/-- The unknowns have no repetitions. -/
theorem Config.unknownList_nodup (cfg : Config) : cfg.unknownList.Nodup := by
  rw [Config.unknownList, List.nodup_flatMap]
  refine ⟨fun i _ => List.Nodup.map (fun a b h => (Prod.mk.inj h).2)
    (List.Nodup.filter _ (List.nodup_finRange _)), (List.nodup_finRange _).imp ?_⟩
  intro a b hab
  apply List.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j', -, hj⟩ := List.mem_map.mp hy
  exact hab (Prod.mk.inj hj).1.symm

theorem val_nonneg (A L cfg) (p : Fin cfg.n × Fin cfg.n) : 0 ≤ val A L cfg p := Nat.cast_nonneg _

theorem Rows.val_apart (h : Rows A L) {i j : Fin cfg.n} (hd : ¬ Disjoint (cfg.lab i) (cfg.lab j)) :
    val A L cfg (i, j) = 0 := by
  unfold val
  apply Nat.cast_eq_zero.mpr
  apply sum_eq_zero
  intro x m
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y n
  have d := h.apart x y (mem_neighbors.mp n).2
  rw [mem_cls.mp m, mem_cls.mp (mem_neighbors.mp n).1] at d
  exact hd d

theorem Rows.val_diag (h : Rows A L) {i : Fin cfg.n} (hne : cfg.lab i ≠ ∅) :
    val A L cfg (i, i) = 0 := by
  unfold val
  apply Nat.cast_eq_zero.mpr
  apply links_independent
  intro x y m n e
  have d := h.apart x y e
  rw [mem_cls.mp m, mem_cls.mp n] at d
  exact hne (eq_empty_of_forall_notMem fun c hc => Finset.disjoint_left.mp d hc hc)

/-- The sum over the unknowns is the double sum over the positions. -/
theorem sum_unknowns (_h : Rows A L) (f : Fin cfg.n × Fin cfg.n → ℤ)
    (hf : ∀ i j, ¬ Disjoint (cfg.lab i) (cfg.lab j) → f (i, j) = 0) :
    ∑ p ∈ cfg.unknowns, f p = ∑ i, ∑ j, f (i, j) := by
  have key : cfg.unknowns = (univ ×ˢ univ).filter fun p => Disjoint (cfg.lab p.1) (cfg.lab p.2) := by
    ext ⟨a, b⟩
    simp only [Config.unknowns, Config.unknownList, List.mem_toFinset, List.mem_flatMap,
      List.mem_map, List.mem_filter, List.mem_finRange, mem_filter, mem_product, mem_univ,
      decide_eq_true_eq, Prod.mk.injEq, true_and, and_true]
    constructor
    · rintro ⟨a', b', hd, rfl, rfl⟩
      exact hd
    · intro hd
      exact ⟨a, b, hd, rfl, rfl⟩
  rw [key, sum_filter, sum_product]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  by_cases c : Disjoint (cfg.lab i) (cfg.lab j)
  · simp [c]
  · simp [c, hf i j c]

/-- The classes at the positions cover the residual vertices. -/
theorem Ctx.biUnion_univ (ctx : Ctx A L cfg) :
    univ.biUnion (fun i => cls L (cfg.lab i)) = univ := by
  ext x
  constructor
  · intro _
    exact mem_univ _
  · intro _
    obtain ⟨i, _, hi⟩ := mem_image.mp (ctx.labels x)
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_cls.mpr hi.symm⟩

/-- The classes at a set of positions are pairwise disjoint. -/
theorem Ctx.pairwise (ctx : Ctx A L cfg) (T : Finset (Fin cfg.n)) :
    (↑T : Set (Fin cfg.n)).PairwiseDisjoint (fun i => cls L (cfg.lab i)) :=
  fun _ _ _ _ h => cls_disjoint (ctx.inj.ne h)

/-- The edges from one class to all others. -/
theorem Ctx.sum_val_fst (ctx : Ctx A L cfg) (i : Fin cfg.n) :
    ∑ j, val A L cfg (i, j) = links A (cls L (cfg.lab i)) univ := by
  change ∑ j, ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) = _
  rw [show ((links A (cls L (cfg.lab i)) univ : ℕ) : ℤ) =
      ((links A (cls L (cfg.lab i)) (univ.biUnion fun i => cls L (cfg.lab i)) : ℕ) : ℤ) from
    congrArg (fun s : Finset (Fin 34) => ((links A (cls L (cfg.lab i)) s : ℕ) : ℤ))
      ctx.biUnion_univ.symm,
    show ((links A (cls L (cfg.lab i)) (univ.biUnion fun i => cls L (cfg.lab i)) : ℕ) : ℤ) =
      ((links A (univ.biUnion fun i => cls L (cfg.lab i)) (cls L (cfg.lab i)) : ℕ) : ℤ) from
    congrArg (fun n : ℕ => (n : ℤ))
      (links_flip A (cls L (cfg.lab i)) (univ.biUnion fun i => cls L (cfg.lab i))),
    links_groups (B := fun j : Fin cfg.n => cls L (cfg.lab j)) (J := univ) (ctx.pairwise univ),
    Nat.cast_sum]
  exact sum_congr rfl fun j _ =>
    congrArg (fun n : ℕ => (n : ℤ)) (links_flip A (cls L (cfg.lab i)) (cls L (cfg.lab j)))

/-- The edges from all other classes to one class. -/
theorem Ctx.sum_val_snd (ctx : Ctx A L cfg) (i : Fin cfg.n) :
    ∑ j, val A L cfg (j, i) = links A (cls L (cfg.lab i)) univ := by
  change ∑ j, ((links A (cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) : ℤ) = _
  rw [show ((links A (cls L (cfg.lab i)) univ : ℕ) : ℤ) =
      ((links A (cls L (cfg.lab i)) (univ.biUnion fun i => cls L (cfg.lab i)) : ℕ) : ℤ) from
    congrArg (fun s : Finset (Fin 34) => ((links A (cls L (cfg.lab i)) s : ℕ) : ℤ))
      ctx.biUnion_univ.symm,
    show ((links A (cls L (cfg.lab i)) (univ.biUnion fun i => cls L (cfg.lab i)) : ℕ) : ℤ) =
      ((links A (univ.biUnion fun i => cls L (cfg.lab i)) (cls L (cfg.lab i)) : ℕ) : ℤ) from
    congrArg (fun n : ℕ => (n : ℤ))
      (links_flip A (cls L (cfg.lab i)) (univ.biUnion fun i => cls L (cfg.lab i))),
    links_groups (B := fun j : Fin cfg.n => cls L (cfg.lab j)) (J := univ) (ctx.pairwise univ),
    Nat.cast_sum]

/-- The degree sum over the classes at a set of positions. -/
theorem Ctx.mass_positions (ctx : Ctx A L cfg) (T : Finset (Fin cfg.n)) :
    ∑ i ∈ T, ∑ j ∈ T, val A L cfg (i, j) = Erdos151.mass A (T.biUnion fun i => cls L (cfg.lab i)) := by
  change ∑ i ∈ T, ∑ j ∈ T, ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) = _
  rw [mass_classes_fun cfg.lab ctx.inj T]
  push_cast
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => rfl

/-- A union of classes at positions is a union of classes at their labels. -/
theorem biUnion_comp_image (S : Finset (Fin cfg.n)) :
    S.biUnion (fun i => cls L (cfg.lab i)) = (S.image cfg.lab).biUnion (cls L) := by
  ext x
  constructor
  · intro h
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨cfg.lab i, mem_image.mpr ⟨i, hi, rfl⟩, hx⟩
  · intro h
    obtain ⟨c, hc, hx⟩ := mem_biUnion.mp h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    exact mem_biUnion.mpr ⟨i, hi, hx⟩

/-- A union of classes is the set of vertices with a label in the family. -/
theorem biUnion_cls (S : Finset (Finset (Fin 6))) :
    S.biUnion (cls L) = univ.filter fun x => L x ∈ S := by
  ext x
  simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_cls]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨_, h, rfl⟩

/-- The classes with labels inside a set of marks cover its vertices. -/
theorem Ctx.inside_biUnion (ctx : Ctx A L cfg) (K : Finset (Fin 6)) :
    (cfg.insideList K).toFinset.biUnion (fun i => cls L (cfg.lab i)) = Frozen.inside L K := by
  rw [biUnion_comp_image]
  have e : (cfg.insideList K).toFinset.image cfg.lab = (univ.image cfg.lab).filter (· ⊆ K) := by
    ext c
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩,
        of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩
    · intro h
      obtain ⟨hc, hK⟩ := mem_filter.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_finRange i, decide_eq_true hK⟩), rfl⟩
  rw [e, biUnion_cls, Frozen.inside]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨ctx.labels x, h⟩⟩

/-- The classes of a row cover it. -/
theorem Ctx.row_biUnion (ctx : Ctx A L cfg) (a : Fin 6) :
    (cfg.rowList a).toFinset.biUnion (fun i => cls L (cfg.lab i)) = Frozen.row L a := by
  rw [biUnion_comp_image]
  have e : (cfg.rowList a).toFinset.image cfg.lab = (univ.image cfg.lab).filter (fun c => a ∈ c) := by
    ext c
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩,
        of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2⟩
    · intro h
      obtain ⟨hc, ha⟩ := mem_filter.mp h
      obtain ⟨i, _, rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨List.mem_finRange i, decide_eq_true ha⟩), rfl⟩
  rw [e, biUnion_cls, Frozen.row]
  congr 1
  ext x
  simp only [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨ctx.labels x, h⟩⟩

/-- The sum over the classes at a set of positions of the edges to one class. -/
theorem Ctx.sum_links_fst (ctx : Ctx A L cfg) (i : Fin cfg.n) (T : Finset (Fin cfg.n)) :
    ∑ j ∈ T, val A L cfg (i, j) = links A (cls L (cfg.lab i)) (T.biUnion fun j => cls L (cfg.lab j)) := by
  change ∑ j ∈ T, ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) = _
  rw [show ((links A (cls L (cfg.lab i)) (T.biUnion fun j => cls L (cfg.lab j)) : ℕ) : ℤ) =
      ((links A (T.biUnion fun j => cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) : ℤ) from
    congrArg (fun n : ℕ => (n : ℤ)) (links_flip A _ _)]
  rw [links_groups (B := fun j : Fin cfg.n => cls L (cfg.lab j)) (J := T) (ctx.pairwise T)]
  rw [Nat.cast_sum]
  exact sum_congr rfl fun j _ =>
    congrArg (fun n : ℕ => (n : ℤ)) (links_flip A (cls L (cfg.lab i)) (cls L (cfg.lab j)))

/-- The sum over the classes at a set of positions of the edges from one class. -/
theorem Ctx.sum_links_snd (ctx : Ctx A L cfg) (i : Fin cfg.n) (T : Finset (Fin cfg.n)) :
    ∑ j ∈ T, val A L cfg (j, i) = links A (T.biUnion fun j => cls L (cfg.lab j)) (cls L (cfg.lab i)) := by
  change ∑ j ∈ T, ((links A (cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) : ℤ) = _
  rw [links_groups (B := fun j : Fin cfg.n => cls L (cfg.lab j)) (J := T) (ctx.pairwise T),
    Nat.cast_sum]

/-- The positions inside a set of marks form a list without repetitions. -/
theorem Config.insideList_nodup (cfg : Config) (K : Finset (Fin 6)) :
    (cfg.insideList K).Nodup := List.Nodup.filter _ (List.nodup_finRange _)

/-- The positions of a row form a list without repetitions. -/
theorem Config.rowList_nodup (cfg : Config) (a : Fin 6) :
    (cfg.rowList a).Nodup := List.Nodup.filter _ (List.nodup_finRange _)

/-- The number of vertices with labels at a list of positions. -/
theorem Ctx.card_biUnion_list (ctx : Ctx A L cfg) (T : List (Fin cfg.n)) (hnd : T.Nodup) :
    (T.toFinset.biUnion fun i => cls L (cfg.lab i)).card = (T.map cfg.size).sum := by
  rw [card_biUnion (ctx.pairwise _), sum_congr rfl (fun x _ => ctx.sizes x),
    List.sum_toFinset cfg.size hnd]

/-- The label incidences at the vertices with labels at a list of positions. -/
theorem Ctx.sum_card_biUnion_list (ctx : Ctx A L cfg) (T : List (Fin cfg.n)) :
    ∑ x ∈ T.toFinset.biUnion fun i => cls L (cfg.lab i), (L x).card =
      ∑ i ∈ T.toFinset, (cfg.lab i).card * cfg.size i := by
  rw [sum_biUnion (ctx.pairwise _)]
  refine sum_congr rfl fun i _ => ?_
  have e : ∀ x ∈ cls L (cfg.lab i), (L x).card = (cfg.lab i).card := fun x m => by
    rw [mem_cls.mp m]
  rw [sum_congr rfl e, sum_const, smul_eq_mul, ← ctx.sizes i, mul_comm]

end Facts

section Sums

/-- A sum with an indicator on one index. -/
theorem sum_indicator {n : ℕ} (a : Fin n) (g : Fin n → ℤ) :
    ∑ i, (if i = a then 1 else 0) * g i = g a := by
  simp only [ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', mem_univ, ite_true]

/-- A sum with an indicator on the first index. -/
theorem sum_indicator_fst {n : ℕ} (a : Fin n) (f : Fin n → Fin n → ℤ) :
    ∑ i, ∑ j, (if i = a then 1 else 0) * f i j = ∑ j, f a j := by
  have e (i) : ∑ j, (if i = a then 1 else 0) * f i j = (if i = a then 1 else 0) * ∑ j, f i j := by
    by_cases h : i = a
    · simp [h]
    · simp [h]
  rw [sum_congr rfl (fun i _ => e i), sum_indicator a (fun i => ∑ j, f i j)]

/-- A sum with an indicator on the second index. -/
theorem sum_indicator_snd {n : ℕ} (a : Fin n) (f : Fin n → Fin n → ℤ) :
    ∑ i, ∑ j, (if j = a then 1 else 0) * f i j = ∑ i, f i a :=
  sum_congr rfl fun i _ => sum_indicator a (fun j => f i j)

/-- A sum restricted to a set of positions on both indices. -/
theorem sum_indicator_set {n : ℕ} (T : Finset (Fin n)) (f : Fin n → Fin n → ℤ) :
    ∑ i, ∑ j, (if i ∈ T ∧ j ∈ T then 1 else 0) * f i j = ∑ i ∈ T, ∑ j ∈ T, f i j := by
  have e (i) : ∑ j, (if i ∈ T ∧ j ∈ T then 1 else 0) * f i j =
      (if i ∈ T then 1 else 0) * ∑ j ∈ T, f i j := by
    by_cases h : i ∈ T
    · simp only [h, ite_true, true_and, ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp
    · simp [h]
  rw [sum_congr rfl (fun i _ => e i)]
  simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1
  ext i
  simp

/-- A sum with an indicator on a pair of indices. -/
theorem sum_indicator_pair {n : ℕ} (i j : Fin n) (f : Fin n → Fin n → ℤ) :
    ∑ a, ∑ b, (if a = i ∧ b = j then 1 else 0) * f a b = f i j := by
  have e (a) : ∑ b, (if a = i ∧ b = j then 1 else 0) * f a b =
      (if a = i then 1 else 0) * f a j := by
    by_cases h : a = i
    · simp [h]
    · simp [h]
  rw [sum_congr rfl (fun a _ => e a), sum_indicator i (fun a => f a j)]

/-- The sum of a pair coefficient against a function. -/
theorem sum_pairCoeff {n : ℕ} (i j : Fin n) (f : Fin n → Fin n → ℤ) :
    ∑ a, ∑ b, pairCoeff i j (a, b) * f a b = if i = j then f i i else f i j + f j i := by
  by_cases hij : i = j
  · rw [hij]
    have e (a) : ∑ b, pairCoeff j j (a, b) * f a b = (if a = j then 1 else 0) * f a j := by
      by_cases h : a = j
      · subst h
        simp [pairCoeff, Prod.mk.injEq]
      · simp [pairCoeff, h]
    rw [sum_congr rfl (fun a _ => e a), sum_indicator j (fun a => f a j)]
    simp
  · have e (a b) : pairCoeff i j (a, b) =
        (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0) := by
      unfold pairCoeff
      rw [ite_eq_right hij]
      by_cases h1 : (a, b) = (i, j)
      · rw [ite_eq_left (Or.inl h1), ite_eq_left (Prod.mk.inj h1),
          ite_eq_right (fun h => hij ((Prod.mk.inj h1).1.symm.trans h.1))]
        rfl
      · by_cases h2 : (a, b) = (j, i)
        · rw [ite_eq_left (Or.inr h2), ite_eq_left (Prod.mk.inj h2),
            ite_eq_right (fun h => hij (h.1.symm.trans (Prod.mk.inj h2).1))]
          rfl
        · rw [ite_eq_right (fun hc => hc.elim h1 h2),
            ite_eq_right (fun h => h1 (congrArg₂ Prod.mk h.1 h.2)),
            ite_eq_right (fun h => h2 (congrArg₂ Prod.mk h.1 h.2))]
          rfl
    rw [ite_eq_right hij]
    simp only [e]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_indicator_pair i j f, sum_indicator_pair j i f]

end Sums

section Rows

/-- The total row. -/
theorem Ctx.row_total (ctx : Ctx A L cfg) :
    ∑ i, ∑ j, Kind.coeff .total (i, j) * val A L cfg (i, j) = cfg.total := by
  simp only [Kind.coeff, one_mul]
  rw [ctx.mass_positions univ, ctx.biUnion_univ, ctx.mass]

/-- The cap row. -/
theorem Ctx.row_cap (ctx : Ctx A L cfg) (i : Fin cfg.n) :
    ∑ a, ∑ b, Kind.coeff (.cap i) (a, b) * val A L cfg (a, b) =
      -(2 * links A (cls L (cfg.lab i)) univ) := by
  simp only [Kind.coeff, add_mul, neg_mul, sum_add_distrib, sum_neg_distrib,
    sum_indicator_fst, sum_indicator_snd]
  rw [ctx.sum_val_fst i, ctx.sum_val_snd i]
  ring

/-- The pair cap row at equal positions. -/
theorem Ctx.row_paircap_diag (i : Fin cfg.n) :
    ∑ a, ∑ b, Kind.coeff (.paircap i i) (a, b) * val A L cfg (a, b) =
      -((links A (cls L (cfg.lab i)) (cls L (cfg.lab i)) : ℕ) : ℤ) := by
  simp only [Kind.coeff, neg_mul, Finset.sum_neg_distrib]
  rw [sum_pairCoeff i i, ite_eq_left rfl]
  rfl

/-- The pair cap row at distinct positions. -/
theorem Ctx.row_paircap_off {i j : Fin cfg.n} (h : i ≠ j) :
    ∑ a, ∑ b, Kind.coeff (.paircap i j) (a, b) * val A L cfg (a, b) =
      -(2 * (links A (cls L (cfg.lab i)) (cls L (cfg.lab j)))) := by
  simp only [Kind.coeff, neg_mul, Finset.sum_neg_distrib]
  rw [sum_pairCoeff i j, ite_eq_right h]
  rw [show val A L cfg (i, j) = ↑(links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) from rfl,
    show val A L cfg (j, i) = ↑(links A (cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) from rfl,
    links_flip A (cls L (cfg.lab j)) (cls L (cfg.lab i))]
  ring

/-- The rows whose sum is the degree sum over the classes at a list of positions. -/
theorem Ctx.row_set (ctx : Ctx A L cfg) (T : List (Fin cfg.n)) :
    ∑ a, ∑ b, (if T.contains a = true ∧ T.contains b = true then 1 else 0) * val A L cfg (a, b) =
      ((Erdos151.mass A (T.toFinset.biUnion fun i => cls L (cfg.lab i)) : ℕ) : ℤ) := by
  have hc : ∀ a b, (T.contains a = true ∧ T.contains b = true) = (a ∈ T.toFinset ∧ b ∈ T.toFinset) := by
    intro a b
    rw [List.contains_iff_mem, List.mem_toFinset, List.contains_iff_mem, List.mem_toFinset]
  simp only [hc]
  simp only [sum_indicator_set T.toFinset]
  rw [ctx.mass_positions]

/-- The rows with two incidences between two classes. -/
theorem Ctx.row_two (_ctx : Ctx A L cfg) {b i : Fin cfg.n} (hbi : b ≠ i) :
    ∑ a, ∑ c, (if (a, c) = (b, i) ∨ (a, c) = (i, b) then 1 else 0) * val A L cfg (a, c) =
      2 * links A (cls L (cfg.lab b)) (cls L (cfg.lab i)) := by
  have e0 (a c) : (if (a, c) = (b, i) ∨ (a, c) = (i, b) then (1 : ℤ) else 0) =
      (if a = b ∧ c = i then (1 : ℤ) else 0) + (if a = i ∧ c = b then (1 : ℤ) else 0) := by
    by_cases h1 : (a, c) = (b, i)
    · have h2 : (a, c) ≠ (i, b) := fun hc => hbi (Prod.mk.inj (h1.symm.trans hc)).1
      rw [ite_eq_left (Or.inl h1), ite_eq_left (Prod.mk.inj h1)]
      rw [ite_eq_right (fun hc => h2 (congrArg₂ Prod.mk hc.1 hc.2))]
      rfl
    · by_cases h2 : (a, c) = (i, b)
      · rw [ite_eq_left (Or.inr h2), ite_eq_left (Prod.mk.inj h2)]
        rw [ite_eq_right (fun hc => h1 (congrArg₂ Prod.mk hc.1 hc.2))]
        rfl
      · rw [ite_eq_right (fun hc => hc.elim h1 h2)]
        rw [ite_eq_right (fun hc => h1 (congrArg₂ Prod.mk hc.1 hc.2)),
          ite_eq_right (fun hc => h2 (congrArg₂ Prod.mk hc.1 hc.2))]
        rfl
  have e (a c) : (if (a, c) = (b, i) ∨ (a, c) = (i, b) then 1 else 0) * val A L cfg (a, c) =
      (if a = b ∧ c = i then 1 else 0) * val A L cfg (a, c) +
      (if a = i ∧ c = b then 1 else 0) * val A L cfg (a, c) := by
    rw [e0 a c, add_mul]
  rw [sum_congr rfl (fun a _ => sum_congr rfl (fun c _ => e a c))]
  simp only [Finset.sum_add_distrib]
  rw [sum_indicator_pair b i, sum_indicator_pair i b]
  rw [show val A L cfg (b, i) = ↑(links A (cls L (cfg.lab b)) (cls L (cfg.lab i)) : ℕ) from rfl,
    show val A L cfg (i, b) = ↑(links A (cls L (cfg.lab i)) (cls L (cfg.lab b)) : ℕ) from rfl,
    links_flip A (cls L (cfg.lab i)) (cls L (cfg.lab b))]
  ring

/-- The sees row. -/
theorem Ctx.row_sees (ctx : Ctx A L cfg) (i : Fin cfg.n) (_a : Fin 6) (R : List (Fin cfg.n)) :
    ∑ c, ∑ d, ((if c = i ∧ R.contains d = true then 1 else 0) +
      (if d = i ∧ R.contains c = true then 1 else 0)) * val A L cfg (c, d) =
      2 * links A (cls L (cfg.lab i)) ((R.toFinset.biUnion fun j => cls L (cfg.lab j))) := by
  have hR : (univ.filter (fun d : Fin cfg.n => d ∈ R)) = R.toFinset := by
    ext d
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
  simp only [List.contains_iff_mem]
  simp only [add_mul, Finset.sum_add_distrib]
  have first : ∑ c, ∑ d, (if c = i ∧ d ∈ R then 1 else 0) * val A L cfg (c, d) =
      ∑ d ∈ R.toFinset, val A L cfg (i, d) := by
    have e (c) : ∑ d, (if c = i ∧ d ∈ R then 1 else 0) * val A L cfg (c, d) =
        (if c = i then 1 else 0) * ∑ d ∈ R.toFinset, val A L cfg (c, d) := by
      by_cases h : c = i
      · have e2 (d) : (if c = i ∧ d ∈ R then 1 else 0) * val A L cfg (c, d) =
          (if d ∈ R then 1 else 0) * val A L cfg (c, d) := by
          by_cases hd : d ∈ R
          · rw [ite_eq_left (c := c = i ∧ d ∈ R) ⟨h, hd⟩, ite_eq_left hd]
          · rw [ite_eq_right (c := c = i ∧ d ∈ R) (fun hc => hd hc.2), ite_eq_right hd, zero_mul]
        rw [sum_congr rfl (fun d _ => e2 d)]
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hR, ite_eq_left h]
      · apply Eq.trans (sum_eq_zero fun d _ =>
          by rw [ite_eq_right (c := c = i ∧ d ∈ R) (fun hc => h hc.1), zero_mul])
        rw [ite_eq_right (c := c = i) h, zero_mul]
    rw [sum_congr rfl (fun c _ => e c), sum_indicator i _]
  have second : ∑ c, ∑ d, (if d = i ∧ c ∈ R then 1 else 0) * val A L cfg (c, d) =
      ∑ c ∈ R.toFinset, val A L cfg (c, i) := by
    have e (c) : ∑ d, (if d = i ∧ c ∈ R then 1 else 0) * val A L cfg (c, d) =
        (if c ∈ R then 1 else 0) * val A L cfg (c, i) := by
      by_cases h : c ∈ R
      · have e2 (d) : (if d = i ∧ c ∈ R then 1 else 0) * val A L cfg (c, d) =
          (if d = i then 1 else 0) * val A L cfg (c, d) := by
          simp only [h, and_true]
        rw [sum_congr rfl (fun d _ => e2 d), sum_indicator i _, ite_eq_left h, one_mul]
      · have e2 (d) : (if d = i ∧ c ∈ R then 1 else 0) * val A L cfg (c, d) = 0 := by
          rw [ite_eq_right (c := d = i ∧ c ∈ R) (fun hc => h hc.2), zero_mul]
        rw [sum_congr rfl (fun d _ => e2 d), Finset.sum_const_zero,
          ite_eq_right (c := c ∈ R) h, zero_mul]
    rw [sum_congr rfl (fun c _ => e c)]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hR]
  rw [first, second, ctx.sum_links_fst i, ctx.sum_links_snd i, links_flip]
  ring

/-- The pair coefficient rows. -/
theorem Ctx.row_pair (i j : Fin cfg.n) :
    ∑ a, ∑ b, pairCoeff i j (a, b) * val A L cfg (a, b) =
      if i = j then val A L cfg (i, i) else val A L cfg (i, j) + val A L cfg (j, i) :=
  sum_pairCoeff i j _

/-- A row holds in the form of a double sum. -/
theorem Holds.double (ctx : Ctx A L cfg) (r : Row cfg.n) :
    Holds A L cfg r ↔ (r.row cfg).bound ≤ ∑ i, ∑ j, (r.row cfg).coeff (i, j) * val A L cfg (i, j) := by
  unfold Holds
  rw [sum_unknowns ctx.toRows _ (fun i j hd => by simp [Erdos151.Rows.val_apart ctx.toRows hd])]

/-- A row holds as an equation and as its negation. -/
theorem Holds.neg_of_eq {k : Kind cfg.n} (h : (Kind.row cfg k).bound = ∑ p ∈ cfg.unknowns,
    Kind.coeff k p * val A L cfg p) : Holds A L cfg (.neg k) := by
  unfold Holds
  simp only [Row.row]
  rw [show (∑ p ∈ cfg.unknowns, (-Kind.coeff k) p * val A L cfg p) =
      -(∑ p ∈ cfg.unknowns, Kind.coeff k p * val A L cfg p) from by
    rw [← Finset.sum_neg_distrib]
    exact sum_congr rfl fun p _ => neg_mul _ _]
  rw [← h]
  rfl

/-- The negated total row. -/
theorem Ctx.holds_neg_total (ctx : Ctx A L cfg) : Holds A L cfg (.neg .total) := by
  apply Holds.neg_of_eq
  rw [sum_unknowns ctx.toRows _ (fun i j hd => by
    simp [Erdos151.Rows.val_apart ctx.toRows hd, Kind.coeff, mul_zero])]
  exact ctx.row_total.symm

end Rows

section Sound

variable {X : Fin 34 → Finset (Fin 34)}

/-- Every floor of the table, and the four floors proved beyond it. -/
theorem Thin.floors {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {k n : ℕ}
    (hk : k ≤ 9) (h : Thin G S k) (hs : S.card = n) (hn : n < cutoff k) :
    2 * (least k n).getD 0 ≤ mass G S := by
  have hn' : ¬ cutoff k ≤ n := by omega
  have hl : least k n = some (max (edgeFloor k n) (provedFloor k n)) := by
    simp only [least, hn', ite_false]
  rw [hl, Option.getD_some]
  have e := (edge_bounds k hk h).2
  rw [hs] at e
  have p : 2 * provedFloor k n ≤ mass G S := by
    unfold provedFloor
    split
    · next hkn => injection hkn with h1 h2; subst h1; subst h2; exact h.fortythree_edges hs
    · split
      · next hkn => injection hkn with h1 h2; subst h1; subst h2; exact h.seventy_edges hs
      · split
        · next hkn => injection hkn with h1 h2; subst h1; subst h2; exact h.seventyeight_edges hs
        · split
          · next hkn => injection hkn with h1 h2; subst h1; subst h2; exact h.no118 hs
          · simp
  omega

/-- The lifted set has one vertex per residual vertex inside K and per mark. -/
theorem Frozen.card_lifted (L : Fin 34 → Finset (Fin 6)) (K : Finset (Fin 6)) :
    (lifted L K).card = (inside L K).card + K.card := by
  unfold lifted
  rw [card_union_of_disjoint lifted_disjoint, card_image_of_injective _ Sum.inl_injective,
    card_image_of_injective _ mark_injective]

/-- A set of vertices each having a neighbor in a set. -/
theorem links_lower (S T : Finset (Fin 34)) (h : ∀ z ∈ S, 0 < (neighborsIn A T z).card) :
    S.card ≤ links A S T := by
  unfold links
  rw [Finset.card_eq_sum_ones]
  exact sum_le_sum fun z m => h z m

/-- A class with a positive size has a member. -/
theorem Ctx.member (ctx : Ctx A L cfg) {i : Fin cfg.n} (hpos : 0 < cfg.size i) :
    ∃ z, L z = cfg.lab i := by
  rw [← ctx.sizes i] at hpos
  obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty (s := cls L (cfg.lab i)).mpr
    (fun e => by rw [e] at hpos; exact (Nat.not_lt_zero 0 hpos))
  exact ⟨z, mem_cls.mp hz⟩

/-- The class of a label inside a set of marks. -/
theorem Ctx.inside_card (ctx : Ctx A L cfg) (K : Finset (Fin 6)) :
    (Frozen.inside L K).card = ((cfg.insideList K).map cfg.size).sum := by
  rw [← ctx.inside_biUnion K, ctx.card_biUnion_list _ (cfg.insideList_nodup K)]

/-- The label incidences inside a set of marks. -/
theorem Ctx.inside_credit (ctx : Ctx A L cfg) (K : Finset (Fin 6)) :
    ∑ x ∈ Frozen.inside L K, (L x).card =
      ((cfg.insideList K).map (fun j => (cfg.lab j).card * cfg.size j)).sum := by
  rw [← ctx.inside_biUnion K, ctx.sum_card_biUnion_list, List.sum_toFinset _ (cfg.insideList_nodup K)]

theorem cards_le_six (K : Finset (Fin 6)) : 3 + K.card ≤ 9 := by
  have h := Finset.card_le_univ K
  simp only [Fintype.card_fin] at h
  omega

/-- The floor of the table holds for the lifted set, when the order is below the cutoff. -/
theorem Ctx.floor_bound (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (K : Finset (Fin 6))
    {f : ℕ} (hf : least (3 + K.card) (((cfg.insideList K).map cfg.size).sum + K.card) = some f) :
    2 * ((f : ℤ) - ((cfg.insideList K).map (fun j => (cfg.lab j).card * cfg.size j)).sum) ≤
      ((Erdos151.mass A (Frozen.inside L K) : ℕ) : ℤ) := by
  have hk : 3 + K.card ≤ 9 := cards_le_six K
  have hn : ((cfg.insideList K).map cfg.size).sum + K.card < cutoff (3 + K.card) := by
    by_contra hge
    have hnone : least (3 + K.card) (((cfg.insideList K).map cfg.size).sum + K.card) = none := by
      unfold least
      rw [ite_eq_left (Nat.le_of_not_lt hge)]
    rw [hnone] at hf
    simp at hf
  have hc : (lifted L K).card = ((cfg.insideList K).map cfg.size).sum + K.card := by
    rw [card_lifted, ctx.inside_card]
  have hfloors := Thin.floors (k := 3 + K.card) (n := ((cfg.insideList K).map cfg.size).sum + K.card)
    hk (rebuild_thin_inside hok r K) hc hn
  rw [hf, Option.getD_some, rebuild_mass_inside r L K, ctx.inside_credit, ← hA] at hfloors
  have h' : ((2 * f : ℕ) : ℤ) ≤ ((Erdos151.mass A (Frozen.inside L K) +
    2 * ((cfg.insideList K).map (fun j => (cfg.lab j).card * cfg.size j)).sum : ℕ) : ℤ) :=
    Nat.cast_le.mpr hfloors
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at h'
  omega

/-- The lifted set has fewer vertices than the cutoff. -/
theorem Ctx.lifted_small (_ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (K : Finset (Fin 6)) :
    (Frozen.inside L K).card + K.card < cutoff (3 + K.card) := by
  have hk : 3 + K.card ≤ 9 := cards_le_six K
  have h := (edge_bounds (3 + K.card) hk (rebuild_thin_inside hok r K)).1
  rwa [card_lifted] at h

/-- A silent member of a double class is isolated among the vertices with labels inside. -/
theorem Ctx.silent_isolated (ctx : Ctx A L cfg) {i : Fin cfg.n} (_hc : (cfg.lab i).card = 2)
    {z : Fin 34} (hz : L z = cfg.lab i) (hs : Silent A L z) :
    neighborsIn A (Frozen.inside L (cfg.lab i)) z = ∅ := by
  have hz0 : neighborsIn A (blank L) z = ∅ := Finset.card_eq_zero.mp hs
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨my, adj⟩ := mem_neighbors.mp hy
  have hsub : L y ⊆ cfg.lab i := mem_inside.mp (mem_neighbors.mp hy).1
  have hd := ctx.apart z y adj
  rw [hz] at hd
  by_cases ey : L y = ∅
  · have hb : y ∈ blank L := by
      apply mem_filter.mpr ⟨mem_univ _, _⟩
      rw [ey]
      simp
    have : y ∈ neighborsIn A (blank L) z := mem_neighbors.mpr ⟨hb, adj⟩
    rw [hz0] at this
    exact notMem_empty _ this
  · exfalso
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr ey
    exact disjoint_left.mp hd (hsub ha) ha

/-- The vertices inside a double label, minus a silent member, have independence cap four. -/
theorem Ctx.silent_thin (ctx : Ctx A L cfg) {i : Fin cfg.n} (hc : (cfg.lab i).card = 2)
    {z : Fin 34} (hz : L z = cfg.lab i) (hs : Silent A L z) :
    Thin A ((Frozen.inside L (cfg.lab i)).erase z) 4 := by
  have hm : z ∈ Frozen.inside L (cfg.lab i) := mem_inside.mpr (by rw [hz])
  refine ⟨(ctx.thin.restrict (subset_univ _)).tf, ?_⟩
  intro I sub ind
  have hz' : z ∉ I := fun h => (mem_erase.mp (sub h)).1 rfl
  have ind' : Independent A (insert z I) := by
    intro x y hx hy e
    by_cases hxz : x = z
    · rw [hxz] at e
      by_cases hyz : y = z
      · exact e.ne hyz.symm
      · have hyi : y ∈ I := (mem_insert.mp hy).resolve_left hyz
        have hnb : y ∈ neighborsIn A (Frozen.inside L (cfg.lab i)) z :=
          mem_neighbors.mpr ⟨(mem_erase.mp (sub hyi)).2, e⟩
        rw [ctx.silent_isolated hc hz hs] at hnb
        exact notMem_empty _ hnb
    · have hxi : x ∈ I := (mem_insert.mp hx).resolve_left hxz
      by_cases hyz : y = z
      · rw [hyz] at e
        have hnb : x ∈ neighborsIn A (Frozen.inside L (cfg.lab i)) z :=
          mem_neighbors.mpr ⟨(mem_erase.mp (sub hxi)).2, e.symm⟩
        rw [ctx.silent_isolated hc hz hs] at hnb
        exact notMem_empty _ hnb
      · exact ind hxi ((mem_insert.mp hy).resolve_left hyz) e
  have hb : (insert z I).biUnion L ⊆ cfg.lab i := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := mem_biUnion.mp ha
    rcases mem_insert.mp hx with rfl|hxi
    · rw [hz] at hxa
      exact hxa
    · exact mem_inside.mp ((mem_erase.mp (sub hxi)).2) hxa
  have hm' := ctx.marks (insert z I) ind'
  have hcard := card_le_card hb
  rw [card_insert_of_notMem hz'] at hm'
  rw [hc] at hcard
  omega

/-- A silent member does not change the degree sum of the vertices inside its label. -/
theorem Ctx.silent_mass (ctx : Ctx A L cfg) {i : Fin cfg.n} (hc : (cfg.lab i).card = 2)
    {z : Fin 34} (hz : L z = cfg.lab i) (hs : Silent A L z) :
    Erdos151.mass A ((Frozen.inside L (cfg.lab i)).erase z) = Erdos151.mass A (Frozen.inside L (cfg.lab i)) := by
  have hm : z ∈ Frozen.inside L (cfg.lab i) := mem_inside.mpr (by rw [hz])
  have same : (Frozen.inside L (cfg.lab i)).erase z =
    @Finset.erase (Fin 34) (fun a b => Classical.propDecidable (a = b)) (Frozen.inside L (cfg.lab i)) z := by
    ext
    simp only [mem_erase]
  rw [same]
  have h := mass_erase A hm
  rw [ctx.silent_isolated hc hz hs] at h
  simp only [card_empty, mul_zero, add_zero] at h
  exact h

/-- The floor of the table holds inside a double label with a silent member. -/
theorem Ctx.silent_bound (ctx : Ctx A L cfg) {i : Fin cfg.n} (hc : (cfg.lab i).card = 2)
    {z : Fin 34} (hz : L z = cfg.lab i) (hs : Silent A L z)
    {f : ℕ} (hf : least 4 (((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1) = some f) :
    2 * (f : ℤ) ≤ ((Erdos151.mass A (Frozen.inside L (cfg.lab i)) : ℕ) : ℤ) := by
  have hcard : (Frozen.inside L (cfg.lab i)).card = ((cfg.insideList (cfg.lab i)).map cfg.size).sum :=
    ctx.inside_card _
  have hz' : z ∈ Frozen.inside L (cfg.lab i) := mem_inside.mpr (by rw [hz])
  have hpos : 0 < ((cfg.insideList (cfg.lab i)).map cfg.size).sum := by
    rw [← hcard]
    exact card_pos.mpr ⟨z, hz'⟩
  have hn : ((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1 < cutoff 4 := by
    by_contra hge
    have hnone : least 4 (((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1) = none := by
      unfold least
      rw [ite_eq_left (Nat.le_of_not_lt hge)]
    rw [hnone] at hf
    simp at hf
  have hsz : ((Frozen.inside L (cfg.lab i)).erase z).card =
      ((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1 := by
    rw [card_erase_of_mem hz', hcard]
  have hfloors := Thin.floors (k := 4) (n := ((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1)
    (by decide) (ctx.silent_thin hc hz hs) hsz hn
  rw [hf, Option.getD_some, ctx.silent_mass hc hz hs] at hfloors
  exact Nat.cast_le.mpr hfloors

/-- The class inside a double label with a silent member is below the cutoff. -/
theorem Ctx.silent_small (ctx : Ctx A L cfg) {i : Fin cfg.n} (hc : (cfg.lab i).card = 2)
    {z : Fin 34} (hz : L z = cfg.lab i) (hs : Silent A L z) :
    ((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1 < cutoff 4 := by
  have hcard : (Frozen.inside L (cfg.lab i)).card = ((cfg.insideList (cfg.lab i)).map cfg.size).sum :=
    ctx.inside_card _
  have hz' : z ∈ Frozen.inside L (cfg.lab i) := mem_inside.mpr (by rw [hz])
  have h := (edge_bounds 4 (by decide) (ctx.silent_thin hc hz hs)).1
  rwa [card_erase_of_mem hz', hcard] at h

theorem cast_mul_sub_nonneg (c : ℕ) : 0 ≤ ((c : ℤ) * (c - 1)) := by
  rcases Nat.eq_zero_or_pos c with h | h
  · rw [h]
    norm_num
  · have hc1 : (1 : ℤ) ≤ (c : ℤ) := by exact_mod_cast h
    exact Int.mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 hc1)

theorem Row.row_pos (cfg : Config) (k : Kind cfg.n) : (Row.pos k).row cfg = Kind.row cfg k := rfl

/-- The total row. -/
theorem Ctx.holds_total (ctx : Ctx A L cfg) : Holds A L cfg (.pos .total) := by
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg .total ≤ ∑ a, ∑ b, Kind.coeff .total (a, b) * val A L cfg (a, b)
  rw [ctx.row_total]
  exact le_rfl

/-- The cap row. -/
theorem Ctx.holds_cap (ctx : Ctx A L cfg) (i : Fin cfg.n) : Holds A L cfg (.pos (.cap i)) := by
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.cap i) ≤ ∑ a, ∑ b, Kind.coeff (.cap i) (a, b) * val A L cfg (a, b)
  rw [ctx.row_cap]
  have h := ctx.cls_links (cfg.lab i)
  rw [ctx.sizes i] at h
  simp only [Kind.bound, capval]
  by_cases hz : cfg.lab i = ∅
  · rw [ite_eq_left hz] at h ⊢
    have h' : ((links A (cls L (cfg.lab i)) univ : ℕ) : ℤ) ≤ ((cfg.size i * 8 : ℕ) : ℤ) := Nat.cast_le.mpr h
    rw [Nat.cast_mul] at h'
    omega
  · rw [ite_eq_right hz] at h ⊢
    have h' : ((links A (cls L (cfg.lab i)) univ : ℕ) : ℤ) ≤ ((cfg.size i * (9 - (cfg.lab i).card) : ℕ) : ℤ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_mul] at h'
    omega

/-- The pair cap row. -/
theorem Ctx.holds_paircap (ctx : Ctx A L cfg) (i j : Fin cfg.n) :
    Holds A L cfg (.pos (.paircap i j)) := by
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.paircap i j) ≤ ∑ a, ∑ b, Kind.coeff (.paircap i j) (a, b) * val A L cfg (a, b)
  simp only [Kind.bound]
  by_cases hij : i = j
  · rw [hij, ite_eq_left rfl, row_paircap_diag]
    by_cases hb : cfg.lab j = ∅
    · have hj := ctx.sizes j
      rw [hb, ← blank_cls] at hj
      rw [hb, ← blank_cls, links_self]
      have hb' : ((Erdos151.mass A (blank L) : ℕ) : ℤ) ≤
          ((cfg.size j : ℤ) * ((cfg.size j : ℤ) - 1)) := by
        rcases Nat.eq_zero_or_pos (cfg.size j) with h0 | hpos
        · have hbi : Erdos151.mass A (blank L) ≤ (blank L).card * ((blank L).card - 1) := blank_inner
          have hz : (blank L).card = 0 := hj.trans h0
          rw [hz] at hbi
          simp only [zero_mul, Nat.le_zero] at hbi
          rw [h0]
          simp [hbi]
        · conv_rhs => rw [show ((1 : ℤ)) = ((1 : ℕ) : ℤ) from rfl, ← Nat.cast_sub hpos, ← Nat.cast_mul]
          exact Nat.cast_le.mpr (hj ▸ blank_inner)
      omega
    · have ind : Independent A (cls L (cfg.lab j)) := by
        intro x y m n e
        have d := ctx.apart x y e
        rw [mem_cls.mp m, mem_cls.mp n] at d
        exact hb (eq_empty_of_forall_notMem fun c hc => Finset.disjoint_left.mp d hc hc)
      rw [links_independent ind]
      simp only [Nat.cast_zero, neg_zero]
      exact neg_nonpos.mpr (cast_mul_sub_nonneg _)
  · rw [ite_eq_right hij, row_paircap_off hij]
    have hi := ctx.sizes i
    have hj := ctx.sizes j
    change -(2 * ((cfg.size i * cfg.size j : ℕ) : ℤ)) ≤
      -(2 * ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ))
    have h := links_le_card A (cls L (cfg.lab i)) (cls L (cfg.lab j))
    rw [hi, hj] at h
    have h' : ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) ≤
        ((cfg.size i * cfg.size j : ℕ) : ℤ) := Nat.cast_le.mpr h
    rw [Nat.cast_mul] at h'
    omega

/-- The floor row, with the root and the marks restored. -/
theorem Ctx.holds_floor (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (K : Finset (Fin 6)) (T : List (Fin cfg.n))
    (hk : (Kind.floor K T).ok cfg = true) : Holds A L cfg (.pos (.floor K T)) := by
  obtain ⟨hT, hs⟩ := of_decide_eq_true hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  subst hT
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.floor K (cfg.insideList K)) ≤
    ∑ a, ∑ b, Kind.coeff (.floor K (cfg.insideList K)) (a, b) * val A L cfg (a, b)
  simp only [Kind.bound, Kind.coeff, hf]
  rw [ctx.row_set, ctx.inside_biUnion]
  exact ctx.floor_bound hok r hA K hf

/-- The impossible floor row: the lifted set reaches the cutoff. -/
theorem Ctx.holds_impossibleFloor (ctx : Ctx A L cfg)
    (hok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X)
    (_hA : A = r.graph) (K : Finset (Fin 6)) (T : List (Fin cfg.n))
    (hk : (Kind.impossibleFloor K T).ok cfg = true) : Holds A L cfg (.pos (.impossibleFloor K T)) := by
  obtain ⟨hT, hs⟩ := of_decide_eq_true hk
  have hf : least (3 + K.card) ((T.map cfg.size).sum + K.card) = none := Option.isNone_iff_eq_none.mp hs
  subst hT
  have hc : cutoff (3 + K.card) ≤ ((cfg.insideList K).map cfg.size).sum + K.card := by
    by_contra h
    unfold least at hf
    rw [ite_eq_right h] at hf
    simp at hf
  have hsmall := ctx.lifted_small hok r K
  rw [ctx.inside_card] at hsmall
  exact absurd hsmall (Nat.not_lt.2 hc)

local notation "W" => Fin 34 ⊕ Option (Fin 6)
local notation "pt" => @Sum.inl (Fin 34) (Option (Fin 6))

/-- The residual vertices with labels inside a set of marks, without the
marks, have independence number 3 + |K|: they are the residual part of
the lifted set, and the two graphs agree on it. -/
theorem thin_inside (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (K : Finset (Fin 6)) :
    Thin A (Frozen.inside L K) (3 + K.card) := by
  have sub : (Frozen.inside L K).image pt ⊆ Frozen.lifted L K := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hw
    exact Frozen.mem_lifted_pt x |>.mpr hx
  have h := (rebuild_thin_inside hok r K).restrict sub
  have adj {x y : Fin 34} : (rebuild r L).Adj (pt x) (pt y) ↔ A.Adj x y := by
    rw [hA]
    exact Iff.rfl
  refine ⟨fun x y z mx my mz xy xz yz =>
    h.tf (mem_image_of_mem _ mx) (mem_image_of_mem _ my) (mem_image_of_mem _ mz)
      (adj.mpr xy) (adj.mpr xz) (adj.mpr yz), ?_⟩
  intro I subI ind
  have himg := h.cap (I.image pt) (Finset.image_subset_image subI) (by
    intro u v mu mv e
    obtain ⟨x, hx, rfl⟩ := mem_image.mp mu
    obtain ⟨y, hy, rfl⟩ := mem_image.mp mv
    exact ind hx hy (adj.mp e))
  rwa [card_image_of_injective _ Sum.inl_injective] at himg

/-- The lifted set without the marks is below the cutoff. -/
theorem Ctx.inner_small (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (K : Finset (Fin 6)) :
    (Frozen.inside L K).card < cutoff (min 8 (3 + K.card)) := by
  have hk : min 8 (3 + K.card) ≤ 9 := le_trans (min_le_left _ _) (by decide)
  have thin : Thin A (Frozen.inside L K) (min 8 (3 + K.card)) := by
    by_cases h6 : K.card = 6
    · rw [min_eq_left (by have := cards_le_six K; omega)]
      exact ctx.thin.restrict (subset_univ _)
    · rw [min_eq_right (by have := cards_le_six K; omega)]
      exact thin_inside hok r hA K
  exact (edge_bounds _ hk thin).1

/-- The floor of the table holds for the labeled vertices inside a set of
marks alone, when their order is below the cutoff. -/
theorem Ctx.inner_bound (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (K : Finset (Fin 6))
    {f : ℕ} (hf : least (min 8 (3 + K.card)) ((cfg.insideList K).map cfg.size).sum = some f) :
    2 * ((f : ℤ)) ≤ ((Erdos151.mass A (Frozen.inside L K) : ℕ) : ℤ) := by
  have hk : min 8 (3 + K.card) ≤ 9 := le_trans (min_le_left _ _) (by decide)
  have hn : ((cfg.insideList K).map cfg.size).sum < cutoff (min 8 (3 + K.card)) := by
    by_contra hge
    have hnone : least (min 8 (3 + K.card)) ((cfg.insideList K).map cfg.size).sum = none := by
      unfold least
      rw [ite_eq_left (Nat.le_of_not_lt hge)]
    rw [hnone] at hf
    simp at hf
  have hc : (Frozen.inside L K).card = ((cfg.insideList K).map cfg.size).sum := ctx.inside_card K
  have thin : Thin A (Frozen.inside L K) (min 8 (3 + K.card)) := by
    by_cases h6 : K.card = 6
    · rw [min_eq_left (by have := cards_le_six K; omega)]
      exact ctx.thin.restrict (subset_univ _)
    · rw [min_eq_right (by have := cards_le_six K; omega)]
      exact thin_inside hok r hA K
  have hfloors := Thin.floors (k := min 8 (3 + K.card))
      (n := ((cfg.insideList K).map cfg.size).sum) hk thin hc hn
  rw [hf, Option.getD_some] at hfloors
  exact Nat.cast_le.mpr hfloors

/-- The inner floor row: the labeled vertices alone meet Lean's floor. -/
theorem Ctx.holds_innerFloor (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (K : Finset (Fin 6)) (T : List (Fin cfg.n))
    (hk : (Kind.innerFloor K T).ok cfg = true) : Holds A L cfg (.pos (.innerFloor K T)) := by
  obtain ⟨hT, hs⟩ := of_decide_eq_true hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hs
  subst hT
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.innerFloor K (cfg.insideList K)) ≤
    ∑ a, ∑ b, Kind.coeff (.innerFloor K (cfg.insideList K)) (a, b) * val A L cfg (a, b)
  simp only [Kind.bound, Kind.coeff, hf, Option.getD_some]
  rw [ctx.row_set, ctx.inside_biUnion]
  exact ctx.inner_bound hok r hA K hf

/-- The impossible inner floor row: the labeled vertices alone reach the cutoff. -/
theorem Ctx.holds_impossibleInnerFloor (ctx : Ctx A L cfg)
    (hok : layerTest 9 6 30 118 134 X L false = true) (r : ResidualGraph 118 134 X)
    (hA : A = r.graph) (K : Finset (Fin 6)) (T : List (Fin cfg.n))
    (hk : (Kind.impossibleInnerFloor K T).ok cfg = true) :
    Holds A L cfg (.pos (.impossibleInnerFloor K T)) := by
  obtain ⟨hT, hs⟩ := of_decide_eq_true hk
  have hf : least (min 8 (3 + K.card)) ((T.map cfg.size).sum) = none := Option.isNone_iff_eq_none.mp hs
  subst hT
  have hc : cutoff (min 8 (3 + K.card)) ≤ ((cfg.insideList K).map cfg.size).sum := by
    by_contra h
    unfold least at hf
    rw [ite_eq_right h] at hf
    simp at hf
  have hsmall := ctx.inner_small hok r hA K
  rw [ctx.inside_card] at hsmall
  exact absurd hsmall (Nat.not_lt.2 hc)

/-- The contact row. -/
theorem Ctx.holds_contact (ctx : Ctx A L cfg) {b i : Fin cfg.n} (hk : (Kind.contact b i).ok cfg = true) :
    Holds A L cfg (.pos (.contact b i)) := by
  obtain ⟨hb, hcard, hsz⟩ := of_decide_eq_true hk
  obtain ⟨a, hi⟩ := Finset.card_eq_one.mp hcard
  have hbi : b ≠ i := by
    intro e
    rw [e] at hb
    rw [hb] at hi
    simp at hi
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.contact b i) ≤ ∑ c, ∑ d, Kind.coeff (.contact b i) (c, d) * val A L cfg (c, d)
  simp only [Kind.coeff]
  rw [ctx.row_two hbi, hb, ← blank_cls, hi, ← group_cls]
  have hsb := ctx.sizes b
  have hsi := ctx.sizes i
  rw [hb, ← blank_cls] at hsb
  rw [hi, ← group_cls] at hsi
  simp only [Kind.bound]
  rcases hsz with h4 | h3 | h2
  · rw [ite_eq_left h4]
    have h := ctx.full_contacts (show (group L a).card = 4 by rw [hsi]; exact h4)
    rw [hsb] at h
    have h' : ((2 * cfg.size b : ℕ) : ℤ) ≤ ((links A (blank L) (group L a) + 4 : ℕ) : ℤ) := Nat.cast_le.mpr h
    rw [Nat.cast_mul, Nat.cast_add] at h'
    omega
  · rw [ite_eq_right (fun e => by rw [e] at h3; exact absurd h3 (by decide)), ite_eq_left h3]
    have h := ctx.miss_three (show (group L a).card = 3 by rw [hsi]; exact h3)
    rw [hsb] at h
    have h' : ((cfg.size b : ℕ) : ℤ) ≤ ((2 + links A (blank L) (group L a) : ℕ) : ℤ) := Nat.cast_le.mpr h
    rw [Nat.cast_add] at h'
    omega
  · rw [ite_eq_right (fun e => by rw [e] at h2; exact absurd h2 (by decide)),
      ite_eq_right (fun e => by rw [e] at h2; exact absurd h2 (by decide))]
    have h := ctx.miss_two (show (group L a).card = 2 by rw [hsi]; exact h2)
    rw [hsb] at h
    have h' : ((cfg.size b : ℕ) : ℤ) ≤ ((5 + links A (blank L) (group L a) : ℕ) : ℤ) := Nat.cast_le.mpr h
    rw [Nat.cast_add] at h'
    omega

/-- The pair row. -/
theorem Ctx.holds_pair (ctx : Ctx A L cfg) {i j : Fin cfg.n} {d : Option (Fin cfg.n)}
    (hk : (Kind.pair i j d).ok cfg = true) : Holds A L cfg (.pos (.pair i j d)) := by
  cases d with
  | none =>
    have hk2 : (decide ((cfg.lab i).card = 1 ∧ (cfg.lab j).card = 1 ∧ cfg.lab i ≠ cfg.lab j) &&
      decide (cfg.lab i ∪ cfg.lab j ∉ cfg.labels.toFinset)) = true := hk
    obtain ⟨h1, _⟩ := Bool.and_eq_true _ _ |>.mp hk2
    obtain ⟨hci, hcj, hne⟩ := of_decide_eq_true h1
    obtain ⟨a, hi⟩ := Finset.card_eq_one.mp hci
    obtain ⟨c, hj⟩ := Finset.card_eq_one.mp hcj
    have hac : a ≠ c := fun e => hne (by rw [hi, hj, e])
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [Holds.double ctx, Row.row_pos]
    change Kind.bound cfg (.pair i j none) ≤ ∑ b, ∑ e, Kind.coeff (.pair i j none) (b, e) * val A L cfg (b, e)
    simp only [Kind.coeff, Kind.bound]
    rw [row_pair, ite_eq_right hij]
    change 2 * (((cfg.size i + cfg.size j : ℤ) - 5) + if (none : Option (Fin cfg.n)).isSome then 1 else 0) ≤
      ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) +
      ((links A (cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) : ℤ)
    have hsi := ctx.sizes i
    have hsj := ctx.sizes j
    rw [hi, ← group_cls] at hsi
    rw [hj, ← group_cls] at hsj
    rw [hi, hj, ← group_cls, ← group_cls, links_flip A (group L c) (group L a)]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    have h := ctx.pair_edges hac
    rw [hsi, hsj] at h
    omega
  | some kk =>
    have hk2 : (decide ((cfg.lab i).card = 1 ∧ (cfg.lab j).card = 1 ∧ cfg.lab i ≠ cfg.lab j) &&
      decide (cfg.lab kk = cfg.lab i ∪ cfg.lab j ∧ 0 < cfg.size kk)) = true := hk
    obtain ⟨h1, hd⟩ := Bool.and_eq_true _ _ |>.mp hk2
    obtain ⟨hci, hcj, hne⟩ := of_decide_eq_true h1
    obtain ⟨a, hi⟩ := Finset.card_eq_one.mp hci
    obtain ⟨c, hj⟩ := Finset.card_eq_one.mp hcj
    have hac : a ≠ c := fun e => hne (by rw [hi, hj, e])
    have hij : i ≠ j := fun e => hne (by rw [e])
    rw [Holds.double ctx, Row.row_pos]
    change Kind.bound cfg (.pair i j (some kk)) ≤
      ∑ b, ∑ e, Kind.coeff (.pair i j (some kk)) (b, e) * val A L cfg (b, e)
    simp only [Kind.coeff, Kind.bound]
    rw [row_pair, ite_eq_right hij]
    change 2 * (((cfg.size i + cfg.size j : ℤ) - 5) +
        if (some kk : Option (Fin cfg.n)).isSome then 1 else 0) ≤
      ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) +
      ((links A (cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) : ℤ)
    have hsi := ctx.sizes i
    have hsj := ctx.sizes j
    rw [hi, ← group_cls] at hsi
    rw [hj, ← group_cls] at hsj
    rw [hi, hj, ← group_cls, ← group_cls, links_flip A (group L c) (group L a)]
    simp only [Option.isSome_some, ite_true]
    obtain ⟨hk', hpos⟩ := of_decide_eq_true hd
    obtain ⟨z, hz⟩ := ctx.member hpos
    have hz' : L z = {a, c} := by rw [hz, hk', hi, hj]; simp
    have h := ctx.pair_floor hac hz'
    rw [hsi, hsj] at h
    have h' : ((cfg.size i + cfg.size j : ℕ) : ℤ) ≤ ((4 + links A (group L a) (group L c) : ℕ) : ℤ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_add, Nat.cast_add] at h'
    omega

/-- The nosilent row. -/
theorem Ctx.holds_nosilent (ctx : Ctx A L cfg) {b i j k : Fin cfg.n}
    (hk : (Kind.nosilent b i j k).ok cfg = true) : Holds A L cfg (.pos (.nosilent b i j k)) := by
  obtain ⟨hb, hlab, hcj, hck, hne, h14⟩ := of_decide_eq_true hk
  obtain ⟨a, hj⟩ := Finset.card_eq_one.mp hcj
  obtain ⟨c, hk'⟩ := Finset.card_eq_one.mp hck
  have hac : a ≠ c := fun e => hne (by rw [hj, hk', e])
  have hi : cfg.lab i = {a, c} := by rw [hlab, hj, hk']; simp
  have hbi : b ≠ i := by
    intro e
    rw [e, hi] at hb
    simp at hb
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.nosilent b i j k) ≤
    ∑ c', ∑ d, Kind.coeff (.nosilent b i j k) (c', d) * val A L cfg (c', d)
  simp only [Kind.coeff, Kind.bound]
  rw [ctx.row_two hbi, hb, ← blank_cls, hi]
  have hsi := ctx.sizes i
  rw [hi] at hsi
  have hs : (cls L {a, c}).card ≤ links A (cls L {a, c}) (blank L) := by
    apply links_lower
    intro z hz
    by_contra h0
    have hs0 : Silent A L z := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
    have hcost := (ctx.silent_cost hac (mem_cls.mp hz) hs0).1
    have hsb := ctx.sizes b
    have hsj := ctx.sizes j
    have hsk := ctx.sizes k
    rw [hb, ← blank_cls] at hsb
    rw [hj, ← group_cls] at hsj
    rw [hk', ← group_cls] at hsk
    rw [hsb, hsj, hsk] at hcost
    omega
  rw [links_flip A (blank L) (cls L {a, c}), ← hsi]
  omega

/-- The sees row. -/
theorem Ctx.holds_sees (ctx : Ctx A L cfg) {i : Fin cfg.n} {a : Fin 6} {R : List (Fin cfg.n)}
    (hk : (Kind.sees i a R).ok cfg = true) : Holds A L cfg (.pos (.sees i a R)) := by
  obtain ⟨ha, hR⟩ := of_decide_eq_true hk
  subst hR
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.sees i a (cfg.rowList a)) ≤
    ∑ c, ∑ d, Kind.coeff (.sees i a (cfg.rowList a)) (c, d) * val A L cfg (c, d)
  simp only [Kind.coeff, Kind.bound]
  rw [ctx.row_sees i a (cfg.rowList a), ctx.row_biUnion a]
  have hsi := ctx.sizes i
  have hs : (cls L (cfg.lab i)).card ≤ links A (cls L (cfg.lab i)) (row L a) := by
    apply links_lower
    intro x hx
    have : a ∉ L x := by rw [mem_cls.mp hx]; exact ha
    have hnb : (neighborsIn A (Frozen.row L a) x).Nonempty := ctx.sees x a this
    exact card_pos.mpr hnb
  rw [← hsi]
  omega

/-- The hit row of an alternative. -/
theorem Ctx.holds_hit (ctx : Ctx A L cfg) {b i : Fin cfg.n}
    (hh : ∀ z ∈ cls L (cfg.lab i), 0 < (neighborsIn A (blank L) z).card)
    (hk : (Kind.hit b i).ok cfg = true) : Holds A L cfg (.pos (.hit b i)) := by
  obtain ⟨hb, hc⟩ := of_decide_eq_true hk
  have hbi : b ≠ i := by
    intro e
    rw [e] at hb
    rw [hb] at hc
    simp at hc
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.hit b i) ≤ ∑ c, ∑ d, Kind.coeff (.hit b i) (c, d) * val A L cfg (c, d)
  simp only [Kind.coeff, Kind.bound]
  rw [ctx.row_two hbi, hb, ← blank_cls, links_flip]
  have hsi := ctx.sizes i
  have hs := links_lower _ _ hh
  rw [← hsi]
  omega

/-- The silent row of an alternative. -/
theorem Ctx.holds_silent (ctx : Ctx A L cfg) {b i : Fin cfg.n} {T : List (Fin cfg.n)} {z : Fin 34}
    (hz : z ∈ cls L (cfg.lab i)) (hs : Silent A L z) (hk : (Kind.silent b i T).ok cfg = true) :
    Holds A L cfg (.pos (.silent b i T)) := by
  obtain ⟨hb, hc, hT, hsomes⟩ := of_decide_eq_true hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hsomes
  subst hT
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.silent b i (cfg.insideList (cfg.lab i))) ≤
    ∑ c, ∑ d, Kind.coeff (.silent b i (cfg.insideList (cfg.lab i))) (c, d) * val A L cfg (c, d)
  simp only [Kind.bound, Kind.coeff, hf]
  rw [ctx.row_set, ctx.inside_biUnion]
  exact ctx.silent_bound hc (mem_cls.mp hz) hs hf

/-- The impossible silent row of an alternative. -/
theorem Ctx.holds_impossibleSilent (ctx : Ctx A L cfg) {b i : Fin cfg.n} {T : List (Fin cfg.n)}
    {z : Fin 34} (hz : z ∈ cls L (cfg.lab i)) (hs : Silent A L z)
    (hk : (Kind.impossibleSilent b i T).ok cfg = true) :
    Holds A L cfg (.pos (.impossibleSilent b i T)) := by
  obtain ⟨hb, hc, hT, hsomes⟩ := of_decide_eq_true hk
  have hf : least 4 ((T.map cfg.size).sum - 1) = none := Option.isNone_iff_eq_none.mp hsomes
  subst hT
  have hcutoff : cutoff 4 ≤ ((cfg.insideList (cfg.lab i)).map cfg.size).sum - 1 := by
    by_contra h
    unfold least at hf
    rw [ite_eq_right h] at hf
    simp at hf
  exact absurd (ctx.silent_small hc (mem_cls.mp hz) hs) (Nat.not_lt.2 hcutoff)

/-- The value of one unknown of a split: twice the edges between the
two classes, or the degree sum inside one class. -/
def pairSum (A : SimpleGraph (Fin 34)) (L : Fin 34 → Finset (Fin 6)) (cfg : Config)
    (i j : Fin cfg.n) : ℤ :=
  if i = j then val A L cfg (i, i) else val A L cfg (i, j) + val A L cfg (j, i)

/-- The coefficient sum of the lower split row. -/
theorem row_le (i j : Fin cfg.n) (k : ℕ) :
    ∑ a, ∑ b, Kind.coeff (.le i j k) (a, b) * val A L cfg (a, b) = -(pairSum A L cfg i j) := by
  change ∑ a, ∑ b, -pairCoeff i j (a, b) * val A L cfg (a, b) = _
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [Ctx.row_pair i j]
  rfl

/-- The coefficient sum of the upper split row. -/
theorem row_ge (i j : Fin cfg.n) (k : ℕ) :
    ∑ a, ∑ b, Kind.coeff (.ge i j k) (a, b) * val A L cfg (a, b) = pairSum A L cfg i j := by
  change ∑ a, ∑ b, pairCoeff i j (a, b) * val A L cfg (a, b) = _
  rw [Ctx.row_pair i j]
  rfl

/-- The value of an unknown is even: a degree sum, or twice the edges
between two classes. -/
theorem pairSum_even (i j : Fin cfg.n) :
    ∃ m : ℕ, pairSum A L cfg i j = 2 * m := by
  obtain ⟨m, hm⟩ := mass_even A (cls L (cfg.lab i))
  unfold pairSum
  split
  · refine ⟨m, ?_⟩
    change ((links A (cls L (cfg.lab i)) (cls L (cfg.lab i)) : ℕ) : ℤ) = _
    rw [links_self, hm, Nat.cast_mul, Nat.cast_ofNat]
  · refine ⟨links A (cls L (cfg.lab i)) (cls L (cfg.lab j)), ?_⟩
    change ((links A (cls L (cfg.lab i)) (cls L (cfg.lab j)) : ℕ) : ℤ) +
      ((links A (cls L (cfg.lab j)) (cls L (cfg.lab i)) : ℕ) : ℤ) = _
    rw [links_flip A (cls L (cfg.lab j)) (cls L (cfg.lab i))]
    ring

/-- The lower split row holds below the split. -/
theorem Ctx.holds_le (ctx : Ctx A L cfg) (i j : Fin cfg.n) (k : ℕ)
    (h : pairSum A L cfg i j ≤ 2 * (k : ℤ)) : Holds A L cfg (.pos (.le i j k)) := by
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.le i j k) ≤ ∑ a, ∑ b, Kind.coeff (.le i j k) (a, b) * val A L cfg (a, b)
  rw [row_le i j k]
  simp only [Kind.bound]
  omega

/-- The upper split row holds above the split. -/
theorem Ctx.holds_ge (ctx : Ctx A L cfg) (i j : Fin cfg.n) (k : ℕ)
    (h : ¬ pairSum A L cfg i j ≤ 2 * (k : ℤ)) : Holds A L cfg (.pos (.ge i j k)) := by
  rw [Holds.double ctx, Row.row_pos]
  change Kind.bound cfg (.ge i j k) ≤ ∑ a, ∑ b, Kind.coeff (.ge i j k) (a, b) * val A L cfg (a, b)
  rw [row_ge i j k]
  simp only [Kind.bound]
  obtain ⟨m, hm⟩ := pairSum_even (A := A) (L := L) i j
  omega

/-- Every base row follows from the frozen layer conditions. -/
theorem Ctx.holds_base (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) {k : Kind cfg.n} (hk : k.ok cfg = true)
    (hb : k.base = true) : Holds A L cfg (.pos k) := by
  cases k with
  | total => exact ctx.holds_total
  | cap i => exact ctx.holds_cap i
  | paircap i j => exact ctx.holds_paircap i j
  | floor K T => exact ctx.holds_floor hok r hA K T hk
  | impossibleFloor K T => exact ctx.holds_impossibleFloor hok r hA K T hk
  | innerFloor K T => exact ctx.holds_innerFloor hok r hA K T hk
  | impossibleInnerFloor K T => exact ctx.holds_impossibleInnerFloor hok r hA K T hk
  | contact b i => exact ctx.holds_contact hk
  | pair i j d => exact ctx.holds_pair hk
  | nosilent b i j k => exact ctx.holds_nosilent hk
  | sees i a R => exact ctx.holds_sees hk
  | hit b i => exact Bool.noConfusion hb
  | silent b i T => exact Bool.noConfusion hb
  | impossibleSilent b i T => exact Bool.noConfusion hb
  | le i j k => exact Bool.noConfusion hb
  | ge i j k => exact Bool.noConfusion hb

/-- The negated total row is the only negated row. -/
theorem Ctx.holds_row_neg (ctx : Ctx A L cfg) {k : Kind cfg.n} (hp : (Row.neg k).plain = true) :
    Holds A L cfg (.neg k) := by
  cases k with
  | total => exact ctx.holds_neg_total
  | cap i => exact Bool.noConfusion hp
  | paircap i j => exact Bool.noConfusion hp
  | floor K T => exact Bool.noConfusion hp
  | impossibleFloor K T => exact Bool.noConfusion hp
  | innerFloor K T => exact Bool.noConfusion hp
  | impossibleInnerFloor K T => exact Bool.noConfusion hp
  | contact b i => exact Bool.noConfusion hp
  | pair i j d => exact Bool.noConfusion hp
  | nosilent b i j k => exact Bool.noConfusion hp
  | sees i a R => exact Bool.noConfusion hp
  | hit b i => exact Bool.noConfusion hp
  | silent b i T => exact Bool.noConfusion hp
  | impossibleSilent b i T => exact Bool.noConfusion hp
  | le i j k => exact Bool.noConfusion hp
  | ge i j k => exact Bool.noConfusion hp

/-- Every row of a leaf holds. -/
theorem Ctx.entry_holds (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) (path : List (Row cfg.n)) :
    ∀ row : Row cfg.n, ((row.plain && Kind.ok cfg row.kind &&
      (row.kind.base || path.any fun r' => r' = Row.pos row.kind)) = true) →
      (∀ r' ∈ path, Holds A L cfg r') → Holds A L cfg row := by
  intro row
  induction row with
  | pos k =>
    intro hall hpath
    rw [Bool.and_eq_true, Bool.and_eq_true] at hall
    have hk : Kind.ok cfg k = true := hall.1.2
    have honpath : (k.base || path.any fun r' => r' = Row.pos k) = true := hall.2
    by_cases hbk : k.base = true
    · exact ctx.holds_base hok r hA hk hbk
    · have han : path.any (fun r' => decide (r' = Row.pos k)) = true := by
        rcases Bool.or_eq_true _ _ |>.mp honpath with h | h
        · exact absurd h hbk
        · exact h
      obtain ⟨r', hr', heq⟩ := List.any_eq_true.mp han
      have heq' : r' = Row.pos k := of_decide_eq_true heq
      subst heq'
      exact hpath _ hr'
  | neg k =>
    intro hall _
    rw [Bool.and_eq_true, Bool.and_eq_true] at hall
    exact ctx.holds_row_neg hall.1.1

/-- A leaf with checked entries and a Farkas certificate is refuted. -/
theorem Ctx.leaf_refuted (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) {path : List (Row cfg.n)}
    {entries : List (Row cfg.n × ℤ)} (hcheck : Leaf.check cfg path entries = true)
    (hpath : ∀ r' ∈ path, Holds A L cfg r') : False := by
  obtain ⟨hokp, hfar⟩ := Bool.and_eq_true _ _ |>.mp hcheck
  apply Farkas.sound (U := cfg.unknownList) (val A L cfg) (Leaf.rows cfg entries)
    (fun p _ => val_nonneg A L cfg p) _ hfar
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have hall := List.all_eq_true.mp hokp e' he'
  have hholds := ctx.entry_holds hok r hA path e'.1 hall hpath
  unfold Holds at hholds
  rw [← List.sum_toFinset _ cfg.unknownList_nodup]
  exact hholds

/-- The leaves of an alternative. -/
theorem Tree.forall_leaves_alt {cfg : Config} {path : List (Row cfg.n)} {b i : Fin cfg.n}
    {T : List (Fin cfg.n)} {touched quiet : Tree cfg.n}
    {P : List (Row cfg.n) × List (Row cfg.n × ℤ) → Prop} :
    (∀ l ∈ Tree.leaves cfg path (.alt b i T touched quiet), P l) ↔
      (∀ l ∈ touched.leaves cfg (.pos (.hit b i) :: path), P l) ∧
        ∀ l ∈ quiet.leaves cfg (.pos (Tree.altRow cfg b i T) :: path), P l := by
  simp only [Tree.leaves, List.mem_append]
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · intro h l hl
    rcases hl with hl | hl
    · exact h.1 l hl
    · exact h.2 l hl

/-- The leaves of a split. -/
theorem Tree.forall_leaves_split {cfg : Config} {path : List (Row cfg.n)} {i j : Fin cfg.n} {k : ℕ}
    {below above : Tree cfg.n} {P : List (Row cfg.n) × List (Row cfg.n × ℤ) → Prop} :
    (∀ l ∈ Tree.leaves cfg path (.split i j k below above), P l) ↔
      (∀ l ∈ below.leaves cfg (.pos (.le i j k) :: path), P l) ∧
        ∀ l ∈ above.leaves cfg (.pos (.ge i j k) :: path), P l := by
  simp only [Tree.leaves, List.mem_append]
  constructor
  · intro h
    exact ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩
  · intro h l hl
    rcases hl with hl | hl
    · exact h.1 l hl
    · exact h.2 l hl

/-- A well-formed tree with checked leaves is refuted. -/
theorem Tree.sound (ctx : Ctx A L cfg) (hok : layerTest 9 6 30 118 134 X L false = true)
    (r : ResidualGraph 118 134 X) (hA : A = r.graph) :
    ∀ (t : Tree cfg.n) (path : List (Row cfg.n)), t.wellFormed cfg = true →
      (∀ l ∈ t.leaves cfg path, Leaf.check cfg l.1 l.2 = true) →
      (∀ r' ∈ path, Holds A L cfg r') → False := by
  intro t
  induction t with
  | leaf entries =>
    intro path _ hl hpath
    exact ctx.leaf_refuted hok r hA (hl _ (List.mem_singleton.2 rfl)) hpath
  | alt b i T touched quiet ih1 ih2 =>
    intro path hw hl hpath
    simp only [Tree.wellFormed, Bool.and_eq_true] at hw
    obtain ⟨⟨hdec, hw1⟩, hw2⟩ := hw
    obtain ⟨hb, hc, hT⟩ := of_decide_eq_true hdec
    rw [Tree.forall_leaves_alt] at hl
    obtain ⟨hl, hl'⟩ := hl
    have hk' : (Kind.hit b i).ok cfg = true := by simp [Kind.ok, hb, hc]
    by_cases hhit : ∀ z ∈ cls L (cfg.lab i), 0 < (neighborsIn A (blank L) z).card
    · exact ih1 (Row.pos (.hit b i) :: path) hw1 hl (by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ctx.holds_hit hhit hk'
        · exact hpath r' hr')
    · push Not at hhit
      obtain ⟨z, hz, h0⟩ := hhit
      have hs : Silent A L z := Nat.eq_zero_of_le_zero h0
      exact ih2 (Row.pos (Tree.altRow cfg b i T) :: path) hw2 hl' (by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · unfold Tree.altRow
          split
          · rename_i hsome
            have hs' : (least 4 ((List.map cfg.size (cfg.insideList (cfg.lab i))).sum - 1)).isSome = true := by
              rw [← hT]
              exact hsome
            exact ctx.holds_silent hz hs (by simp [Kind.ok, hb, hc, hT, hs'])
          · rename_i hnone
            have hn : least 4 ((List.map cfg.size (cfg.insideList (cfg.lab i))).sum - 1) = none := by
              have h := Option.not_isSome_iff_eq_none.mp (by simpa using hnone)
              rw [hT] at h
              exact h
            exact ctx.holds_impossibleSilent hz hs (by simp [Kind.ok, hb, hc, hT, hn])
        · exact hpath r' hr')
  | split i j k below above ih1 ih2 =>
    intro path hw hl hpath
    simp only [Tree.wellFormed, Bool.and_eq_true] at hw
    obtain ⟨hw1, hw2⟩ := hw
    rw [Tree.forall_leaves_split] at hl
    obtain ⟨hl, hl'⟩ := hl
    by_cases hle : pairSum A L cfg i j ≤ 2 * (k : ℤ)
    · exact ih1 (Row.pos (.le i j k) :: path) hw1 hl (by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ctx.holds_le i j k hle
        · exact hpath r' hr')
    · exact ih2 (Row.pos (.ge i j k) :: path) hw2 hl' (by
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ctx.holds_ge i j k hle
        · exact hpath r' hr')

end Sound

end Erdos151
