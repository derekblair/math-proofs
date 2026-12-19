import MathProofs.HasseTreedepth.ColoringProblems
import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# Number List Coloring to Equitable Coloring

The last two steps of the chain of Fellows et al. (*Inform. Comput.* 209 (2011), §2.2), for any
graph `H` on `V` with lists `L : V → Finset C` over a finite set `C` of colors.

* **Padding** (`numberList_iff_listEquitable`). Every color `c` gets `|V| - h c` new isolated
  vertices with the list `{c}`, and one isolated vertex with the empty list is added when the
  targets do not sum to `|V|`. A number list coloring then extends to the padded graph with every
  class of size `|V|`. Conversely, the classes of a list equitable coloring of the padded graph
  sum to `|C| |V|` and differ by at most one, so all have size `|V|`, and on `V` the color `c` is
  used `h c` times. (Fellows et al. pad with isolated vertices that have one-color lists without
  fixing the class size. Padding every class to the largest target would turn some instances
  whose targets cannot all be met, such as a target `1` for a color in no list, into
  yes-instances; the extra vertex rules them out.)
* **The color clique** (`listEquitable_iff_equitable`). `listJoin H L` adds a clique on `C` and
  joins `v` to every color outside `L v`. A proper coloring of the join by `Fin |C|` colors the
  clique bijectively, and every `v` gets the color of a member of its list. Every class grows by
  exactly the one clique vertex, so list equitable colorings of `H` and equitable colorings of
  the join correspond.
* **Treedepth.** Isolated vertices are roots (`ElimForest.sumBot`), and the colors form a path
  above an elimination forest (`ElimForest.join`): the join has treedepth at most `|C| + d`.
-/

universe u v w

namespace HasseTreedepth

open Finset

/-- Values that differ pairwise by at most one and sum to `|C| T` all equal `T`. -/
theorem eq_of_le_add_one_of_sum {C : Type*} [Fintype C] {a : C → ℕ} {T : ℕ}
    (hle : ∀ c c', a c ≤ a c' + 1) (hsum : ∑ c, a c = Fintype.card C * T) (c : C) : a c = T := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := sum_lt_sum (s := univ) (f := a) (g := fun _ => T)
      (fun c' _ => by have := hle c' c; omega) ⟨c, mem_univ _, hlt⟩
    rw [sum_const, card_univ, smul_eq_mul] at h
    omega
  · have h := sum_lt_sum (s := univ) (f := fun _ => T) (g := a)
      (fun c' _ => by have := hle c c'; omega) ⟨c, mem_univ _, hgt⟩
    rw [sum_const, card_univ, smul_eq_mul] at h
    omega

/-- The classes of a map partition its domain. -/
theorem sum_card_fiber {V : Type u} {C : Type v} [Fintype V] [Fintype C] [DecidableEq C]
    (f : V → C) : ∑ c, (univ.filter fun v => f v = c).card = Fintype.card V := by
  rw [← card_univ,
    card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]

/-- The vertices of a sigma type over `c`. -/
theorem card_sigma_fst {C : Type v} [Fintype C] [DecidableEq C] (m : C → ℕ) (c : C) :
    (univ.filter fun p : Σ c', Fin (m c') => p.1 = c).card = m c := by
  rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.sigmaSubtype c), Fintype.card_fin]

/-! ### Padding -/

section Pad

variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]

variable (V) in
/-- One extra vertex, with the empty list, when the targets do not sum to `|V|`. -/
def extraCount (h : C → ℕ) : ℕ := if ∑ c, h c = Fintype.card V then 0 else 1

variable (V) in
/-- The padding vertices: `|V| - h c` vertices with the list `{c}` for every color `c`, then the
extra vertex. -/
abbrev PadVert (h : C → ℕ) := (Σ c : C, Fin (Fintype.card V - h c)) ⊕ Fin (extraCount V h)

instance instDecidableEqPadVert [DecidableEq C] (h : C → ℕ) : DecidableEq (PadVert V h) :=
  inferInstanceAs (DecidableEq ((Σ c : C, Fin (Fintype.card V - h c)) ⊕ Fin (extraCount V h)))

/-- The padded lists. -/
def padLists (L : V → Finset C) (h : C → ℕ) : V ⊕ PadVert V h → Finset C
  | .inl v => L v
  | .inr (.inl p) => {p.1}
  | .inr (.inr _) => ∅

/-- The padded graph: `H` with the padding vertices isolated. -/
abbrev padGraph (H : SimpleGraph V) (h : C → ℕ) : SimpleGraph (V ⊕ PadVert V h) :=
  H ⊕g ⊥

theorem extraCount_eq_zero {h : C → ℕ} : extraCount V h = 0 ↔ ∑ c, h c = Fintype.card V := by
  unfold extraCount
  split_ifs with hs <;> simp [hs]

/-- The classes of a coloring of the padded graph that gives every padding vertex its color. -/
theorem card_class_pad [DecidableEq C] {h : C → ℕ} (f : V ⊕ PadVert V h → C)
    (hpad : ∀ p, f (.inr (.inl p)) = p.1) (hx : extraCount V h = 0) (c : C) :
    (univ.filter fun x => f x = c).card =
      (univ.filter fun v => f (.inl v) = c).card + (Fintype.card V - h c) := by
  rw [card_filter_sum, card_filter_sum]
  have h0 : (univ.filter fun e : Fin (extraCount V h) => f (.inr (.inr e)) = c).card = 0 :=
    Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans (by rw [card_univ, Fintype.card_fin, hx]))
  rw [h0, add_zero, ← card_sigma_fst (fun c => Fintype.card V - h c) c]
  congr 2
  ext p
  simp only [mem_filter, mem_univ, true_and, hpad]

/-- **Number List Coloring to List Equitable Coloring.** -/
theorem numberList_iff_listEquitable [DecidableEq C] (H : SimpleGraph V) (L : V → Finset C) (h : C → ℕ) :
    NumberListColorable H L h ↔ ListEquitable (padGraph H h) (padLists L h) := by
  constructor
  · rintro ⟨f, hl, hp, hc⟩
    have hsum : ∑ c, h c = Fintype.card V := by
      rw [← sum_card_fiber f]
      exact sum_congr rfl fun c _ => (hc c).symm
    have hx : extraCount V h = 0 := extraCount_eq_zero.2 hsum
    let f' : V ⊕ PadVert V h → C :=
      Sum.elim f (Sum.elim Sigma.fst fun e => absurd e.isLt (by omega))
    have hcls : ∀ c, (univ.filter fun x => f' x = c).card = Fintype.card V := by
      intro c
      rw [card_class_pad f' (fun _ => rfl) hx c]
      have h1 : (univ.filter fun v => f' (.inl v) = c).card = h c := hc c
      have h2 : h c ≤ Fintype.card V := (hc c) ▸ card_filter_le _ _
      omega
    refine ⟨f', ?_, ?_, fun c c' => by rw [hcls, hcls]; omega⟩
    · rintro (v | p | e)
      · exact hl v
      · exact mem_singleton_self _
      · exact absurd e.isLt (by omega)
    · rintro (v | p | e) (w | q | e') hadj <;> simp at hadj
      exact hp v w hadj
  · rintro ⟨f, hl, hp, hc⟩
    have hx : extraCount V h = 0 := by
      by_contra hne
      have := hl (.inr (.inr ⟨0, by omega⟩))
      simp [padLists] at this
    have hsum := extraCount_eq_zero.1 hx
    have hle : ∀ c, h c ≤ Fintype.card V := fun c =>
      hsum ▸ single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ c)
    have hpad : ∀ p, f (.inr (.inl p)) = p.1 := fun p => by
      have := hl (.inr (.inl p))
      simpa [padLists] using this
    have hall : ∀ c, (univ.filter fun x => f x = c).card = Fintype.card V := by
      refine eq_of_le_add_one_of_sum hc ?_
      rw [sum_congr rfl fun c _ => card_class_pad f hpad hx c, sum_add_distrib,
        sum_card_fiber fun v => f (.inl v)]
      have h1 : ∑ c, (Fintype.card V - h c) + ∑ c, h c = ∑ _c : C, Fintype.card V := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun c _ => Nat.sub_add_cancel (hle c)
      rw [sum_const, card_univ, smul_eq_mul, hsum] at h1
      omega
    refine ⟨fun v => f (.inl v), fun v => hl (.inl v), fun v w hadj => hp _ _ (by simpa using hadj),
      fun c => ?_⟩
    show (univ.filter fun v => f (.inl v) = c).card = h c
    have h1 := hall c
    rw [card_class_pad f hpad hx c] at h1
    have := hle c
    omega

end Pad

/-! ### The color clique -/

section Join

variable {V : Type u} {C : Type v}

/-- The join of `H` with a clique on the colors, every vertex joined to the colors outside its
list. -/
def listJoin (H : SimpleGraph V) (L : V → Finset C) : SimpleGraph (V ⊕ C) where
  Adj
    | .inl v, .inl w => H.Adj v w
    | .inl v, .inr c => c ∉ L v
    | .inr c, .inl v => c ∉ L v
    | .inr c, .inr c' => c ≠ c'
  symm.symm
    | .inl _, .inl _ => H.adj_symm
    | .inl _, .inr _ | .inr _, .inl _ => id
    | .inr _, .inr _ => Ne.symm
  loopless.irrefl
    | .inl _ => H.irrefl
    | .inr _ => fun h => h rfl

variable (H : SimpleGraph V) (L : V → Finset C)

@[simp] theorem listJoin_inl_inl {v w : V} : (listJoin H L).Adj (.inl v) (.inl w) ↔ H.Adj v w :=
  Iff.rfl

@[simp] theorem listJoin_inl_inr {v : V} {c : C} : (listJoin H L).Adj (.inl v) (.inr c) ↔ c ∉ L v :=
  Iff.rfl

@[simp] theorem listJoin_inr_inl {v : V} {c : C} : (listJoin H L).Adj (.inr c) (.inl v) ↔ c ∉ L v :=
  Iff.rfl

@[simp] theorem listJoin_inr_inr {c c' : C} : (listJoin H L).Adj (.inr c) (.inr c') ↔ c ≠ c' :=
  Iff.rfl

/-- **List Equitable Coloring to Equitable Coloring.** -/
theorem listEquitable_iff_equitable [Fintype V] [Fintype C] [DecidableEq C] :
    ListEquitable H L ↔ ∃ e : V ⊕ C → Fin (Fintype.card C), Equitable (listJoin H L) e := by
  constructor
  · rintro ⟨f, hl, hp, hc⟩
    have π : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    refine ⟨Sum.elim (fun v => π (f v)) π, ?_, fun i j => ?_⟩
    · rintro (v | c) (w | c') hadj h
      · exact hp v w hadj (π.injective h)
      · exact hadj (π.injective h ▸ hl v)
      · exact hadj (π.injective h ▸ hl w)
      · exact hadj (π.injective h)
    · have hcls : ∀ i, (univ.filter fun x => Sum.elim (fun v => π (f v)) π x = i).card =
          (univ.filter fun v => f v = π.symm i).card + 1 := by
        intro i
        rw [card_filter_sum]
        have h1 : (univ.filter fun v : V => Sum.elim (fun v => π (f v)) π (.inl v) = i) =
            univ.filter fun v => f v = π.symm i := by
          refine filter_congr fun v _ => ?_
          rw [Sum.elim_inl, Equiv.eq_symm_apply]
        have h2 : (univ.filter fun c : C => Sum.elim (fun v => π (f v)) π (.inr c) = i) =
            {π.symm i} := by
          ext c
          rw [mem_filter, mem_singleton, Sum.elim_inr, Equiv.eq_symm_apply]
          simp
        rw [h1, h2, card_singleton]
      rw [hcls, hcls]
      have := hc (π.symm i) (π.symm j)
      omega
  · rintro ⟨e, hp, hc⟩
    have hinj : Function.Injective fun c => e (.inr c) := by
      intro c c' h
      by_contra hne
      exact hp (.inr c) (.inr c') hne h
    obtain ⟨ρ, hρ⟩ : ∃ ρ : C ≃ Fin (Fintype.card C), ∀ c, ρ c = e (.inr c) :=
      ⟨Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, (Fintype.card_fin _).symm⟩),
        fun _ => rfl⟩
    refine ⟨fun v => ρ.symm (e (.inl v)), fun v => ?_, fun v w hadj h => ?_, fun c c' => ?_⟩
    · by_contra hv
      apply hp (.inl v) (.inr (ρ.symm (e (.inl v)))) hv
      rw [← hρ, Equiv.apply_symm_apply]
    · exact hp (.inl v) (.inl w) hadj (ρ.symm.injective h)
    · show (univ.filter fun v => ρ.symm (e (.inl v)) = c).card ≤
        (univ.filter fun v => ρ.symm (e (.inl v)) = c').card + 1
      have hcls : ∀ c, (univ.filter fun x => e x = ρ c).card =
          (univ.filter fun v => ρ.symm (e (.inl v)) = c).card + 1 := by
        intro c
        rw [card_filter_sum]
        have h1 : (univ.filter fun v : V => e (.inl v) = ρ c) =
            univ.filter fun v => ρ.symm (e (.inl v)) = c :=
          filter_congr fun v _ => Equiv.symm_apply_eq ρ |>.symm
        have h2 : (univ.filter fun c' : C => e (.inr c') = ρ c) = {c} := by
          ext c'
          rw [mem_filter, mem_singleton, hρ, hinj.eq_iff]
          simp
        rw [h1, h2, card_singleton]
      have := hc (ρ c) (ρ c')
      rw [hcls, hcls] at this
      omega

/-- The colors form a clique in the join. -/
theorem listJoin_clique [Fintype C] (i j : Fin (Fintype.card C)) (hij : i ≠ j) :
    (listJoin H L).Adj (.inr ((Fintype.equivFin C).symm i)) (.inr ((Fintype.equivFin C).symm j)) :=
  fun h => hij ((Fintype.equivFin C).symm.injective h)

end Join

/-! ### Treedepth -/

section Forest

variable {X : Type u} {adj : X → X → Prop} {d : ℕ}

/-- Following parents from any vertex reaches a root. -/
theorem ElimForest.exists_root (F : ElimForest X adj d) (x : X) :
    ∃ r, Anc F.parent x r ∧ F.parent r = none := by
  suffices ∀ n x, F.depth x ≤ n → ∃ r, Anc F.parent x r ∧ F.parent r = none from
    this _ x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    have := F.depth_pos x
    omega
  | succ n ih =>
    intro x hx
    cases h : F.parent x with
    | none => exact ⟨x, .refl, h⟩
    | some y =>
      have := F.depth_parent x y h
      obtain ⟨r, hr, hroot⟩ := ih y (by omega)
      exact ⟨r, .head h hr, hroot⟩

/-- Ancestry in a forest lifts along a map that commutes with parents. -/
theorem anc_lift {Y : Type v} {p : X → Option X} {q : Y → Option Y} (φ : X → Y)
    (hφ : ∀ a b, p a = some b → q (φ a) = some (φ b)) {x y : X} (h : Anc p x y) :
    Anc q (φ x) (φ y) :=
  Relation.ReflTransGen.lift (p := fun a b => q a = some b) φ
    (fun a b hab => by simpa [Function.onFun] using hφ a b hab) _ _ h

section SumBot

variable (F : ElimForest X adj d) (P : Type v)

/-- Parents after adding isolated vertices: the new vertices are roots. -/
def sumBotParent : X ⊕ P → Option (X ⊕ P)
  | .inl x => (F.parent x).map .inl
  | .inr _ => none

/-- Depths after adding isolated vertices. -/
def sumBotDepth : X ⊕ P → ℕ
  | .inl x => F.depth x
  | .inr _ => 1

/-- **Isolated vertices.** Adding isolated vertices keeps an elimination forest, of depth at
least one. -/
def ElimForest.sumBot (adj' : X ⊕ P → X ⊕ P → Prop)
    (h₁ : ∀ x y, adj' (.inl x) (.inl y) → adj x y) (h₂ : ∀ a p, ¬ adj' a (.inr p))
    (h₃ : ∀ a p, ¬ adj' (.inr p) a) : ElimForest (X ⊕ P) adj' (max d 1) where
  parent := sumBotParent F P
  depth := sumBotDepth F P
  depth_root a ha := by
    match a, ha with
    | .inl x, ha => exact F.depth_root x (by simpa [sumBotParent] using ha)
    | .inr _, _ => rfl
  depth_parent a b hab := by
    match a, hab with
    | .inl x, hab =>
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hab
      exact F.depth_parent x y hy
    | .inr _, hab => exact absurd hab (by simp [sumBotParent])
  depth_le a := by
    match a with
    | .inl x => exact (F.depth_le x).trans (le_max_left _ _)
    | .inr _ => exact le_max_right _ _
  comparable a b hab := by
    match a, b, hab with
    | .inl x, .inl y, hab =>
      exact (F.comparable x y (h₁ x y hab)).imp
        (anc_lift (q := sumBotParent F P) Sum.inl fun a b h => by simp [sumBotParent, h])
        (anc_lift (q := sumBotParent F P) Sum.inl fun a b h => by simp [sumBotParent, h])
    | _, .inr p, hab => exact absurd hab (h₂ _ p)
    | .inr p, _, hab => exact absurd hab (h₃ _ p)

end SumBot

section Join

variable (F : ElimForest X adj d) (C : Type v) [Fintype C]

/-- The last color in the order of `Fintype.equivFin C`. -/
noncomputable def lastColor (hC : 0 < Fintype.card C) : C :=
  (Fintype.equivFin C).symm ⟨Fintype.card C - 1, by omega⟩

/-- Parents in the joined forest: the colors form a path in the order of `Fintype.equivFin C`,
and the roots of `F` hang below the last color. -/
noncomputable def joinParent : X ⊕ C → Option (X ⊕ C)
  | .inl x => match F.parent x with
    | some y => some (.inl y)
    | none => if hC : 0 < Fintype.card C then some (.inr (lastColor C hC)) else none
  | .inr c => if h : (Fintype.equivFin C c : ℕ) = 0 then none
      else some (.inr ((Fintype.equivFin C).symm ⟨(Fintype.equivFin C c : ℕ) - 1, by omega⟩))

/-- Depths in the joined forest. -/
noncomputable def joinDepth : X ⊕ C → ℕ
  | .inl x => Fintype.card C + F.depth x
  | .inr c => (Fintype.equivFin C c : ℕ) + 1

theorem anc_joinParent_inr (i : ℕ) (hi : i < Fintype.card C) :
    ∀ (j : ℕ) (hj : j < Fintype.card C), i ≤ j →
      Anc (joinParent F C) (.inr ((Fintype.equivFin C).symm ⟨j, hj⟩))
        (.inr ((Fintype.equivFin C).symm ⟨i, hi⟩))
  | 0, _, hij => by
    obtain rfl : i = 0 := by omega
    exact Relation.ReflTransGen.refl
  | j + 1, hj, hij => by
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Relation.ReflTransGen.refl
    · refine Relation.ReflTransGen.head ?_ (anc_joinParent_inr i hi j (by omega) (by omega))
      simp [joinParent]

theorem anc_joinParent_color (c c' : C)
    (h : (Fintype.equivFin C c' : ℕ) ≤ Fintype.equivFin C c) :
    Anc (joinParent F C) (.inr c) (.inr c') := by
  have := anc_joinParent_inr F C _ (Fintype.equivFin C c').isLt _ (Fintype.equivFin C c).isLt h
  simpa using this

theorem anc_joinParent_inl {x y : X} (h : Anc F.parent x y) :
    Anc (joinParent F C) (.inl x) (.inl y) :=
  anc_lift Sum.inl (fun a b hab => by simp [joinParent, hab]) h

/-- Every color is an ancestor of every vertex of `X`. -/
theorem anc_joinParent_inl_inr (x : X) (c : C) : Anc (joinParent F C) (.inl x) (.inr c) := by
  have hC : 0 < Fintype.card C := Fintype.card_pos_iff.2 ⟨c⟩
  obtain ⟨r, hr, hroot⟩ := F.exists_root x
  refine (anc_joinParent_inl F C hr).trans (Relation.ReflTransGen.head
    (b := .inr (lastColor C hC)) (by simp [joinParent, hroot, hC]) ?_)
  refine anc_joinParent_color F C _ _ ?_
  simp only [lastColor, Equiv.apply_symm_apply]
  have := (Fintype.equivFin C c).isLt
  omega

/-- **The color path.** Putting the colors on a path above an elimination forest of the rest
gives an elimination forest of depth `|C| + d` for any graph on `X ⊕ C` that agrees with `adj`
on `X`. -/
noncomputable def ElimForest.join (adj' : X ⊕ C → X ⊕ C → Prop) (hadj : ∀ x y, adj' (.inl x) (.inl y) → adj x y) :
    ElimForest (X ⊕ C) adj' (Fintype.card C + d) where
  parent := joinParent F C
  depth := joinDepth F C
  depth_root a ha := by
    match a, ha with
    | .inl x, ha =>
      cases hx : F.parent x with
      | some y => simp [joinParent, hx] at ha
      | none =>
        have hC : ¬ 0 < Fintype.card C := by
          intro hC
          simp [joinParent, hx, hC] at ha
        have := F.depth_root x hx
        show Fintype.card C + F.depth x = 1
        omega
    | .inr c, ha =>
      have : (Fintype.equivFin C c : ℕ) = 0 := by
        by_contra h
        simp [joinParent, h] at ha
      show (Fintype.equivFin C c : ℕ) + 1 = 1
      omega
  depth_parent a b hab := by
    match a, hab with
    | .inl x, hab =>
      cases hx : F.parent x with
      | some y =>
        simp only [joinParent, hx, Option.some.injEq] at hab
        subst hab
        show Fintype.card C + F.depth x = Fintype.card C + F.depth y + 1
        have := F.depth_parent x y hx
        omega
      | none =>
        have hC : 0 < Fintype.card C := by
          by_contra hC
          simp [joinParent, hx, hC] at hab
        simp only [joinParent, hx, hC, ↓reduceDIte, Option.some.injEq] at hab
        subst hab
        show Fintype.card C + F.depth x = (Fintype.equivFin C (lastColor C hC) : ℕ) + 1 + 1
        simp only [lastColor, Equiv.apply_symm_apply]
        have := F.depth_root x hx
        omega
    | .inr c, hab =>
      have h : (Fintype.equivFin C c : ℕ) ≠ 0 := by
        intro h
        simp [joinParent, h] at hab
      simp only [joinParent, h, ↓reduceDIte, Option.some.injEq] at hab
      subst hab
      show (Fintype.equivFin C c : ℕ) + 1 = _ + 1 + 1
      simp only [Equiv.apply_symm_apply]
      omega
  depth_le a := by
    match a with
    | .inl x =>
      show Fintype.card C + F.depth x ≤ Fintype.card C + d
      have := F.depth_le x
      omega
    | .inr c =>
      show (Fintype.equivFin C c : ℕ) + 1 ≤ Fintype.card C + d
      have := (Fintype.equivFin C c).isLt
      omega
  comparable a b hab := by
    match a, b, hab with
    | .inl x, .inl y, hab =>
      exact (F.comparable x y (hadj x y hab)).imp (anc_joinParent_inl F C) (anc_joinParent_inl F C)
    | .inl x, .inr c, _ => exact Or.inl (anc_joinParent_inl_inr F C x c)
    | .inr c, .inl x, _ => exact Or.inr (anc_joinParent_inl_inr F C x c)
    | .inr c, .inr c', _ =>
      rcases le_total (Fintype.equivFin C c : ℕ) (Fintype.equivFin C c') with h | h
      · exact Or.inr (anc_joinParent_color F C c' c h)
      · exact Or.inl (anc_joinParent_color F C c c' h)

end Join

end Forest

section Treedepth

variable {V : Type u} {C : Type v} [Fintype V] [Fintype C]

/-- **Treedepth of the chain.** If `H` has treedepth at most `d`, then the color-clique join of
the padded graph has treedepth at most `|C| + max d 1`. -/
theorem treedepthLE_listJoin_pad {H : SimpleGraph V} {d : ℕ} (hd : TreedepthLE H.Adj d)
    (L : V → Finset C) (h : C → ℕ) :
    TreedepthLE (listJoin (padGraph H h) (padLists L h)).Adj (Fintype.card C + max d 1) := by
  obtain ⟨F⟩ := hd
  refine ⟨(F.sumBot (PadVert V h) (padGraph H h).Adj (fun x y hxy => by simpa using hxy)
    (fun a p hap => ?_) (fun a p hpa => ?_)).join C _ fun x y hxy => hxy⟩
  · rcases a with a | a <;> simp at hap
  · rcases a with a | a <;> simp at hpa

end Treedepth

end HasseTreedepth
