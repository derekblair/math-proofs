import MathProofs.HasseJump.Hardness
import MathProofs.HasseJump.Universe

/-! # Rooted tree decompositions and Hasse treewidth

We permit a forest of bags (one can add an empty common root). A vertex has a
highest occurrence, and occurs everywhere from each occurrence up to that one.
Widths are truncated at zero for the empty graph. -/

namespace HasseJump

open Finset HasseTreedepth Param

variable {V : Type} {G : V → V → Prop} {t d : ℕ}

/-- A finite forest of bags with vertex coverage, edge coverage and running intersection. -/
structure Decomposition (G : V → V → Prop) (t : ℕ) where
  Node : Type
  finite : Finite Node
  height : ℕ
  forest : ElimForest Node (fun _ _ => False) height
  bag : Node → Finset V
  small : ∀ i, (bag i).card ≤ t + 1
  home : V → Node
  occurs : ∀ x, x ∈ bag (home x)
  above : ∀ i x, x ∈ bag i → Anc forest.parent i (home x)
  connected : ∀ i j x, x ∈ bag i → Anc forest.parent i j →
    Anc forest.parent j (home x) → x ∈ bag j
  edge : ∀ x y, G x y → ∃ i, x ∈ bag i ∧ y ∈ bag i

def TreewidthLE (G : V → V → Prop) (t : ℕ) := Nonempty (Decomposition G t)

noncomputable def treewidth (G : V → V → Prop) := sInf {t | TreewidthLE G t}

variable [Fintype V]

open scoped Classical in
noncomputable def ancestorBag (F : ElimForest V G d) (x : V) : Finset V :=
  univ.filter (Anc F.parent x)

@[simp] theorem mem_ancestorBag (F : ElimForest V G d) (x y : V) :
    y ∈ ancestorBag F x ↔ Anc F.parent x y := by simp [ancestorBag]

theorem card_ancestorBag (F : ElimForest V G d) (x : V) :
    (ancestorBag F x).card ≤ F.depth x := by
  classical
  induction n : F.depth x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hp : F.parent x with
    | none =>
      have hs : ancestorBag F x ⊆ {x} := by
        intro y hy
        rcases (mem_ancestorBag F x y |>.mp hy).cases_head with he | ⟨z, hz, _⟩
        · simp [he]
        · exact absurd (hp.symm.trans hz) (by simp)
      simpa [← n, F.depth_root x hp] using card_le_card hs
    | some p =>
      have hs : ancestorBag F x ⊆ insert x (ancestorBag F p) := by
        intro y hy
        rcases (mem_ancestorBag F x y |>.mp hy).cases_head with he | ⟨z, hz, ha⟩
        · simp [he]
        · obtain rfl := Option.some.inj (hp.symm.trans hz)
          exact mem_insert_of_mem ((mem_ancestorBag _ _ _).mpr ha)
      have hd := F.depth_parent x p hp
      exact (card_le_card hs).trans ((card_insert_le _ _).trans
        ((Nat.add_le_add_right (ih (F.depth p) (by omega) p rfl) 1).trans (by omega)))

theorem treewidthLE_of_treedepth (h : TreedepthLE G d) : TreewidthLE G (d - 1) := by
  obtain ⟨F⟩ := h
  refine ⟨⟨V, inferInstance, d, F.mono (fun _ _ h => False.elim h) le_rfl,
    ancestorBag F, fun i => (card_ancestorBag F i).trans ((F.depth_le i).trans (by omega)),
    id, fun x => (mem_ancestorBag _ _ _).mpr .refl,
    fun i x hx => (mem_ancestorBag _ _ _).mp hx,
    fun _ _ _ _ _ h => (mem_ancestorBag _ _ _).mpr h, ?_⟩⟩
  intro x y hxy
  rcases F.comparable x y hxy with h | h
  · exact ⟨x, (mem_ancestorBag _ _ _).mpr .refl, (mem_ancestorBag _ _ _).mpr h⟩
  · exact ⟨y, (mem_ancestorBag _ _ _).mpr h, (mem_ancestorBag _ _ _).mpr .refl⟩

theorem treewidth_attained (G : V → V → Prop) : TreewidthLE G (treewidth G) :=
  csInf_mem (s := {t : ℕ | TreewidthLE G t})
    ⟨_, treewidthLE_of_treedepth (treedepthLE_card G)⟩

theorem tw_le_td (P : PosetCode) : treewidth (HasseAdj P.rel) ≤ P.td := by
  have h : TreedepthLE (HasseAdj P.rel) P.td :=
    csInf_mem (s := {d : ℕ | TreedepthLE (HasseAdj P.rel) d})
      ⟨_, treedepthLE_card _⟩
  exact (Nat.sInf_le (s := {t | TreewidthLE (HasseAdj P.rel) t})
    (treewidthLE_of_treedepth h)).trans (Nat.sub_le _ _)

noncomputable def heightTwoTw : Parameterized :=
  heightTwoTd.withParam fun q => treewidth (HasseAdj q.1.code.rel)

theorem fpt_of_w1_of_minJump_tw (M : CostModel)
    (hmin : FPTComputable M heightTwoTw fun q : {Q : Poset // Q.code.height ≤ 2} =>
      minJumpCountCode q.1.code) : ∀ P, W1 M P → FPT M P :=
  fpt_of_w1 M (fpt_of_w1_of_minJump M
    (hmin.withParam (P := heightTwoTw) (κ := heightTwoTd.param) (g := id) (fun q => tw_le_td q.1.code)))

/-- Pull bags back along the projection from the two copies. -/
noncomputable def doubleBags {W : Type} (D : Decomposition G t) (e : W ≃ V × Bool)
    (H : W → W → Prop) (h : ∀ x y, H x y → (e x).1 = (e y).1 ∨ G (e x).1 (e y).1) :
    Decomposition H (2 * t + 1) := by
  classical
  let B := fun i => ((D.bag i) ×ˢ (univ : Finset Bool)).map e.symm.toEmbedding
  have mem (i) (x : W) : x ∈ B i ↔ (e x).1 ∈ D.bag i := by
    rw [show B i = _ from rfl, mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using (mem_product.mp ha).1
    · intro hx
      exact ⟨e x, mem_product.mpr ⟨hx, mem_univ _⟩, e.symm_apply_apply _⟩
  refine ⟨D.Node, D.finite, D.height, D.forest, B, ?_, fun x => D.home (e x).1,
    fun x => (mem _ _).mpr (D.occurs _),
    fun i x hx => D.above _ _ ((mem _ _).mp hx),
    fun i j x hx hij hj => (mem _ _).mpr (D.connected _ _ _ ((mem _ _).mp hx) hij hj), ?_⟩
  · intro i
    simp only [B, card_map, card_product, card_univ, Fintype.card_bool]
    have := D.small i
    omega
  · intro x y hxy
    simp only [mem]
    rcases h x y hxy with he | hg
    · rw [he]
      exact ⟨_, D.occurs _, D.occurs _⟩
    · exact D.edge _ _ hg

/-- Doubling preserves the underlying forest of bags. -/
noncomputable def liftBags (P : PosetCode) (D : Decomposition (HasseAdj P.rel) t) :
    Decomposition (HasseAdj (liftCode P).rel) (2 * t + 1) := by
  refine doubleBags D (copyE P).symm _ ?_
  intro x y h
  rcases h with h | h
  · exact ((rel_liftCode P x y).mp h.1).2.2.imp_right Or.inl
  · exact ((rel_liftCode P y x).mp h.1).2.2.imp Eq.symm Or.inr

theorem tw_liftCode (P : PosetCode) :
    treewidth (HasseAdj (liftCode P).rel) ≤ 2 * treewidth (HasseAdj P.rel) + 1 := by
  obtain ⟨D⟩ := treewidth_attained (HasseAdj P.rel)
  exact Nat.sInf_le (s := {t | TreewidthLE (HasseAdj (liftCode P).rel) t}) ⟨liftBags P D⟩

/-- Path decompositions have all bag nodes on a single chain. -/
def PathwidthLE (G : V → V → Prop) (t : ℕ) :=
  ∃ D : Decomposition G t, ∀ i j, Anc D.forest.parent i j ∨ Anc D.forest.parent j i

noncomputable def pathwidth (G : V → V → Prop) := sInf {t | PathwidthLE G t}

theorem pathwidth_attained (G : V → V → Prop) : PathwidthLE G (pathwidth G) := by
  let F : ElimForest Unit (fun _ _ => False) 1 :=
    ⟨fun _ => none, fun _ => 1, by simp, by simp, by simp, by simp⟩
  let D : Decomposition G (Fintype.card V) :=
    ⟨Unit, inferInstance, 1, F, fun _ => univ, by simp, fun _ => (),
     fun _ => mem_univ _, fun _ _ _ => .refl, fun _ _ _ _ _ _ => mem_univ _,
     fun _ _ _ => ⟨(), mem_univ _, mem_univ _⟩⟩
  exact csInf_mem (s := {t | PathwidthLE G t}) ⟨_, D, fun _ _ => Or.inl .refl⟩

theorem pw_liftCode (P : PosetCode) :
    pathwidth (HasseAdj (liftCode P).rel) ≤ 2 * pathwidth (HasseAdj P.rel) + 1 := by
  obtain ⟨D, h⟩ := pathwidth_attained (HasseAdj P.rel)
  exact Nat.sInf_le (s := {t | PathwidthLE (HasseAdj (liftCode P).rel) t})
    ⟨liftBags P D, h⟩

/-- A compatible schedule may order vertices with the same home arbitrarily.
Every scheduled ancestor must have its home on the path to the root. -/
def FollowsHomes (D : Decomposition G t) (S : Schedule V) : Prop :=
  ∀ p ∈ S, ∀ y ∈ p.2, Anc D.forest.parent (D.home p.1) (D.home y)

omit [Fintype V] in
theorem home_path_bound (D : Decomposition G t) (x : V) (s : Finset V)
    (hs : ∀ y ∈ s, Anc D.forest.parent (D.home x) (D.home y)) :
    s.card ≤ D.height * (t + 1) := by
  classical
  let := D.finite
  let := Fintype.ofFinite D.Node
  let A := ancestorBag D.forest (D.home x)
  have sub : s ⊆ A.biUnion D.bag := fun y hy =>
    mem_biUnion.mpr ⟨D.home y, (mem_ancestorBag _ _ _).mpr (hs y hy), D.occurs _⟩
  calc
    s.card ≤ (A.biUnion D.bag).card := card_le_card sub
    _ ≤ ∑ i ∈ A, (D.bag i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, (t + 1) := sum_le_sum fun i _ => D.small i
    _ = A.card * (t + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_ancestorBag _ _).trans (D.forest.depth_le _))

omit [Fintype V] in
theorem schedule_bag_bound [DecidableEq V] (D : Decomposition G t)
    {parent : V → Option V} {S : Schedule V} (hs : IsSched parent S)
    (hf : FollowsHomes D S) {x : V} {a : List V} (hp : (x, a) ∈ S) :
    a.length + 1 ≤ D.height * (t + 1) := by
  have nd : (x :: a).Nodup :=
    List.nodup_cons.mpr ⟨not_mem_chain_of_sched hs hp, chain_nodup_of_sched hs (hs.chain _ hp)⟩
  calc
    a.length + 1 = (x :: a).toFinset.card := (List.toFinset_card_of_nodup nd).symm
    _ ≤ _ := home_path_bound D x _ (by
      intro y hy
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with rfl | h
      · exact .refl
      · exact hf _ hp y h)

theorem depth_of_decomposition (q : SchedIn) {n t : ℕ} {G : Fin n → Fin n → Prop}
    (D : Decomposition G t) {parent : Fin n → Option (Fin n)} {S : Schedule (Fin n)}
    (hs : IsSched parent S) (hf : FollowsHomes D S) (he : q.1.2 = mapS Fin.val S) :
    depth q.1 ≤ D.height * (t + 1) - 1 := by
  unfold depth
  rw [he]
  apply maxList_le
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  obtain ⟨⟨x,a⟩, ha, rfl⟩ := List.mem_map.mp hp
  simp only [List.length_map]
  have := schedule_bag_bound D hs hf ha
  omega

theorem runSched_time_of_decomposition (M : CostModel) :
    ∃ (time : SchedIn → ℕ) (C E : ℕ), M.Runs runSched time ∧
      ∀ (q : SchedIn) {n t : ℕ} {G : Fin n → Fin n → Prop} (D : Decomposition G t)
        {parent : Fin n → Option (Fin n)} {S : Schedule (Fin n)},
        IsSched parent S → FollowsHomes D S → q.1.2 = mapS Fin.val S →
        time q ≤ C * ((Q (D.height * (t + 1) - 1 + 2) + 1) * (csize q.1 + 1)) ^ E := by
  obtain ⟨time, C, E, hr, ht⟩ := runSched_time M
  refine ⟨time, C, E, hr, ?_⟩
  intro q n t G D parent S hs hf he
  have hd := depth_of_decomposition q D hs hf he
  exact (ht q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Q_mono (Nat.add_le_add_right hd 2)) 1)) E))

/-- Realize a reflexive forest order by parent pointers. The parent has the
largest predecessor set among strict ancestors. -/
theorem forest_of_order (R : V → V → Prop) (re : ∀ x, R x x)
    (tr : ∀ {x y z}, R x y → R y z → R x z)
    (anti : ∀ {x y}, R x y → R y x → x = y)
    (linear : ∀ {x y z}, R x y → R x z → R y z ∨ R z y)
    (edges : ∀ x y, G x y → R x y ∨ R y x)
    (bound : ∀ x (s : Finset V), (∀ y ∈ s, R x y) → s.card ≤ d) :
    ∃ F : ElimForest V G d, ∀ x y, Anc F.parent x y ↔ R x y := by
  classical
  let A := fun x => univ.filter (R x)
  have mem (x y) : y ∈ A x ↔ R x y := by simp [A]
  have self (x) := (mem x x).mpr (re x)
  have sub {x y} (h : R x y) (ne : y ≠ x) : A y ⊆ (A x).erase x := by
    intro z hz
    have hy := (mem y z).mp hz
    refine mem_erase.mpr ⟨?_, (mem _ _).mpr (tr h hy)⟩
    rintro rfl
    exact ne (anti hy h)
  have step (x) : ∃ p : Option V, match p with
      | none => (A x).erase x = ∅
      | some y => (A x).erase x = A y := by
    by_cases hn : ((A x).erase x).Nonempty
    · obtain ⟨y, hy, hmax⟩ := exists_max_image _ (fun z => (A z).card) hn
      obtain ⟨hne, hxy⟩ := mem_erase.mp hy
      have hr := (mem _ _).mp hxy
      refine ⟨some y, Subset.antisymm ?_ (sub hr hne)⟩
      intro z hz
      have hxz := (mem _ _).mp (mem_erase.mp hz).2
      rcases linear hr hxz with h | h
      · exact (mem _ _).mpr h
      by_cases he : y = z
      · exact he ▸ self y
      have := card_le_card (sub h he)
      have := card_erase_add_one (self z)
      have := hmax z hz
      omega
    · exact ⟨none, not_nonempty_iff_eq_empty.mp hn⟩
  choose p hp using step
  have eq {x y} (h : p x = some y) : (A x).erase x = A y := by
    have := hp x
    rwa [h] at this
  have dec {x y} (h : p x = some y) : (A x).card = (A y).card + 1 := by
    rw [← eq h, card_erase_add_one (self x)]
  have iffR (x y) : Anc p x y ↔ R x y := by
    constructor
    · intro h
      induction h with
      | refl => exact re _
      | tail _ h ih =>
        apply tr ih
        exact (mem _ _).mp (mem_of_mem_erase ((eq h).symm ▸ self _))
    · induction n : (A x).card using Nat.strong_induction_on generalizing x with
      | h n ih =>
        intro h
        by_cases he : y = x
        · subst y; exact .refl
        have hy := mem_erase.mpr ⟨he, (mem x y).mpr h⟩
        cases hpx : p x with
        | none =>
          have := hp x
          rw [hpx] at this
          change (A x).erase x = ∅ at this
          simp [this] at hy
        | some z =>
          rw [eq hpx] at hy
          exact .head hpx (ih _ (by have := dec hpx; omega) z rfl ((mem _ _).mp hy))
  refine ⟨⟨p, fun x => (A x).card, ?_, fun _ _ => dec,
    fun x => bound x _ fun y hy => (mem _ _).mp hy,
    fun x y h => (edges x y h).imp (iffR _ _).mpr (iffR _ _).mpr⟩, iffR⟩
  intro x hx
  have := hp x
  rw [hx] at this
  change (A x).erase x = ∅ at this
  rw [← card_erase_add_one (self x), this, card_empty]

omit [Fintype V] in
theorem common_path {p : V → Option V} {x y z : V}
    (h : Anc p x y) (k : Anc p x z) : Anc p y z ∨ Anc p z y := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl k
  | head h a ih =>
    rcases k.cases_head with rfl | ⟨w, hw, hwz⟩
    · exact Or.inr (.head h a)
    · obtain rfl := Option.some.inj (h.symm.trans hw)
      exact ih hwz

omit [Fintype V] in
theorem ancestor_depth (F : ElimForest V G d) {x y : V} (h : Anc F.parent x y) :
    x = y ∨ F.depth y < F.depth x := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih =>
    right
    have := F.depth_parent _ _ h
    rcases ih with rfl | h <;> omega

/-- Replace each node by a chain of the vertices whose highest bag is that node.
The index of a vertex breaks ties within one node. -/
theorem forest_of_index (D : Decomposition G t) {n : ℕ} (idx : V ↪ Fin n) :
    ∃ F : ElimForest V G (D.height * (t + 1)), ∀ x y,
      Anc F.parent x y ↔ Anc D.forest.parent (D.home x) (D.home y) ∧
        (D.home x = D.home y → idx y ≤ idx x) := by
  classical
  let R := fun x y => Anc D.forest.parent (D.home x) (D.home y) ∧
    (D.home x = D.home y → idx y ≤ idx x)
  have cmp {i x y} (hx : Anc D.forest.parent i (D.home x))
      (hy : Anc D.forest.parent i (D.home y)) : R x y ∨ R y x := by
    by_cases he : D.home x = D.home y
    · rcases le_total (idx y) (idx x) with h | h
      · exact Or.inl ⟨by rw [he]; exact .refl, fun _ => h⟩
      · exact Or.inr ⟨by rw [he]; exact .refl, fun _ => h⟩
    exact (common_path hx hy).imp (fun h => ⟨h, fun e => (he e).elim⟩)
      (fun h => ⟨h, fun e => (he e.symm).elim⟩)
  have antisymm {i j} (h : Anc D.forest.parent i j) (k : Anc D.forest.parent j i) : i = j := by
    rcases ancestor_depth D.forest h with e | a
    · exact e
    rcases ancestor_depth D.forest k with e | b
    · exact e.symm
    omega
  have tr : ∀ {x y z}, R x y → R y z → R x z := by
    intro x y z a b
    refine ⟨a.1.trans b.1, fun e => ?_⟩
    have h := antisymm a.1 (show Anc D.forest.parent (D.home y) (D.home x) by rw [e]; exact b.1)
    exact (b.2 (h.symm.trans e)).trans (a.2 h)
  have anti : ∀ {x y}, R x y → R y x → x = y := by
    intro x y a b
    have e := antisymm a.1 b.1
    exact idx.injective (le_antisymm (b.2 e.symm) (a.2 e))
  have edge : ∀ x y, G x y → R x y ∨ R y x := by
    intro x y h
    obtain ⟨i, hx, hy⟩ := D.edge x y h
    exact cmp (D.above i x hx) (D.above i y hy)
  have bound (x) (s : Finset V) (hs : ∀ y ∈ s, R x y) : s.card ≤ D.height * (t + 1) := by
    exact home_path_bound D x s fun y hy => (hs y hy).1
  obtain ⟨F, hF⟩ := forest_of_order R (fun _ => ⟨.refl, fun _ => le_rfl⟩) tr anti
    (fun a b => cmp a.1 b.1) edge bound
  exact ⟨F, hF⟩

theorem forest_of_decomposition (D : Decomposition G t) :
    ∃ F : ElimForest V G (D.height * (t + 1)), ∀ x y,
      Anc F.parent x y → Anc D.forest.parent (D.home x) (D.home y) := by
  obtain ⟨F,hF⟩ := forest_of_index D (Fintype.equivFin V).toEmbedding
  exact ⟨F, fun x y h => ((hF x y).mp h).1⟩

omit [Fintype V] in
theorem forest_chain (F : ElimForest V G d) (x : V) :
    ∃ a, Chain F.parent x a ∧ ∀ y ∈ a, Anc F.parent x y ∧ F.depth y < F.depth x := by
  induction n : F.depth x using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases hp : F.parent x with
    | none => exact ⟨[], .root x hp, by simp⟩
    | some p =>
      have hd := F.depth_parent _ _ hp
      obtain ⟨a, ha, h⟩ := ih (F.depth p) (by omega) p rfl
      refine ⟨a ++ [p], .cons p x a hp ha, ?_⟩
      intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨h1,h2⟩ := h y hy
        exact ⟨.head hp h1, by omega⟩
      · obtain rfl := List.mem_singleton.mp hy
        exact ⟨.single hp, by omega⟩

/-- Schedule the vertices in decreasing order of depth. -/
theorem schedule_of_decomposition [DecidableEq V] (D : Decomposition G t) :
    ∃ (parent : V → Option V) (S : Schedule V), IsSched parent S ∧ FollowsHomes D S ∧
      ∀ x y, G x y → Anc parent x y ∨ Anc parent y x := by
  obtain ⟨F,hF⟩ := forest_of_decomposition D
  choose a ha hb using forest_chain F
  let cmp := fun x y => decide (F.depth y ≤ F.depth x)
  let L := (univ : Finset V).toList.mergeSort cmp
  have mem (x : V) : x ∈ L := by simp [L]
  have sorted : L.Pairwise (fun x y => cmp x y = true) := by
    apply List.pairwise_mergeSort
    · simp only [cmp, decide_eq_true_eq]
      intro x y z h k
      exact k.trans h
    · simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      exact fun x y => le_total _ _
  let S := L.map fun x => (x, a x)
  have he : S.map Prod.fst = L := by simp [S, Function.comp_def]
  refine ⟨F.parent, S, ⟨?_, ?_, ?_, ?_⟩, ?_, F.comparable⟩
  · rw [he]
    exact (List.mergeSort_perm _ _).nodup_iff.mpr (nodup_toList _)
  · intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact ha x
  · rw [he]; exact mem
  · intro p hp y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    rw [he]
    change L.idxOf x < L.idxOf y
    have hx := List.idxOf_lt_length_iff.mpr (mem x)
    have hz := List.idxOf_lt_length_iff.mpr (mem y)
    have hd := (hb x y hy).2
    rcases lt_trichotomy (L.idxOf x) (L.idxOf y) with h | h | h
    · exact h
    · have heq : x = y := by
        calc
          x = L[L.idxOf x] := (List.getElem_idxOf hx).symm
          _ = L[L.idxOf y] := by simp [h]
          _ = y := List.getElem_idxOf hz
      exact absurd (heq ▸ hd : F.depth y < F.depth y) (lt_irrefl _)
    · have hh := List.pairwise_iff_getElem.mp sorted _ _ hz hx h
      simp only [cmp, List.getElem_idxOf, decide_eq_true_eq] at hh
      exact absurd hh (not_le.mpr hd)
  · intro p hp y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact hF x y (hb x y hy).1

/-- Existence and execution cost on the resulting coded input. The time
bound starts after the rows and schedule have been supplied. -/
theorem run_of_decomposition (M : CostModel) :
    ∃ (time : SchedIn → ℕ) (C E : ℕ), M.Runs runSched time ∧
      ∀ {n t : ℕ} (_ : 0 < n) (lt : Fin n → Fin n → Prop) [DecidableRel lt]
        [IsStrictOrder (Fin n) lt] (D : Decomposition (HasseAdj lt) t)
        (rows : List (List Bool)), (∀ a b : Fin n, entry rows a b = coversB lt a b) →
        ∃ q : SchedIn, q.1.1 = rows ∧ runSched q = maxBumps (R := lt) univ ∧
          time q ≤ C * ((Q (D.height * (t + 1) - 1 + 2) + 1) * (csize q.1 + 1)) ^ E := by
  obtain ⟨time, C, E, hr, ht⟩ := runSched_time_of_decomposition M
  refine ⟨time, C, E, hr, ?_⟩
  intro n t hn lt _ _ D rows hrows
  obtain ⟨p, S, hs, hf, hc⟩ := schedule_of_decomposition D
  have hv : ValidS (rows, mapS Fin.val S) := by
    refine ⟨n, p, S, hs, rfl, ?_⟩
    intro a b
    change entry rows a b = true → entry rows b a = false
    rw [hrows, hrows]
    exact coversB_asym a b
  let q : SchedIn := ⟨_, hv⟩
  exact ⟨q, rfl, runSched_eq_maxBumps hn
    (fun x y h => hc x y (Or.inl ((coversB_eq_true lt).mp h))) hs q rfl hrows,
    ht q D hs hf rfl⟩

end HasseJump
