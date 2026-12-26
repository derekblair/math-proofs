import ForestAssembly
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Logic.Equiv.Option
import Lean.Elab.Tactic.Omega

namespace SumnerSignedRoster

/-- Rooted, directed isomorphism of two signed syntax trees. -/
structure RootIso (t u : Forest) where
  vertices : Vertex t ≃ Vertex u
  at_root : vertices (root t) = root u
  arc_iff : ∀ x y, Arc t x y ↔ Arc u (vertices x) (vertices y)

def RootIso.refl (t : Forest) : RootIso t t := ⟨Equiv.refl _, rfl, fun _ _ => Iff.rfl⟩

def RootIso.trans {t u v : Forest} (a : RootIso t u) (b : RootIso u v) : RootIso t v :=
  ⟨a.vertices.trans b.vertices, by rw [Equiv.trans_apply, a.at_root, b.at_root],
    fun x y => (a.arc_iff x y).trans (b.arc_iff _ _)⟩

def RootIso.symm {t u : Forest} (a : RootIso t u) : RootIso u t :=
  ⟨a.vertices.symm, a.vertices.injective (by rw [Equiv.apply_symm_apply, a.at_root]),
    fun x y => by simpa using (a.arc_iff (a.vertices.symm x) (a.vertices.symm y)).symm⟩

private def branchRelabel {n : Nat} (b : Fin n → Bool × Forest) (e : Fin n ≃ Fin n) :
    Shape (fun i => Vertex (b (e i)).2) ≃ Shape (fun i => Vertex (b i).2) :=
  Equiv.optionCongr (Equiv.sigmaCongrLeft (β := fun i => Vertex (b i).2) e)

private theorem joined_relabel {n : Nat} (b : Fin n → Bool × Forest) (e : Fin n ≃ Fin n)
    (x y : Shape (fun i => Vertex (b (e i)).2)) :
    Joined (fun i => (b (e i)).1) (fun i => root (b (e i)).2) (fun i => Arc (b (e i)).2) x y ↔
      Joined (fun i => (b i).1) (fun i => root (b i).2) (fun i => Arc (b i).2)
        (branchRelabel b e x) (branchRelabel b e y) := by
  rcases x with _ | ⟨i,x⟩ <;> rcases y with _ | ⟨j,y⟩
  · rfl
  · rfl
  · rfl
  · change (∃ h : i = j, Arc (b (e j)).2 (h ▸ x) y) ↔
        (∃ h : e i = e j, Arc (b (e j)).2 (h ▸ x) y)
    by_cases h : i = j
    · subst j
      simp
    · simp [h, e.injective.ne h]

/-- Any bijection of child slots preserves the rooted directed grammar object. -/
def graft_relabel {n : Nat} (b : Fin n → Bool × Forest) (e : Fin n ≃ Fin n) :
    RootIso (graft n (fun i => b (e i))) (graft n b) := by
  let lhs := shapeEquiv n (fun i => b (e i))
  let rhs := shapeEquiv n b
  let mid := branchRelabel b e
  refine ⟨lhs.symm.trans (mid.trans rhs), ?_, ?_⟩
  · change rhs (mid (lhs.symm (root _))) = root _
    rw [← shapeEquiv_root n (fun i => b (e i))]
    change rhs (mid (lhs.symm (lhs none))) = root _
    rw [Equiv.symm_apply_apply]
    exact shapeEquiv_root n b
  · intro x y
    have l := shapeEquiv_arc n (fun i => b (e i)) (lhs.symm x) (lhs.symm y)
    change Arc _ (lhs (lhs.symm x)) (lhs (lhs.symm y)) ↔ _ at l
    simp only [Equiv.apply_symm_apply] at l
    exact l.trans ((joined_relabel b e (lhs.symm x) (lhs.symm y)).trans
      (shapeEquiv_arc n b _ _).symm)

def RootIso.cons {c c' d d' : Forest} (s : Bool) (a : RootIso c c') (b : RootIso d d') :
    RootIso (.cons s c d) (.cons s c' d') := by
  refine ⟨Equiv.sumCongr a.vertices b.vertices, ?_, ?_⟩
  · change Sum.inr (b.vertices (root d)) = Sum.inr (root d')
    rw [b.at_root]
  · intro x y
    cases x <;> cases y
    · exact a.arc_iff _ _
    · change (s = false ∧ _ ∧ _) ↔ (s = false ∧ _ ∧ _)
      rw [← a.at_root, ← b.at_root, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
    · change (s = true ∧ _ ∧ _) ↔ (s = true ∧ _ ∧ _)
      rw [← a.at_root, ← b.at_root, Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
    · exact b.arc_iff _ _

private def swapSlots (A B D : Type) : A ⊕ (B ⊕ D) ≃ B ⊕ (A ⊕ D) where
  toFun
    | .inl x => .inr (.inl x)
    | .inr (.inl y) => .inl y
    | .inr (.inr z) => .inr (.inr z)
  invFun
    | .inl y => .inr (.inl y)
    | .inr (.inl x) => .inl x
    | .inr (.inr z) => .inr (.inr z)
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

def RootIso.swap (s t : Bool) (a b d : Forest) :
    RootIso (.cons s a (.cons t b d)) (.cons t b (.cons s a d)) where
  vertices := swapSlots (Vertex a) (Vertex b) (Vertex d)
  at_root := rfl
  arc_iff := by
    rintro (x | x | x) (y | y | y)
    all_goals
      first
      | rfl
      | (simp [Arc, swapSlots, root] <;> (intro _ _; constructor <;> intro h <;>
          first | exact Sum.inr.inj h | exact congrArg Sum.inr h))

abbrev Child := Bool × Forest

def graftList : List Child → Forest
  | [] => .nil
  | (s,c) :: rest => .cons s c (graftList rest)

def branches : Forest → List Child
  | .nil => []
  | .cons s c d => (s,c) :: branches d

@[simp] theorem graftList_branches (t : Forest) : graftList (branches t) = t := by
  induction t with
  | nil => rfl
  | cons s c d hc hd => simp [branches, graftList, hd]

@[simp] theorem branches_graftList (l : List Child) : branches (graftList l) = l := by
  induction l with
  | nil => rfl
  | cons x r ih => obtain ⟨s,c⟩ := x; simp [branches, graftList, ih]

theorem graftList_perm {a b : List Child} (h : a.Perm b) :
    Nonempty (RootIso (graftList a) (graftList b)) := by
  induction h with
  | nil => exact ⟨RootIso.refl _⟩
  | @cons x l m h ih =>
    obtain ⟨s,c⟩ := x
    obtain ⟨p⟩ := ih
    exact ⟨RootIso.cons s (RootIso.refl c) p⟩
  | swap x y l =>
    obtain ⟨s,c⟩ := x
    obtain ⟨t,d⟩ := y
    exact ⟨RootIso.swap _ _ _ _ _⟩
  | trans h₁ h₂ ih₁ ih₂ =>
    obtain ⟨a⟩ := ih₁
    obtain ⟨b⟩ := ih₂
    exact ⟨a.trans b⟩

def signedChildWord (c : Child) : List Bool := true :: c.1 :: encode c.2

def childKey (c : Child) : Nat ×ₗ Nat := toLex (order c.2, pack (signedChildWord c))

theorem childKey_injective : Function.Injective childKey := by
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have h1 : order a = order b := congrArg (fun k : Nat ×ₗ Nat => (ofLex k).1) h
  have h2 : pack (true :: s :: encode a) = pack (true :: t :: encode b) :=
    congrArg (fun k : Nat ×ₗ Nat => (ofLex k).2) h
  have bits : true :: s :: encode a = true :: t :: encode b := by
    apply pack_inj_of_length _ h2
    simp only [List.length_cons, encode_length, order] at *
    omega
  cases List.cons.inj bits with
  | intro _ h3 =>
    obtain ⟨hst, hab⟩ := List.cons.inj h3
    subst t
    have e : a = b := word_injective (congrArg (List.cons true) hab)
    subst b
    rfl

def childLE (a b : Child) : Prop := childKey a ≤ childKey b
instance : DecidableRel childLE := fun a b => inferInstanceAs (Decidable (childKey a ≤ childKey b))
instance : Std.Total childLE := ⟨fun a b => le_total (childKey a) (childKey b)⟩
instance : IsTrans Child childLE := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
instance : Std.Antisymm childLE := ⟨fun _ _ h₁ h₂ => childKey_injective (le_antisymm h₁ h₂)⟩

def sortChildren (l : List Child) : List Child := l.mergeSort (childLE · ·)

theorem sortChildren_perm (l : List Child) : (sortChildren l).Perm l :=
  List.mergeSort_perm _ _

theorem sortChildren_sorted (l : List Child) : (sortChildren l).Pairwise childLE :=
  List.pairwise_mergeSort' childLE _

theorem sortChildren_idempotent (l : List Child) :
    sortChildren (sortChildren l) = sortChildren l :=
  List.mergeSort_eq_self childLE (sortChildren_sorted l)

theorem sortChildren_of_perm {l r : List Child} (hp : l.Perm r) :
    sortChildren l = sortChildren r :=
  ((sortChildren_perm l).trans (hp.trans (sortChildren_perm r).symm)).eq_of_pairwise'
    (sortChildren_sorted l) (sortChildren_sorted r)

theorem sortChildren_eq_iff_perm {l r : List Child} :
    sortChildren l = sortChildren r ↔ l.Perm r := by
  exact ⟨fun h => (sortChildren_perm l).symm.trans (h ▸ sortChildren_perm r), sortChildren_of_perm⟩

def normalizeRoot (t : Forest) : Forest := graftList (sortChildren (branches t))

theorem normalizeRoot_idempotent (t : Forest) : normalizeRoot (normalizeRoot t) = normalizeRoot t := by
  simp [normalizeRoot, sortChildren_idempotent]

theorem normalizeRoot_iso (t : Forest) : Nonempty (RootIso (normalizeRoot t) t) := by
  simpa only [normalizeRoot, graftList_branches] using graftList_perm (sortChildren_perm (branches t))

private theorem rooted_pack_length_eq {t u : Forest} (h : pack (word t) = pack (word u)) :
    (word t).length = (word u).length := by
  have lower (v : Forest) : 2 ^ (encode v).length ≤ pack (word v) := by
    simp only [word, pack, if_true]
    exact Nat.le_add_right _ _
  have ns (x y : Forest) (e : pack (word x) = pack (word y)) :
      ¬ (word x).length < (word y).length := by
    intro k
    have hle : (word x).length ≤ (encode y).length := by
      simp only [word, List.length_cons] at k ⊢
      omega
    have hk := (pack_lt (word x)).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
    exact (not_lt_of_ge (e.symm ▸ lower y)) hk
  exact Nat.le_antisymm (Nat.le_of_not_gt (ns u t h.symm)) (Nat.le_of_not_gt (ns t u h))

theorem packed_word_injective : Function.Injective (fun t : Forest => pack (word t)) := by
  intro t u h
  apply word_injective
  exact pack_inj_of_length (rooted_pack_length_eq h) h

/-- Exact normalized root-key equality is equivalent to equality of multisets
of literal signed children, with multiplicity and exact arbitrary-size keys. -/
theorem normalized_root_key_iff_child_perm {t u : Forest} :
    pack (word (normalizeRoot t)) = pack (word (normalizeRoot u)) ↔
      (branches t).Perm (branches u) := by
  constructor
  · intro h
    have he : normalizeRoot t = normalizeRoot u := packed_word_injective h
    exact sortChildren_eq_iff_perm.mp (by simpa [normalizeRoot] using congrArg branches he)
  · intro h
    simp [normalizeRoot, sortChildren_of_perm h]

/-- Recursive normalization, sorting at every vertex rather than just the
given root. The sibling suffix uses the same enclosing root. -/
def normalize : Forest → Forest
  | .nil => .nil
  | .cons s c d => normalizeRoot (.cons s (normalize c) (normalize d))

theorem normalize_iso (t : Forest) : Nonempty (RootIso (normalize t) t) := by
  induction t with
  | nil => exact ⟨RootIso.refl _⟩
  | cons s c d hc hd =>
    obtain ⟨a⟩ := hc
    obtain ⟨b⟩ := hd
    obtain ⟨e⟩ := normalizeRoot_iso (.cons s (normalize c) (normalize d))
    exact ⟨e.trans (RootIso.cons s a b)⟩

def normChild (x : Child) : Child := (x.1, normalize x.2)

theorem normalize_branches (t : Forest) :
    branches (normalize t) = sortChildren ((branches t).map normChild) := by
  induction t with
  | nil => simp [normalize, branches, sortChildren]
  | cons s c d hc hd =>
    simp only [normalize, normalizeRoot, branches_graftList, branches, List.map_cons, normChild, hd]
    apply sortChildren_of_perm
    exact List.Perm.cons _ (sortChildren_perm _)

theorem normalize_branches_sorted (t : Forest) : (branches (normalize t)).Pairwise childLE := by
  rw [normalize_branches]
  exact sortChildren_sorted _

theorem normalize_fixed_of_sorted (t : Forest)
    (hs : (branches t).Pairwise childLE)
    (kids : ∀ c ∈ branches t, normalize c.2 = c.2) : normalize t = t := by
  have hl : (branches t).map normChild = branches t := by
    calc
      _ = (branches t).map id := List.map_congr_left (f := normChild) (g := id) (fun c hc => by
        change (c.1, normalize c.2) = c
        rw [kids c hc])
      _ = _ := List.map_id _
  have h := normalize_branches t
  rw [hl] at h
  have hn : sortChildren (branches t) = branches t := List.mergeSort_eq_self childLE hs
  simpa only [graftList_branches] using congrArg graftList (h.trans hn)

theorem normalize_fixed_and_children_fixed (t : Forest) :
    normalize (normalize t) = normalize t ∧
      ∀ c ∈ branches (normalize t), normalize c.2 = c.2 := by
  induction t with
  | nil => simp [normalize, branches]
  | cons s c d hc hd =>
    have hkids : ∀ u ∈ branches (normalize (.cons s c d)), normalize u.2 = u.2 := by
      intro u hu
      simp only [normalize, normalizeRoot, branches_graftList, branches] at hu
      rcases List.mem_cons.mp ((sortChildren_perm _).mem_iff.mp hu) with rfl | h
      · exact hc.1
      · exact hd.2 _ h
    exact ⟨normalize_fixed_of_sorted _ (normalize_branches_sorted _) hkids, hkids⟩

theorem normalize_idempotent (t : Forest) : normalize (normalize t) = normalize t :=
  (normalize_fixed_and_children_fixed t).1

theorem normalize_key_iso {t u : Forest}
    (h : pack (word (normalize t)) = pack (word (normalize u))) :
    Nonempty (RootIso t u) := by
  have he : normalize t = normalize u := packed_word_injective h
  obtain ⟨a⟩ := normalize_iso t
  obtain ⟨b⟩ := normalize_iso u
  exact ⟨a.symm.trans (he.symm ▸ b)⟩

/-- Rooted signed child reordering, generated by sibling swaps at every
vertex. The relation deliberately says nothing about arbitrary directed
isomorphisms until the converse child-fiber theorem is proved. -/
inductive ChildReordering : Forest → Forest → Prop
  | refl (t) : ChildReordering t t
  | symm : ChildReordering a b → ChildReordering b a
  | trans : ChildReordering a b → ChildReordering b c → ChildReordering a c
  | cons (s : Bool) : ChildReordering a a' → ChildReordering d d' →
      ChildReordering (.cons s a d) (.cons s a' d')
  | swap (s t : Bool) (a b d : Forest) :
      ChildReordering (.cons s a (.cons t b d)) (.cons t b (.cons s a d))

theorem reorder_list_perm {a b : List Child} (hp : a.Perm b) :
    ChildReordering (graftList a) (graftList b) := by
  induction hp with
  | nil => exact .refl _
  | @cons x l r h ih =>
    obtain ⟨s,c⟩ := x
    exact .cons s (.refl _) ih
  | swap x y l =>
    obtain ⟨s,c⟩ := x
    obtain ⟨t,d⟩ := y
    exact .swap _ _ _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact .trans ih₁ ih₂

theorem normalization_is_reorder (t : Forest) : ChildReordering (normalize t) t := by
  induction t with
  | nil => exact .refl _
  | cons s c d hc hd =>
    have H :=
      reorder_list_perm (sortChildren_perm (branches (.cons s (normalize c) (normalize d))))
    rw [graftList_branches] at H
    exact H.trans (.cons s hc hd)

theorem normalize_reorder_invariant {t u : Forest} (h : ChildReordering t u) :
    normalize t = normalize u := by
  induction h with
  | refl t => rfl
  | symm h ih => exact ih.symm
  | trans h₁ h₂ i₁ i₂ => exact i₁.trans i₂
  | cons s h₁ h₂ i₁ i₂ => simp [normalize, i₁, i₂]
  | swap s t a b d =>
    have p : (branches (.cons s a (.cons t b d))).Perm (branches (.cons t b (.cons s a d))) :=
      List.Perm.swap _ _ _
    have e := sortChildren_of_perm (p.map normChild)
    rw [← normalize_branches, ← normalize_branches] at e
    simpa only [graftList_branches] using congrArg graftList e

/-- Complete two-way canonicality for arbitrary recursive permutations of
the signed child multiset, stronger than a one-level sorted key. -/
theorem normalize_key_iff_reorder {t u : Forest} :
    pack (word (normalize t)) = pack (word (normalize u)) ↔ ChildReordering t u := by
  constructor
  · intro h
    have e : normalize t = normalize u := packed_word_injective h
    exact (normalization_is_reorder t).symm.trans (e.symm ▸ normalization_is_reorder u)
  · intro h
    rw [normalize_reorder_invariant h]

#print axioms normalize_key_iff_reorder
#print axioms normalize_iso
#print axioms normalize_idempotent
#print axioms normalize_key_iso
#print axioms childKey_injective
#print axioms sortChildren_idempotent
#print axioms normalizeRoot_iso
#print axioms normalized_root_key_iff_child_perm
#print axioms graft_relabel
#print axioms graftList_perm
end SumnerSignedRoster
