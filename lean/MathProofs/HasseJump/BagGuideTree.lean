import MathProofs.HasseJump.BagGuideSearch

/-! # The guide: a rooted tree of bags

A `GuideTree` is a rooted binary tree whose nodes carry bags of names; it is the shape
of a guide. A fork of larger degree is a chain of forks sharing their bag, as in the
written argument. Three properties make a guide usable. Every edge of the graph between
two names of the guide lies in a bag (`Covers`). The occurrences of every name are
linked: a name of the bag of a node that occurs in a child lies in the bag of the
child, and a name of two children lies in the bag of the node (`Linked`). By induction
on the tree, an occurrence whose parent lacks the name is the highest occurrence, so
the occurrences of a name form a connected subtree (`Connected`), and every name has a
highest occurrence. Every node is ordinary, with a bag of at most `5t+1` names, or an
additional leaf with at most `p` names off the bag of its parent (`Sized`).
-/

namespace HasseJump.Frontier.Detour.Guide

open Finset Detour

variable {n : ℕ} {G : Fin n → Fin n → Bool} {X : Area n} {t p : ℕ}

/-- A rooted binary tree of bags. -/
inductive GuideTree (n : ℕ) : Type where
  | tip (bag : Area n) : GuideTree n
  | fork (bag : Area n) (l r : GuideTree n) : GuideTree n

/-- The bag at the root of a guide tree. -/
def GuideTree.bag : GuideTree n → Area n
  | .tip bag => bag
  | .fork bag _ _ => bag

/-- Every name occurring in a bag of a guide tree. -/
def GuideTree.names : GuideTree n → Area n
  | .tip bag => bag
  | .fork bag l r => bag ∪ (l.names ∪ r.names)

/-- Every bag of a guide tree. -/
def GuideTree.bags : GuideTree n → Finset (Area n)
  | .tip bag => {bag}
  | .fork bag l r => insert bag (l.bags ∪ r.bags)

/-- The subtree at a position: the empty path is the root, `false :: q` lies in the
left child of a fork and `true :: q` in the right one. -/
def GuideTree.at : GuideTree n → List Bool → Option (GuideTree n)
  | g, [] => some g
  | .tip _, _ :: _ => none
  | .fork _ l _, false :: q => l.at q
  | .fork _ _ r, true :: q => r.at q

@[simp] theorem GuideTree.at_nil (g : GuideTree n) : g.at [] = some g := by
  cases g <;> rfl

@[simp] theorem GuideTree.at_tip {bag : Area n} (b : Bool) (q : List Bool) :
    (GuideTree.tip bag).at (b :: q) = none := by
  cases b <;> rfl

@[simp] theorem GuideTree.at_left {bag : Area n} {l r : GuideTree n} (q : List Bool) :
    (GuideTree.fork bag l r).at (false :: q) = l.at q := rfl

@[simp] theorem GuideTree.at_right {bag : Area n} {l r : GuideTree n} (q : List Bool) :
    (GuideTree.fork bag l r).at (true :: q) = r.at q := rfl

/-- A name in the bag of a node is a name of the node. -/
theorem GuideTree.bag_subset_names (g : GuideTree n) : g.bag ⊆ g.names := by
  cases g with
  | tip bag => exact subset_rfl
  | fork bag l r => exact fun x hx => mem_union_left _ hx

/-- The names of a subtree are names of the tree. -/
theorem GuideTree.at_names : ∀ (g : GuideTree n) (p : List Bool) (ν : GuideTree n),
    g.at p = some ν → ν.names ⊆ g.names := by
  intro g p
  induction p generalizing g with
  | nil =>
    intro ν h
    rw [GuideTree.at_nil] at h
    have eq : g = ν := Option.some.inj h
    subst eq
    exact subset_rfl
  | cons b p ih =>
    intro ν h
    cases g with
    | tip bag => cases b <;> simp at h
    | fork bag l r =>
      cases b with
      | false =>
        exact (ih l ν (by rw [GuideTree.at_left] at h; exact h)).trans
          (fun x hx => mem_union_right _ (mem_union_left _ hx))
      | true =>
        exact (ih r ν (by rw [GuideTree.at_right] at h; exact h)).trans
          (fun x hx => mem_union_right _ (mem_union_right _ hx))

/-- The bags of a subtree are bags of the tree. -/
theorem GuideTree.at_bags : ∀ (g : GuideTree n) (p : List Bool) (ν : GuideTree n),
    g.at p = some ν → ν.bags ⊆ g.bags := by
  intro g p
  induction p generalizing g with
  | nil =>
    intro ν h
    rw [GuideTree.at_nil] at h
    have eq : g = ν := Option.some.inj h
    subst eq
    exact subset_rfl
  | cons b p ih =>
    intro ν h
    cases g with
    | tip bag => cases b <;> simp at h
    | fork bag l r =>
      cases b with
      | false =>
        refine (ih l ν (by rw [GuideTree.at_left] at h; exact h)).trans ?_
        intro x hx
        exact mem_insert_of_mem (mem_union_left _ hx)
      | true =>
        refine (ih r ν (by rw [GuideTree.at_right] at h; exact h)).trans ?_
        intro x hx
        exact mem_insert_of_mem (mem_union_right _ hx)

/-- The occurrences of every name are connected: an occurrence whose parent lacks the
name is the highest occurrence, so every occurrence lies in its subtree. The root is
its own parent. -/
def GuideTree.Connected (g : GuideTree n) : Prop :=
  ∀ x p ν, g.at p = some ν → x ∈ ν.bag →
    (∃ ρ, g.at p.dropLast = some ρ ∧ x ∈ ρ.bag) ∨
    (∀ q μ, g.at q = some μ → x ∈ μ.bag → p <+: q)

/-- The occurrences of every name are linked: a name of the bag of a node that occurs
in a child lies in the bag of the child, and a name of two children lies in the bag of
the node. -/
def GuideTree.Linked : GuideTree n → Prop
  | .tip _ => True
  | .fork bag l r =>
      Linked l ∧ Linked r ∧ bag ∩ l.names ⊆ l.bag ∧ bag ∩ r.names ⊆ r.bag ∧
        l.names ∩ r.names ⊆ bag

/-- The step of the connectedness of the occurrences at a node, for the child `κ`
reached from the position `b :: p`; the child `ω` is reached by the other direction. -/
theorem linked_step {F κ ω : GuideTree n} {bag : Area n} {b : Bool} {x : Fin n}
    {p : List Bool} {ν : GuideTree n} (conn : κ.Connected) (hl : bag ∩ κ.names ⊆ κ.bag)
    (hab : κ.names ∩ ω.names ⊆ bag) (hκ : x ∈ ν.bag → x ∈ κ.names)
    (root : F.bag = bag) (step : ∀ q, F.at (b :: q) = κ.at q)
    (aside : ∀ q, F.at ((!b) :: q) = ω.at q) (atp : κ.at p = some ν) (hx : x ∈ ν.bag) :
    (∃ ρ, F.at (b :: p).dropLast = some ρ ∧ x ∈ ρ.bag) ∨
    (∀ q μ, F.at q = some μ → x ∈ μ.bag → (b :: p) <+: q) := by
  have names : x ∈ κ.names := hκ hx
  have inbag : x ∈ bag → x ∈ κ.bag := fun hxb => hl (mem_inter.mpr ⟨hxb, names⟩)
  -- once the root lacks `x`, every occurrence of `F` lies in the child `κ`
  have excluded : x ∉ bag → ∀ q μ, F.at q = some μ → x ∈ μ.bag → ∃ q', q = b :: q' := by
    intro hxb q μ atq hxμ
    cases q with
    | nil =>
      rw [GuideTree.at_nil] at atq
      have eq : μ = F := (Option.some.inj atq).symm
      rw [eq, root] at hxμ
      exact absurd hxμ hxb
    | cons c q' =>
      by_cases hcb : c = b
      · exact ⟨q', by rw [hcb]⟩
      · have hc : c = !b := by cases c <;> cases b <;> simp_all
        have occ : ω.at q' = some μ := by rw [← aside, ← hc]; exact atq
        exact absurd (hab (mem_inter.mpr ⟨names, GuideTree.at_names ω q' μ occ
          (GuideTree.bag_subset_names μ hxμ)⟩)) hxb
  rcases conn x p ν atp hx with ⟨ρ, hρ, hxρ⟩ | below
  · cases p with
    | nil =>
      by_cases hxb : x ∈ bag
      · exact Or.inl ⟨F, by simp, by rw [root]; exact hxb⟩
      · refine Or.inr ?_
        intro q μ atq hxμ
        obtain ⟨q', eq⟩ := excluded hxb q μ atq hxμ
        subst eq
        exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩
    | cons c p' =>
      refine Or.inl ⟨ρ, ?_, hxρ⟩
      rw [List.dropLast_cons_cons, step]
      exact hρ
  · by_cases hxb : x ∈ bag
    · cases p with
      | nil => exact Or.inl ⟨F, by simp, by rw [root]; exact hxb⟩
      | cons c p' =>
        obtain ⟨t, ht⟩ := below [] κ (GuideTree.at_nil κ) (inbag hxb)
        simp at ht
    · refine Or.inr ?_
      intro q μ atq hxμ
      obtain ⟨q', eq⟩ := excluded hxb q μ atq hxμ
      subst eq
      have occ : κ.at q' = some μ := by rw [← step]; exact atq
      exact List.cons_prefix_cons.mpr ⟨rfl, below q' μ occ hxμ⟩

/-- Linked occurrences are connected. -/
theorem GuideTree.linked_connected {g : GuideTree n} (h : g.Linked) : g.Connected := by
  induction g with
  | tip bag =>
    intro x p ν atp hx
    cases p with
    | nil =>
      rw [GuideTree.at_nil] at atp
      have eq : ν = GuideTree.tip bag := (Option.some.inj atp).symm
      subst eq
      exact Or.inl ⟨.tip bag, by simp, hx⟩
    | cons b p => cases b <;> simp at atp
  | fork bag l r ihl ihr =>
    obtain ⟨hll, hlr, hl, hr, hab⟩ := h
    intro x p ν atp hx
    cases p with
    | nil =>
      rw [GuideTree.at_nil] at atp
      have eq : ν = GuideTree.fork bag l r := (Option.some.inj atp).symm
      subst eq
      exact Or.inl ⟨.fork bag l r, by simp, hx⟩
    | cons b p =>
      cases b with
      | false =>
        rw [GuideTree.at_left] at atp
        exact linked_step (ihl hll) hl hab
          (fun hxν => GuideTree.at_names l p ν atp (GuideTree.bag_subset_names ν hxν))
          rfl (fun q => rfl) (fun q => rfl) atp hx
      | true =>
        rw [GuideTree.at_right] at atp
        have hab' : r.names ∩ l.names ⊆ bag := by
          rw [Finset.inter_comm]
          exact hab
        exact linked_step (ihr hlr) hr hab'
          (fun hxν => GuideTree.at_names r p ν atp (GuideTree.bag_subset_names ν hxν))
          rfl (fun q => rfl) (fun q => rfl) atp hx

/-- Every name of a guide tree occurs in some bag. -/
theorem GuideTree.occurs {g : GuideTree n} {x : Fin n} (hx : x ∈ g.names) :
    ∃ p ν, g.at p = some ν ∧ x ∈ ν.bag := by
  induction g with
  | tip bag => exact ⟨[], .tip bag, rfl, hx⟩
  | fork bag l r ihl ihr =>
    rcases mem_union.mp hx with h | h
    · exact ⟨[], .fork bag l r, rfl, h⟩
    rcases mem_union.mp h with h | h
    · obtain ⟨p, ν, atp, hxν⟩ := ihl h
      exact ⟨false :: p, ν, atp, hxν⟩
    · obtain ⟨p, ν, atp, hxν⟩ := ihr h
      exact ⟨true :: p, ν, atp, hxν⟩

/-- Every name of a connected guide tree has a highest occurrence: a position whose bag
holds the name and below which every occurrence lies. -/
theorem GuideTree.highest {g : GuideTree n} (conn : g.Connected) {x : Fin n}
    (hx : x ∈ g.names) :
    ∃ p ν, g.at p = some ν ∧ x ∈ ν.bag ∧ ∀ q μ, g.at q = some μ → x ∈ μ.bag → p <+: q := by
  obtain ⟨p, ν, atp, hxν⟩ := GuideTree.occurs hx
  induction hp : p.length using Nat.strongRecOn generalizing p ν atp hxν with
  | ind m ih =>
    rcases conn x p ν atp hxν with ⟨ρ, hρ, hxρ⟩ | below
    · cases p with
      | nil => exact ⟨[], ν, atp, hxν, fun q μ _ _ => List.nil_prefix⟩
      | cons c p' =>
        have shorter : (c :: p').dropLast.length < (c :: p').length := by
          rw [List.length_dropLast_cons, List.length_cons]
          omega
        rw [hp] at shorter
        exact ih _ shorter (c :: p').dropLast ρ hρ hxρ rfl
    · exact ⟨p, ν, atp, hxν, below⟩

/-- Every edge of the graph between two names of the guide tree lies in a bag. -/
def GuideTree.Covers (G : Fin n → Fin n → Bool) (g : GuideTree n) : Prop :=
  ∀ u ∈ g.names, ∀ v ∈ g.names, G u v = true → ∃ q ∈ g.bags, u ∈ q ∧ v ∈ q

/-- A guide tree covering the edges of a graph covers the edges of any subgraph. -/
theorem GuideTree.Covers.mono {G G' : Fin n → Fin n → Bool} {g : GuideTree n}
    (h : g.Covers G) (sub : ∀ u ∈ g.names, ∀ v ∈ g.names, G' u v = true → G u v = true) :
    g.Covers G' := fun u hu v hv e => h u hu v hv (sub u hu v hv e)

/-- A guide tree on names inside `U` covering the edges of the graph induced on `U`
covers the edges of the whole graph between its names. -/
theorem GuideTree.Covers.induced {U : Area n} {g : GuideTree n} (inside : g.names ⊆ U)
    (h : g.Covers (induced G U)) : g.Covers G :=
  GuideTree.Covers.mono h fun _u hu _v hv e => induced_iff.mpr ⟨inside hu, inside hv, e⟩

/-- Every node is ordinary, with a bag of at most `5t+1` names, or an additional leaf
whose names off the bag of its parent are at most `p`. -/
def GuideTree.Sized (t p : ℕ) (parent : Area n) : GuideTree n → Prop
  | .tip bag => bag.card ≤ 5*t+1 ∨ (bag \ parent).card ≤ p
  | .fork bag l r => bag.card ≤ 5*t+1 ∧ l.Sized t p bag ∧ r.Sized t p bag

/-- An ordinary root does not depend on its parent. -/
theorem GuideTree.Sized.root {g : GuideTree n} (ord : g.bag.card ≤ 5*t+1)
    (h : g.Sized t p parent) : g.Sized t p parent' := by
  cases g with
  | tip bag => exact Or.inl ord
  | fork bag l r => exact ⟨ord, h.2.1, h.2.2⟩

/-- A usable guide tree: the root is ordinary, every edge of the graph between two
names of the guide tree lies in a bag, the occurrences of every name are linked, and
every node is ordinary or an additional leaf. -/
def GuideTree.Usable (G : Fin n → Fin n → Bool) (t p : ℕ) (g : GuideTree n) : Prop :=
  g.bag.card ≤ 5*t+1 ∧ g.Covers G ∧ g.Linked ∧ g.Sized t p g.bag

/-- The occurrences of every name of a usable guide tree are connected. -/
theorem GuideTree.Usable.connected {g : GuideTree n} (h : g.Usable G t p) : g.Connected :=
  g.linked_connected h.2.2.1

/-- Every name of a usable guide tree has a highest occurrence. -/
theorem GuideTree.Usable.highest {g : GuideTree n} (h : g.Usable G t p) {x : Fin n}
    (hx : x ∈ g.names) :
    ∃ p ν, g.at p = some ν ∧ x ∈ ν.bag ∧ ∀ q μ, g.at q = some μ → x ∈ μ.bag → p <+: q :=
  GuideTree.highest h.connected hx

end HasseJump.Frontier.Detour.Guide
