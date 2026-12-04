import Lean

namespace EGIdentification
universe u
variable {V : Type u}

/-- Internal-vertex path representation. Empty internal list means one
edge; hence length is the internal list length plus one. -/
def Walk (A : V → V → Prop) (x : V) : List V → V → Prop
  | [], y => A x y
  | z::zs, y => A x z ∧ Walk A z zs y

def Cycle (A : V → V → Prop) (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ x xs, Walk A x xs x ∧ (x::xs).Nodup ∧ xs.length+1=n

def RootedCycle (A : V → V → Prop) (x : V) (n : Nat) : Prop :=
  3 ≤ n ∧ ∃ xs, Walk A x xs x ∧ (x::xs).Nodup ∧ xs.length+1=n

theorem walk_splice (A : V → V → Prop) (x y z : V) (s t : List V) :
    Walk A x (s ++ y::t) z ↔ Walk A x s y ∧ Walk A y t z := by
  induction s generalizing x with
  | nil => rfl
  | cons b bs ih => simp [Walk,ih,and_assoc]

theorem rooted_rotate (A : V → V → Prop) (x y : V) (pre post : List V)
    (h : Walk A x (pre++y::post) x)
    (hn : (x::(pre++y::post)).Nodup) :
    Walk A y (post++x::pre) y ∧ (y::(post++x::pre)).Nodup := by
  have hp := (walk_splice A x y x pre post).mp h
  refine ⟨(walk_splice A y x y post pre).mpr ⟨hp.2,hp.1⟩,?_⟩
  have hh : (x::(pre++y::post)) = (x::pre)++(y::post) := rfl
  rw [hh] at hn
  exact (List.perm_append_comm).nodup hn

theorem walk_parity (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a ≠ color b)
    (x y : V) (xs : List V) (h : Walk A x xs y) :
    (xs.length+1)%2 = if color x = color y then 0 else 1 := by
  induction xs generalizing x with
  | nil =>
    have hne := hc x y h
    simp [hne]
  | cons a as ih =>
    have hne := hc x a h.1
    have hh := ih a h.2
    cases hx : color x <;> cases ha : color a <;> cases hy : color y <;>
      simp [hx,ha,hy] at hne hh ⊢ <;> omega

abbrev Old (p q : V) := {x : V // x ≠ p ∧ x ≠ q}
abbrev Quotient (p q : V) := Option (Old p q)

def QAdj (A : V → V → Prop) (p q : V) :
    Quotient p q → Quotient p q → Prop
  | none, none => False
  | none, some y => A p y.val ∨ A q y.val
  | some x, none => A x.val p ∨ A x.val q
  | some x, some y => A x.val y.val

/-- Label-free representation of the simple opposite-part quotient. -/
theorem qadj_symmetric (A : V → V → Prop) (p q : V)
    (h : ∀ a b, A a b → A b a) (x y : Quotient p q) :
    QAdj A p q x y → QAdj A p q y x := by
  cases x <;> cases y <;> simp only [QAdj]
  · exact id
  · intro h' ; exact h'.elim (fun hp => Or.inl (h _ _ hp)) (fun hq => Or.inr (h _ _ hq))
  · intro h' ; exact h'.elim (fun hp => Or.inl (h _ _ hp)) (fun hq => Or.inr (h _ _ hq))
  · exact h _ _

theorem qadj_irreflexive (A : V → V → Prop) (p q : V)
    (h : ∀ a, ¬A a a) (x : Quotient p q) : ¬QAdj A p q x x := by
  cases x with
  | none => exact id
  | some x => exact h x.val

theorem allOld {α : Type u} (l : List (Option α)) (h : none∉l) :
    ∃ xs : List α, l=xs.map some := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    cases x with
    | none => exact False.elim (h List.mem_cons_self)
    | some a =>
      obtain ⟨ys,hy⟩ := ih (fun hm => h (List.mem_cons_of_mem _ hm))
      exact ⟨a::ys,congrArg (some a :: ·) hy⟩

theorem nodup_map_inj {α β : Type u} (f : α → β) (hf : ∀ a b, f a=f b → a=b)
    (l : List α) (h : l.Nodup) : (l.map f).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact h.imp (fun hne he => hne (hf _ _ he))

theorem nodup_of_map_some {α : Type u} (l : List α) (h : (l.map some).Nodup) :
    l.Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at h
  exact h.imp (fun hne he => hne (congrArg some he))

theorem old_to_old (A : V → V → Prop) (p q : V) (x y : Old p q)
    (l : List (Old p q)) :
    Walk (QAdj A p q) (some x) (l.map some) (some y) →
      Walk A x.val (l.map Subtype.val) y.val := by
  induction l generalizing x with
  | nil => exact id
  | cons a as ih => intro h; exact ⟨h.1,ih a h.2⟩

theorem old_to_merged (A : V → V → Prop) (p q : V) (x : Old p q)
    (l : List (Old p q)) :
    Walk (QAdj A p q) (some x) (l.map some) none →
      ∃ y, (y=p ∨ y=q) ∧ Walk A x.val (l.map Subtype.val) y := by
  induction l generalizing x with
  | nil =>
    intro h
    rcases h with hp|hq
    · exact ⟨p,Or.inl rfl,hp⟩
    · exact ⟨q,Or.inr rfl,hq⟩
  | cons a as ih =>
    intro h
    obtain ⟨y,hy,hp⟩ := ih a h.2
    exact ⟨y,hy,⟨h.1,hp⟩⟩

theorem merged_to_merged_lift (A : V → V → Prop) (p q : V)
    (l : List (Old p q)) :
    Walk (QAdj A p q) none (l.map some) none →
      ∃ x y, (x=p ∨ x=q) ∧ (y=p ∨ y=q) ∧ Walk A x (l.map Subtype.val) y := by
  cases l with
  | nil => intro h; exact False.elim h
  | cons a as =>
    intro h
    obtain ⟨y,hy,hp⟩ := old_to_merged A p q a as h.2
    rcases h.1 with h₁|h₂
    · exact ⟨p,y,Or.inl rfl,hy,⟨h₁,hp⟩⟩
    · exact ⟨q,y,Or.inr rfl,hy,⟨h₂,hp⟩⟩

theorem old_nodup (p q : V) (l : List (Old p q)) (h : l.Nodup) :
    (l.map Subtype.val).Nodup :=
  nodup_map_inj _ (fun a b he => Subtype.ext he) l h

theorem terminal_not_old (p q x : V) (l : List (Old p q)) (hx : x=p ∨ x=q) :
    x ∉ l.map Subtype.val := by
  intro hm
  obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
  rcases hx with hp|hq
  · exact y.property.1 (he.trans hp)
  · exact y.property.2 (he.trans hq)

theorem lift_rooted_merged_even (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a ≠ color b) (p q : V)
    (hpq : color p ≠ color q) (n : Nat) (heven : n%2=0)
    (h : RootedCycle (QAdj A p q) none n) : Cycle A n := by
  obtain ⟨h₀,l,hw,hn,hl⟩ := h
  obtain ⟨xs,hs⟩ := allOld l (List.nodup_cons.mp hn).1
  subst l
  obtain ⟨x,y,hx,hy,hwalk⟩ := merged_to_merged_lift A p q xs hw
  have hlen : (xs.map Subtype.val).length+1=n := by
    simpa only [List.length_map] using hl
  have hpar := walk_parity A color hc x y _ hwalk
  rw [hlen,heven] at hpar
  have hsame : color x = color y := by
    by_cases hh : color x = color y
    · exact hh
    · simp [hh] at hpar
  have hxy : x=y := by
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact False.elim (hpq hsame)
    · exact False.elim (hpq hsame.symm)
    · rfl
  subst y
  obtain ⟨_,hn'⟩ := List.nodup_cons.mp hn
  refine ⟨h₀,x,xs.map Subtype.val,hwalk,List.nodup_cons.mpr ⟨?_,?_⟩,hlen⟩
  · exact terminal_not_old p q x xs hx
  · exact old_nodup p q xs (nodup_of_map_some xs hn')

theorem lift_rooted_old (A : V → V → Prop) (p q : V) (x : Old p q)
    (l : List (Old p q)) (h : Walk (QAdj A p q) (some x) (l.map some) (some x))
    (hn : (some x::l.map some).Nodup) {n : Nat} (hmin : 3≤n)
    (hlen : (l.map some).length+1=n) : Cycle A n := by
  have hn' : ((x::l).map some).Nodup := hn
  exact ⟨hmin,x.val,l.map Subtype.val,old_to_old A p q x x l h,
    old_nodup p q (x::l) (nodup_of_map_some _ hn'),by simpa using hlen⟩

/-- Every even simple cycle in the one-pair quotient is inherited at
exactly the same length. No finiteness or graph enumeration is used. -/
theorem even_cycle_lifts (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a ≠ color b) (p q : V)
    (hpq : color p ≠ color q) (n : Nat) (heven : n%2=0)
    (h : Cycle (QAdj A p q) n) : Cycle A n := by
  obtain ⟨hmin,x,l,hw,hn,hlen⟩ := h
  cases x with
  | none => exact lift_rooted_merged_even A color hc p q hpq n heven ⟨hmin,l,hw,hn,hlen⟩
  | some x =>
    by_cases hm : none ∈ l
    · obtain ⟨pre,post,hl⟩ := List.append_of_mem hm
      subst l
      have hh := rooted_rotate (QAdj A p q) (some x) none pre post hw hn
      have hl' : (post++some x::pre).length+1=n := by
        simp only [List.length_append,List.length_cons] at hlen ⊢
        omega
      exact lift_rooted_merged_even A color hc p q hpq n heven ⟨hmin,_,hh.1,hh.2,hl'⟩
    · obtain ⟨xs,hxs⟩ := allOld l hm
      subst l
      exact lift_rooted_old A p q x xs hw hn hmin hlen

#print axioms even_cycle_lifts
end EGIdentification


namespace EGIdentification
universe u
variable {V : Type u}

def TwoNeighbors (A : V → V → Prop) (x : V) : Prop :=
  ∃ a b, a≠b ∧ A x a ∧ A x b

def ThreeNeighbors (A : V → V → Prop) (x : V) : Prop :=
  ∃ a b c, a≠b ∧ a≠c ∧ b≠c ∧ A x a ∧ A x b ∧ A x c

def MinDegreeThree (A : V → V → Prop) : Prop := ∀ x, ThreeNeighbors A x

noncomputable def project (p q x : V) : Quotient p q := by
  classical
  exact if h : x=p ∨ x=q then none else
    some ⟨x,fun hp => h (Or.inl hp),fun hq => h (Or.inr hq)⟩

theorem project_terminal (p q x : V) (h : x=p ∨ x=q) : project p q x = none := by
  simp [project,h]

theorem project_old (p q x : V) (hx : x≠p ∧ x≠q) :
    project p q x = some ⟨x,hx⟩ := by
  have hn : ¬(x=p ∨ x=q) := fun h => h.elim hx.1 hx.2
  simp [project,hn]

theorem equal_color_of_two_neighbors (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a ≠ color b) (x a b : V)
    (ha : A x a) (hb : A x b) : color a = color b := by
  have h₁ := hc x a ha
  have h₂ := hc x b hb
  cases c₀ : color x <;> cases c₁ : color a <;> cases c₂ : color b <;>
    simp [c₀,c₁,c₂] at h₁ h₂ ⊢

theorem project_injective_on_neighbors (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a ≠ color b) (p q : V)
    (hpq : color p≠color q) (x a b : V) (ha : A x a) (hb : A x b) :
    project p q a = project p q b → a=b := by
  classical
  have hec := equal_color_of_two_neighbors A color hc x a b ha hb
  intro he
  by_cases h₁ : a=p ∨ a=q <;> by_cases h₂ : b=p ∨ b=q
  · rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · rfl
    · exact False.elim (hpq hec)
    · exact False.elim (hpq hec.symm)
    · rfl
  · have hb' : b≠p ∧ b≠q := ⟨fun hh => h₂ (Or.inl hh), fun hh => h₂ (Or.inr hh)⟩
    rw [project_terminal p q a h₁,project_old p q b hb'] at he
    contradiction
  · have ha' : a≠p ∧ a≠q := ⟨fun hh => h₁ (Or.inl hh), fun hh => h₁ (Or.inr hh)⟩
    rw [project_old p q a ha',project_terminal p q b h₂] at he
    contradiction
  · have ha' : a≠p ∧ a≠q := ⟨fun hh => h₁ (Or.inl hh), fun hh => h₁ (Or.inr hh)⟩
    have hb' : b≠p ∧ b≠q := ⟨fun hh => h₂ (Or.inl hh), fun hh => h₂ (Or.inr hh)⟩
    rw [project_old p q a ha',project_old p q b hb'] at he
    exact congrArg Subtype.val (Option.some.inj he)

theorem project_adj (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a≠color b) (p q : V)
    (hfree : ¬A p q) (hs : ∀ a b, A a b → A b a) (x y : V) (h : A x y) :
    QAdj A p q (project p q x) (project p q y) := by
  classical
  by_cases h₁ : x=p ∨ x=q <;> by_cases h₂ : y=p ∨ y=q
  · rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact False.elim (hc _ _ h rfl)
    · exact False.elim (hfree h)
    · exact False.elim (hfree (hs _ _ h))
    · exact False.elim (hc _ _ h rfl)
  · have hy' : y≠p ∧ y≠q := ⟨fun hh => h₂ (Or.inl hh), fun hh => h₂ (Or.inr hh)⟩
    rw [project_terminal p q x h₁,project_old p q y hy']
    rcases h₁ with hp|hq
    · exact Or.inl (hp ▸ h)
    · exact Or.inr (hq ▸ h)
  · have hx' : x≠p ∧ x≠q := ⟨fun hh => h₁ (Or.inl hh), fun hh => h₁ (Or.inr hh)⟩
    rw [project_old p q x hx',project_terminal p q y h₂]
    rcases h₂ with hp|hq
    · exact Or.inl (hp ▸ h)
    · exact Or.inr (hq ▸ h)
  · have hx' : x≠p ∧ x≠q := ⟨fun hh => h₁ (Or.inl hh), fun hh => h₁ (Or.inr hh)⟩
    have hy' : y≠p ∧ y≠q := ⟨fun hh => h₂ (Or.inl hh), fun hh => h₂ (Or.inr hh)⟩
    rw [project_old p q x hx',project_old p q y hy']
    exact h

theorem merged_min_degree (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a≠color b) (p q : V)
    (hpq : color p≠color q) (hfree : ¬A p q)
    (hs : ∀ a b, A a b → A b a)
    (hp : TwoNeighbors A p) (hq : TwoNeighbors A q) :
    ThreeNeighbors (QAdj A p q) none := by
  obtain ⟨a,b,hab,ha,hb⟩ := hp
  obtain ⟨c,d,hcd,hc',hd⟩ := hq
  have hpa : a≠p ∧ a≠q := ⟨fun he => hc p a ha (congrArg color he.symm),
    fun he => hfree (he ▸ ha)⟩
  have hpb : b≠p ∧ b≠q := ⟨fun he => hc p b hb (congrArg color he.symm),
    fun he => hfree (he ▸ hb)⟩
  have hpc : c≠p ∧ c≠q := ⟨fun he => hfree (hs q p (he ▸ hc')),
    fun he => hc q c hc' (congrArg color he.symm)⟩
  have hac : a≠c := by
    intro he
    subst c
    exact hpq (equal_color_of_two_neighbors A color hc a p q (hs _ _ ha) (hs _ _ hc'))
  have hbc : b≠c := by
    intro he
    subst c
    exact hpq (equal_color_of_two_neighbors A color hc b p q (hs _ _ hb) (hs _ _ hc'))
  refine ⟨some ⟨a,hpa⟩,some ⟨b,hpb⟩,some ⟨c,hpc⟩,?_,?_,?_,Or.inl ha,Or.inl hb,Or.inr hc'⟩
  · intro he; exact hab (congrArg Subtype.val (Option.some.inj he))
  · intro he; exact hac (congrArg Subtype.val (Option.some.inj he))
  · intro he; exact hbc (congrArg Subtype.val (Option.some.inj he))

/-- Two opposite nonadjacent degree-at-least-two terminals can be
identified in a bipartite graph with no loss of degree-three elsewhere. -/
theorem quotient_min_degree (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a≠color b) (p q : V)
    (hpq : color p≠color q) (hfree : ¬A p q)
    (hs : ∀ a b, A a b → A b a)
    (hp : TwoNeighbors A p) (hq : TwoNeighbors A q)
    (hold : ∀ x, x≠p → x≠q → ThreeNeighbors A x) :
    MinDegreeThree (QAdj A p q) := by
  intro x
  cases x with
  | none => exact merged_min_degree A color hc p q hpq hfree hs hp hq
  | some x =>
    obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc'⟩ := hold x.val x.property.1 x.property.2
    have hx : project p q x.val = some x := project_old p q x.val x.property
    have aa := project_adj A color hc p q hfree hs _ _ ha
    have ab := project_adj A color hc p q hfree hs _ _ hb
    have ac := project_adj A color hc p q hfree hs _ _ hc'
    rw [hx] at aa ab ac
    refine ⟨project p q a,project p q b,project p q c,?_,?_,?_,aa,ab,ac⟩
    · exact fun he => hab (project_injective_on_neighbors A color hc p q hpq _ _ _ ha hb he)
    · exact fun he => hac (project_injective_on_neighbors A color hc p q hpq _ _ _ ha hc' he)
    · exact fun he => hbc (project_injective_on_neighbors A color hc p q hpq _ _ _ hb hc' he)

#print axioms quotient_min_degree
end EGIdentification

