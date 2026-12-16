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


namespace EGIdentification
universe u
variable {V : Type u}

theorem nodup_attach_of_nodup (xs : List V) (h : xs.Nodup) : xs.attach.Nodup := by
  have he : (xs.attach.map (fun x => x.val)) = xs := by
    simpa using (List.attach_map_val (l := xs) (f := id))
  have hm : (xs.attach.map (fun x => x.val)).Nodup := he.symm ▸ h
  change List.Pairwise (fun a b => a≠b) (xs.attach.map (fun x => x.val)) at hm
  rw [List.pairwise_map] at hm
  exact hm.imp (fun hne hh => hne (congrArg Subtype.val hh))

/-- A duplicate-free exhaustive roster certifies that the quotient has
exactly one fewer vertex than the original graph. -/
theorem quotient_roster [DecidableEq V] (p q : V) (hpq : p≠q)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ ys : List (Quotient p q), ys.Nodup ∧ (∀ y, y∈ys) ∧ ys.length+1=xs.length := by
  let rem := (xs.erase p).erase q
  have hrem : ∀ x : V, x∈rem ↔ x≠p ∧ x≠q := by
    intro x
    unfold rem
    rw [(hn.erase p).mem_erase_iff,hn.mem_erase_iff]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hfull x⟩⟩
  let inner := fun x : {x // x∈rem} => some (⟨x.val,(hrem x.val).mp x.property⟩ : Old p q)
  let ys := none::rem.attach.map inner
  have hr : rem.Nodup := (hn.erase p).erase q
  have hqy : q∈xs.erase p := (List.mem_erase_of_ne (Ne.symm hpq)).mpr (hfull q)
  have he : rem.length = xs.length-1-1 := by
    unfold rem
    rw [List.length_erase_of_mem hqy,List.length_erase_of_mem (hfull p)]
  have hx : 0 < (xs.erase p).length := List.length_pos_of_mem hqy
  rw [List.length_erase_of_mem (hfull p)] at hx
  refine ⟨ys,?_,?_,?_⟩
  · apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨x,hm,he⟩ := List.mem_map.mp h
      contradiction
    · apply nodup_map_inj _ _ _ (nodup_attach_of_nodup rem hr)
      intro a b hab
      exact Subtype.ext (congrArg (fun x : Old p q => x.val) (Option.some.inj hab))
  · intro y
    cases y with
    | none => exact List.mem_cons_self
    | some x =>
      have hx' : x.val∈rem := (hrem _).mpr x.property
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨⟨x.val,hx'⟩,List.mem_attach _ _,rfl⟩
  · simp only [ys,List.length_cons,List.length_map,List.length_attach,he]
    omega

/-- Packaged graph-level reduction: a simple opposite-part identification
is strictly smaller and retains the minimum-degree and even-spectrum
guarantees simultaneously. -/
theorem opposite_part_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ a b, A a b → color a≠color b) (p q : V)
    (hpq : color p≠color q) (hfree : ¬A p q)
    (hs : ∀ a b, A a b → A b a)
    (hdp : TwoNeighbors A p) (hdq : TwoNeighbors A q)
    (hd : ∀ x, x≠p → x≠q → ThreeNeighbors A x)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    (∀ x y, QAdj A p q x y → QAdj A p q y x) ∧
    (∀ x, ¬QAdj A p q x x) ∧
    (∀ x, ThreeNeighbors (QAdj A p q) x) ∧
    (∃ ys : List (Quotient p q), ys.Nodup ∧ (∀ y, y∈ys) ∧ ys.length+1=xs.length) ∧
    ∀ n, n%2=0 → Cycle (QAdj A p q) n → Cycle A n := by
  refine ⟨qadj_symmetric A p q hs,qadj_irreflexive A p q (fun x h => hc x x h rfl),
    quotient_min_degree A color hc p q hpq hfree hs hdp hdq hd,?_,?_⟩
  · exact quotient_roster p q (fun he => hpq (congrArg color he)) xs hn hfull
  · exact fun n he h => even_cycle_lifts A color hc p q hpq n he h

#print axioms quotient_roster
#print axioms opposite_part_competitor
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

def Added (A : V → V → Prop) (p q x y : V) : Prop :=
  A x y ∨ (x=p ∧ y=q) ∨ (x=q ∧ y=p)

theorem added_symm (A : V → V → Prop) (p q : V)
    (hs : ∀ x y, A x y → A y x) :
    ∀ x y, Added A p q x y → Added A p q y x := by
  intro x y h
  rcases h with h|h|h
  · exact Or.inl (hs _ _ h)
  · exact Or.inr (Or.inr ⟨h.2,h.1⟩)
  · exact Or.inr (Or.inl ⟨h.2,h.1⟩)

theorem added_irrefl (A : V → V → Prop) (p q : V)
    (hi : ∀ x, ¬ A x x) (hpq : p ≠ q) : ∀ x, ¬ Added A p q x x := by
  intro x h
  rcases h with h|h|h
  · exact hi _ h
  · exact hpq (h.1.symm.trans h.2)
  · exact hpq (h.2.symm.trans h.1)

theorem walk_mono (A B : V → V → Prop)
    (h : ∀ x y, A x y → B x y) (x y : V) (l : List V) :
    Walk A x l y → Walk B x l y := by
  induction l generalizing x with
  | nil => exact h x y
  | cons a l ih => intro hw; exact ⟨h x a hw.1,ih a hw.2⟩

theorem walk_reverse (A : V → V → Prop)
    (h : ∀ x y, A x y → A y x) (x y : V) (l : List V) :
    Walk A x l y → Walk A y l.reverse x := by
  induction l generalizing x with
  | nil => exact h x y
  | cons a l ih =>
    intro hw
    rw [List.reverse_cons]
    exact (walk_splice A y a x l.reverse []).mpr ⟨ih a hw.2,h x a hw.1⟩

theorem added_walk_avoid (A : V → V → Prop) (p q x y : V) (l : List V)
    (hx : x ≠ p) (hy : y ≠ p) (hl : p ∉ l) :
    Walk (Added A p q) x l y → Walk A x l y := by
  induction l generalizing x with
  | nil =>
    intro h
    rcases h with h|h|h
    · exact h
    · exact False.elim (hx h.1)
    · exact False.elim (hy h.2)
  | cons a l ih =>
    intro h
    have ha : a ≠ p := fun he => hl (he ▸ List.mem_cons_self)
    refine ⟨?_,ih a ha (fun hm => hl (List.mem_cons_of_mem _ hm)) h.2⟩
    rcases h.1 with h'|h'|h'
    · exact h'
    · exact False.elim (hx h'.1)
    · exact False.elim (ha h'.2)

theorem added_rooted_pass (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y)
    (p q a b : V) (hsame : color p = color q) (middle : List V)
    (hn : (p::a::(middle++[b])).Nodup)
    (h : Walk (Added A p q) p (a::(middle++[b])) p)
    (he : (a::(middle++[b])).length.succ%2=0) :
    RootedCycle A p (a::(middle++[b])).length.succ := by
  have hu := List.nodup_cons.mp hn
  have hpa : a ≠ p := fun e => hu.1 (e ▸ List.mem_cons_self)
  have hpb : b ≠ p := fun e => hu.1 (List.mem_cons_of_mem _ (List.mem_append_right _ (e ▸ List.mem_cons_self)))
  have hab : a ≠ b := fun e => (List.nodup_cons.mp hu.2).1 (List.mem_append_right _ (e ▸ List.mem_cons_self))
  have hm : p ∉ middle := fun hh => hu.1 (List.mem_cons_of_mem _ (List.mem_append_left _ hh))
  have hsp := (walk_splice (Added A p q) a b p middle []).mp h.2
  have hw := added_walk_avoid A p q a b middle hpa hpb hm hsp.1
  have hfirst : A p a ∨ a=q := by
    rcases h.1 with hh|hh|hh
    · exact Or.inl hh
    · exact Or.inr hh.2
    · exact False.elim (hpa hh.2)
  have hlast : A b p ∨ b=q := by
    rcases hsp.2 with hh|hh|hh
    · exact Or.inl hh
    · exact False.elim (hpb hh.1)
    · exact Or.inr hh.1
  have hlen : ((a::(middle++[b])) : List V).length = middle.length+2 := by simp
  have hodd : (middle.length+2)%2=1 := by rw [hlen] at he; omega
  rcases hfirst with hf|hf <;> rcases hlast with hl|hl
  · refine ⟨by rw [hlen]; omega, a::(middle++[b]), ⟨hf,?_⟩,hn,rfl⟩
    exact (walk_splice A a b p middle []).mpr ⟨hw,hl⟩
  · have hw' : Walk A p (a::middle) b := ⟨hf,hw⟩
    have hp := walk_parity A color hc p b _ hw'
    rw [hl,hsame] at hp
    simp at hp
    omega
  · have hw' : Walk A a (middle++[b]) p := (walk_splice A a b p middle []).mpr ⟨hw,hl⟩
    have hp := walk_parity A color hc a p _ hw'
    rw [hf,hsame] at hp
    simp at hp
    omega
  · exact False.elim (hab (hf.trans hl.symm))
theorem added_rooted_even (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y)
    (p q : V) (hsame : color p = color q) (n : Nat) (heven : n%2=0) :
    RootedCycle (Added A p q) p n → Cycle A n := by
  rintro ⟨hmin,l,hw,hn,hlen⟩
  cases l with
  | nil => simp at hlen; omega
  | cons a tail =>
    cases heq : tail.reverse with
    | nil =>
      have ht : tail = [] := by simpa using congrArg List.reverse heq
      subst tail
      simp at hlen
      omega
    | cons b revMiddle =>
      have ht : tail = revMiddle.reverse ++ [b] := by simpa using congrArg List.reverse heq
      subst tail
      have he : (a::(revMiddle.reverse++[b])).length.succ%2=0 := by
        change ((a::(revMiddle.reverse++[b])).length+1)%2=0
        rwa [hlen]
      have hr := added_rooted_pass A color hc p q a b hsame revMiddle.reverse hn hw he
      rw [show (a::(revMiddle.reverse++[b])).length.succ = n from hlen] at hr
      exact ⟨hr.1,p,hr.2⟩

/-- Adding a same-color edge preserves the full even simple-cycle spectrum. -/
theorem added_even_iff (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y)
    (p q : V) (hsame : color p = color q) (n : Nat) (heven : n%2=0) :
    Cycle (Added A p q) n ↔ Cycle A n := by
  constructor
  · rintro ⟨hmin,x,l,hw,hn,hlen⟩
    by_cases hx : x=p
    · subst x
      exact added_rooted_even A color hc p q hsame n heven ⟨hmin,l,hw,hn,hlen⟩
    · by_cases hp : p∈l
      · obtain ⟨pre,post,hh⟩ := List.append_of_mem hp
        subst l
        have hrot := rooted_rotate (Added A p q) x p pre post hw hn
        have hl : (post++x::pre).length+1=n := by
          simp only [List.length_append,List.length_cons] at hlen ⊢
          omega
        exact added_rooted_even A color hc p q hsame n heven ⟨hmin,_,hrot.1,hrot.2,hl⟩
      · exact ⟨hmin,x,l,added_walk_avoid A p q x x l hx hx hp hw,hn,hlen⟩
  · rintro ⟨hmin,x,l,hw,hn,hlen⟩
    exact ⟨hmin,x,l,walk_mono A (Added A p q) (fun _ _ h => Or.inl h) x x l hw,hn,hlen⟩

#print axioms added_even_iff
theorem threeNeighbors_mono (A B : V → V → Prop)
    (h : ∀ x y, A x y → B x y) (x : V) :
    ThreeNeighbors A x → ThreeNeighbors B x := by
  rintro ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩
  exact ⟨a,b,c,hab,hac,hbc,h x a ha,h x b hb,h x c hc⟩

theorem added_terminal (A : V → V → Prop) (p q : V)
    (hq : ¬ A p q) (h : TwoNeighbors A p) :
    ThreeNeighbors (Added A p q) p := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  refine ⟨a,b,q,hab,?_,?_,Or.inl ha,Or.inl hb,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  · exact fun he => hq (he ▸ ha)
  · exact fun he => hq (he ▸ hb)

theorem added_comm (A : V → V → Prop) (p q x y : V) :
    Added A p q x y ↔ Added A q p x y := by
  unfold Added
  rw [or_comm (a := x=p ∧ y=q)]

/-- Same-part completion of two deficient vertices, leaving vertex order
unchanged and preserving precisely the even cycle lengths. -/
theorem same_part_competitor (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (p q : V)
    (hne : p ≠ q) (hsame : color p = color q)
    (hs : ∀ x y, A x y → A y x)
    (hp : TwoNeighbors A p) (hq : TwoNeighbors A q)
    (hold : ∀ x, x ≠ p → x ≠ q → ThreeNeighbors A x) :
    (∀ x y, Added A p q x y → Added A p q y x) ∧
    (∀ x, ¬ Added A p q x x) ∧
    MinDegreeThree (Added A p q) ∧
    ∀ n, n%2=0 → (Cycle (Added A p q) n ↔ Cycle A n) := by
  refine ⟨added_symm A p q hs,added_irrefl A p q (fun x h => hc x x h rfl) hne,?_,
    fun n he => added_even_iff A color hc p q hsame n he⟩
  intro x
  by_cases hxp : x=p
  · subst x
    exact added_terminal A p q (fun h => hc p q h hsame) hp
  · by_cases hxq : x=q
    · subst x
      exact threeNeighbors_mono _ _ (fun a b h => (added_comm A q p a b).mp h) _
        (added_terminal A q p (fun h => hc q p h hsame.symm) hq)
    · exact threeNeighbors_mono _ _ (fun _ _ h => Or.inl h) _ (hold x hxp hxq)

/-- Combined nonadjacent case: the same-color addition or opposite-color
identification gives a simple graph of no larger order and no new even lengths. -/
theorem nonadjacent_two_defects_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (p q : V)
    (hne : p ≠ q) (hfree : ¬A p q) (hs : ∀ x y, A x y → A y x)
    (hp : TwoNeighbors A p) (hq : TwoNeighbors A q)
    (hold : ∀ x, x ≠ p → x ≠ q → ThreeNeighbors A x)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ (W : Type u) (B : W → W → Prop) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ ys.length≤xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧ MinDegreeThree B ∧
      ∀ n, n%2=0 → Cycle B n → Cycle A n := by
  by_cases hb : color p = color q
  · obtain ⟨hs',hi,hm,he⟩ := same_part_competitor A color hc p q hne hb hs hp hq hold
    exact ⟨V,Added A p q,xs,hn,hfull,Nat.le_refl _,hs',hi,hm,fun n h => (he n h).mp⟩
  · obtain ⟨hs',hi,hm,⟨ys,hy,hy',hle⟩,he⟩ :=
      opposite_part_competitor A color hc p q hb hfree hs hp hq hold xs hn hfull
    exact ⟨Quotient p q,QAdj A p q,ys,hy,hy',by omega,hs',hi,hm,he⟩

#print axioms same_part_competitor
#print axioms nonadjacent_two_defects_competitor
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

def ExactlyTwo (A : V → V → Prop) (x : V) : Prop :=
  ∃ a b, a≠b ∧ A x a ∧ A x b ∧ ∀ z, A x z → z=a ∨ z=b

theorem ExactlyTwo.lower {A : V → V → Prop} {x : V} (h : ExactlyTwo A x) :
    TwoNeighbors A x := by
  obtain ⟨a,b,hab,ha,hb,_⟩ := h
  exact ⟨a,b,hab,ha,hb⟩

theorem ExactlyTwo.other {A : V → V → Prop} {x y : V} (h : ExactlyTwo A x)
    (hy : A x y) : ∃ a, a≠y ∧ A x a ∧ ∀ z, A x z → z=y ∨ z=a := by
  obtain ⟨a,b,hab,ha,hb,hd⟩ := h
  rcases hd y hy with rfl|rfl
  · exact ⟨b,hab.symm,hb,hd⟩
  · exact ⟨a,hab,ha,fun z hz => (hd z hz).symm⟩

def RAdj (A : V → V → Prop) (p q : V) (x y : Old p q) : Prop :=
  A x.val y.val

theorem restricted_walk_lifts (A : V → V → Prop) (p q : V) (x y : Old p q)
    (l : List (Old p q)) (h : Walk (RAdj A p q) x l y) :
    Walk A x.val (l.map Subtype.val) y.val := by
  induction l generalizing x with
  | nil => exact h
  | cons a t ih => exact ⟨h.1,ih a h.2⟩

theorem restricted_cycle_lifts (A : V → V → Prop) (p q : V) (n : Nat)
    (h : Cycle (RAdj A p q) n) : Cycle A n := by
  obtain ⟨hn,x,l,hw,hd,hlen⟩ := h
  exact ⟨hn,x.val,l.map Subtype.val,restricted_walk_lifts A p q x x l hw,
    old_nodup p q (x::l) hd,by simpa using hlen⟩

theorem restrict_three (A : V → V → Prop) (p q : V) (x : Old p q)
    (h : ThreeNeighbors A x.val) (hf : ∀ z, A x.val z → z≠p ∧ z≠q) :
    ThreeNeighbors (RAdj A p q) x := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  exact ⟨⟨a,hf a ha⟩,⟨b,hf b hb⟩,⟨c,hf c hc⟩,
    fun e => hab (congrArg Subtype.val e),fun e => hac (congrArg Subtype.val e),
    fun e => hbc (congrArg Subtype.val e),ha,hb,hc⟩

theorem restrict_two (A : V → V → Prop) (p q : V) (x : Old p q)
    (h : TwoNeighbors A x.val)
    (hf : ∀ z, A x.val z → z≠p ∧ z≠q) :
    TwoNeighbors (RAdj A p q) x := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  exact ⟨⟨a,hf a ha⟩,⟨b,hf b hb⟩,fun e => hab (congrArg Subtype.val e),ha,hb⟩

theorem three_avoid_one (A : V → V → Prop) (x p : V) (h : ThreeNeighbors A x) :
    TwoNeighbors (fun a b => A a b ∧ b≠p) x := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  by_cases h₁ : a=p
  · exact ⟨b,c,hbc,⟨hb,fun e => hab (h₁.trans e.symm)⟩,⟨hc,fun e => hac (h₁.trans e.symm)⟩⟩
  · by_cases h₂ : b=p
    · exact ⟨a,c,hac,⟨ha,h₁⟩,⟨hc,fun e => hbc (h₂.trans e.symm)⟩⟩
    · exact ⟨a,b,hab,⟨ha,h₁⟩,⟨hb,h₂⟩⟩

theorem restrict_three_avoid_one (A : V → V → Prop) (p q : V) (x : Old p q)
    (h : ThreeNeighbors A x.val) (hq : ¬ A x.val q) :
    TwoNeighbors (RAdj A p q) x := by
  obtain ⟨a,b,hab,⟨ha,hap⟩,⟨hb,hbp⟩⟩ := three_avoid_one A x.val p h
  exact ⟨⟨a,hap,fun e => hq (e ▸ ha)⟩,⟨b,hbp,fun e => hq (e ▸ hb)⟩,
    fun e => hab (congrArg Subtype.val e),ha,hb⟩

theorem restricted_roster [DecidableEq V] (p q : V) (hpq : p≠q)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ ys : List (Old p q), ys.Nodup ∧ (∀ y, y∈ys) ∧ ys.length+2=xs.length := by
  obtain ⟨ls,hl,hall,hlen⟩ := quotient_roster p q hpq xs hn hfull
  obtain ⟨pre,post,hEq⟩ := List.append_of_mem (hall none)
  subst ls
  have hPerm : (pre++none::post).Perm (none::(post++pre)) := List.perm_append_comm
  have hn' := List.nodup_cons.mp (hPerm.nodup hl)
  obtain ⟨ys,he⟩ := allOld (post++pre) hn'.1
  refine ⟨ys,nodup_of_map_some ys (he ▸ hn'.2),?_,?_⟩
  · intro y
    have hm := hPerm.mem_iff.mp (hall (some y))
    simp only [List.mem_cons,Option.some_ne_none,false_or] at hm
    rw [he] at hm
    obtain ⟨z,hz,hez⟩ := List.mem_map.mp hm
    exact (Option.some.inj hez) ▸ hz
  · have h := congrArg List.length he
    simp only [List.length_append,List.length_map] at h
    simp only [List.length_append,List.length_cons] at hlen
    omega

theorem bool_opposite_transfer (a b p q : Bool) (hpq : p≠q)
    (hpa : p≠a) (hqb : q≠b) : a≠b := by
  cases a <;> cases b <;> cases p <;> cases q <;> simp_all

/-- Delete the adjacent degree-two terminals and identify their surviving
neighbors. The absence of a 4-cycle prevents an edge between the latter
two vertices, so the nonadjacent quotient applies. -/
theorem adjacent_two_defects_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (p q : V)
    (hpq : A p q) (hfour : ¬ Cycle A 4) (hs : ∀ x y, A x y → A y x)
    (hp : ExactlyTwo A p) (hq : ExactlyTwo A q)
    (hold : ∀ x, x ≠ p → x ≠ q → ThreeNeighbors A x)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ (W : Type u) (B : W → W → Prop) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ ys.length+3=xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧ MinDegreeThree B ∧
      ∀ n, n%2=0 → Cycle B n → Cycle A n := by
  obtain ⟨a,haq,hpa,hp'⟩ := hp.other hpq
  obtain ⟨b,hbp,hqb,hq'⟩ := hq.other (hs p q hpq)
  have hpq' : p≠q := fun e => hc p q hpq (congrArg color e)
  have hap : a≠p := fun e => hc p a hpa (congrArg color e.symm)
  have hbq : b≠q := fun e => hc q b hqb (congrArg color e.symm)
  have hcolab := bool_opposite_transfer (color a) (color b) (color p) (color q)
    (hc _ _ hpq) (hc _ _ hpa) (hc _ _ hqb)
  have hab : a≠b := fun e => hcolab (congrArg color e)
  have hnot : ¬ A a b := by
    intro hab'
    apply hfour
    refine ⟨by decide,p,[q,b,a],⟨hpq,hqb,hs a b hab',hs p a hpa⟩,?_,rfl⟩
    simp [hpq', hbp.symm, hap.symm, hbq.symm, haq.symm, hab.symm]
  let a' : Old p q := ⟨a,hap,haq⟩
  let b' : Old p q := ⟨b,hbp,hbq⟩
  have hsym (x y : Old p q) : RAdj A p q x y → RAdj A p q y x := hs _ _
  have hrc (x y : Old p q) : RAdj A p q x y → color x.val ≠ color y.val := hc _ _
  have hda : TwoNeighbors (RAdj A p q) a' :=
    restrict_three_avoid_one A p q a' (hold a hap haq) (by
      intro e
      exact (hq' a (hs a q e)).elim hap hab)
  have hdb : TwoNeighbors (RAdj A p q) b' := by
    have hv : TwoNeighbors (RAdj A q p) (⟨b,hbq,hbp⟩ : Old q p) :=
      restrict_three_avoid_one A q p _ (hold b hbp hbq) (by
        intro e
        exact (hp' b (hs b p e)).elim hbq hab.symm)
    obtain ⟨c,d,hcd,hc',hd'⟩ := hv
    exact ⟨⟨c.val,c.property.2,c.property.1⟩,⟨d.val,d.property.2,d.property.1⟩,
      fun e => hcd (Subtype.ext (congrArg (fun x : Old p q => x.val) e)),hc',hd'⟩
  have hrest (x : Old p q) (hx : x≠a') (hy : x≠b') :
      ThreeNeighbors (RAdj A p q) x := by
    apply restrict_three A p q x (hold x.val x.property.1 x.property.2)
    intro z hz
    constructor
    · intro e
      have hpa' := hp' x.val (hs x.val p (e ▸ hz))
      exact hpa'.elim x.property.2 (fun h => hx (Subtype.ext h))
    · intro e
      have hqb' := hq' x.val (hs x.val q (e ▸ hz))
      exact hqb'.elim x.property.1 (fun h => hy (Subtype.ext h))
  obtain ⟨mid,hmid,hmid',hmidlen⟩ := restricted_roster p q hpq' xs hn hfull
  obtain ⟨hs',hi,hm,⟨ys,hy,hy',hlen⟩,he⟩ :=
    opposite_part_competitor (RAdj A p q) (fun x => color x.val) hrc a' b'
       hcolab hnot hsym hda hdb hrest mid hmid hmid'
  exact ⟨Quotient a' b',QAdj (RAdj A p q) a' b',ys,hy,hy',by omega,hs',hi,hm,
    fun n hn' h => restricted_cycle_lifts A p q n (he n hn' h)⟩

/-- Complete exactly-two-deficiency reduction (no degree-one input).
The adjacent case uses C4-freeness and saves three vertices; the
nonadjacent case was already verified without a C4 hypothesis. -/
theorem two_defects_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (p q : V)
    (hne : p≠q) (hfour : ¬ Cycle A 4) (hs : ∀ x y, A x y → A y x)
    (hp : ExactlyTwo A p) (hq : ExactlyTwo A q)
    (hold : ∀ x, x ≠ p → x ≠ q → ThreeNeighbors A x)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ (W : Type u) (B : W → W → Prop) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ ys.length≤xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧ MinDegreeThree B ∧
      ∀ n, n%2=0 → Cycle B n → Cycle A n := by
  by_cases h : A p q
  · obtain ⟨W,B,ys,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ :=
      adjacent_two_defects_competitor A color hc p q h hfour hs hp hq hold xs hn hfull
    exact ⟨W,B,ys,h₁,h₂,by omega,h₄,h₅,h₆,h₇⟩
  · exact nonadjacent_two_defects_competitor A color hc p q hne h hs hp.lower hq.lower hold xs hn hfull

#print axioms adjacent_two_defects_competitor
#print axioms two_defects_competitor
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

theorem three_to_two {A : V → V → Prop} {x : V} (h : ThreeNeighbors A x) :
    TwoNeighbors A x := by
  obtain ⟨a,b,_,hab,_,_,ha,hb,_⟩ := h
  exact ⟨a,b,hab,ha,hb⟩

theorem exactlyTwo_of_deficient {A : V → V → Prop} {x : V}
    (h : TwoNeighbors A x) (hnot : ¬ ThreeNeighbors A x) :
    ExactlyTwo A x := by
  obtain ⟨a,b,hab,ha,hb⟩ := h
  refine ⟨a,b,hab,ha,hb,?_⟩
  intro z hz
  by_cases hza : z=a
  · exact Or.inl hza
  · by_cases hzb : z=b
    · exact Or.inr hzb
    · exact False.elim (hnot ⟨a,b,z,hab,(fun e => hza e.symm),(fun e => hzb e.symm),ha,hb,hz⟩)

/-- Repair one deficient vertex by adding an edge to a same-color mate
found at distance two. The other endpoint already has degree at least three. -/
theorem one_defect_competitor (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (p : V)
    (hs : ∀ x y, A x y → A y x) (hp : TwoNeighbors A p)
    (hold : ∀ x, x ≠ p → ThreeNeighbors A x) :
    ∃ q, q≠p ∧ color p=color q ∧
    (∀ x y, Added A p q x y → Added A p q y x) ∧
    (∀ x, ¬ Added A p q x x) ∧ MinDegreeThree (Added A p q) ∧
    ∀ n, n%2=0 → (Cycle (Added A p q) n ↔ Cycle A n) := by
  have hsave := hp
  obtain ⟨a,_,_,ha,_⟩ := hp
  have hap : a≠p := fun e => hc p a ha (congrArg color e.symm)
  obtain ⟨c,d,_,hcd,_,_,hac,had,_⟩ := hold a hap
  have hq : ∃ q, q≠p ∧ A a q := by
    by_cases hcp : c=p
    · exact ⟨d,fun e => hcd (hcp.trans e.symm),had⟩
    · exact ⟨c,hcp,hac⟩
  obtain ⟨q,hqp,haq⟩ := hq
  have hcol := equal_color_of_two_neighbors A color hc a p q (hs p a ha) haq
  exact ⟨q,hqp,hcol,same_part_competitor A color hc p q hqp.symm hcol hs hsave
    (three_to_two (hold q hqp)) (fun x hx _ => hold x hx)⟩

/-- Three distinct deficient vertices do not exist. -/
def AtMostTwoDeficient (A : V → V → Prop) : Prop :=
  ∀ a b c, ¬ ThreeNeighbors A a → ¬ ThreeNeighbors A b → ¬ ThreeNeighbors A c →
    a=b ∨ a=c ∨ b=c

/-- All cases of the finite minimum-degree-two core: zero, one, or two
deficient vertices in a simple C4-free bipartite graph. -/
theorem at_most_two_deficient_core_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (hfour : ¬ Cycle A 4)
    (hs : ∀ x y, A x y → A y x) (hmin : ∀ x, TwoNeighbors A x)
    (hcount : AtMostTwoDeficient A)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ (W : Type u) (B : W → W → Prop) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ ys.length≤xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧ MinDegreeThree B ∧
      ∀ n, n%2=0 → Cycle B n → Cycle A n := by
  classical
  by_cases hex : ∃ p, ¬ ThreeNeighbors A p
  · obtain ⟨p,hp⟩ := hex
    by_cases hex' : ∃ q, q≠p ∧ ¬ ThreeNeighbors A q
    · obtain ⟨q,hqp,hq⟩ := hex'
      apply two_defects_competitor A color hc p q hqp.symm hfour hs
        (exactlyTwo_of_deficient (hmin p) hp) (exactlyTwo_of_deficient (hmin q) hq) ?_
        xs hn hfull
      intro x hx hy
      apply Classical.byContradiction
      intro hbad
      rcases hcount p q x hp hq hbad with h|h|h
      · exact hqp h.symm
      · exact hx h.symm
      · exact hy h.symm
    · have hold : ∀ x, x≠p → ThreeNeighbors A x := by
        intro x hx
        apply Classical.byContradiction
        intro hbad
        exact hex' ⟨x,hx,hbad⟩
      obtain ⟨q,_,_,hs',hi,hm,he⟩ := one_defect_competitor A color hc p hs (hmin p) hold
      exact ⟨V,Added A p q,xs,hn,hfull,Nat.le_refl _,hs',hi,hm,fun n h => (he n h).mp⟩
  · have hm : MinDegreeThree A := by
      intro x
      apply Classical.byContradiction
      intro hbad
      exact hex ⟨x,hbad⟩
    exact ⟨V,A,xs,hn,hfull,Nat.le_refl _,hs,fun x h => hc x x h rfl,hm,fun _ _ h => h⟩

#print axioms one_defect_competitor
#print axioms at_most_two_deficient_core_competitor
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

theorem single_restricted_roster [DecidableEq V] (p : V)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) :
    ∃ ys : List (Old p p), ys.Nodup ∧ (∀ y, y∈ys) ∧ ys.length+1=xs.length := by
  let rem := xs.erase p
  have hrem (x : V) : x∈rem ↔ x≠p := by
    simp [rem,hn.mem_erase_iff,hfull]
  let cast := fun x : {x // x∈rem} =>
    (⟨x.val,(hrem x.val).mp x.property,(hrem x.val).mp x.property⟩ : Old p p)
  refine ⟨rem.attach.map cast,?_,?_,?_⟩
  · apply nodup_map_inj _ _ _ (nodup_attach_of_nodup rem (hn.erase p))
    intro x y h
    exact Subtype.ext (congrArg (fun z : Old p p => z.val) h)
  · intro x
    have hx := (hrem x.val).mpr x.property.1
    exact List.mem_map.mpr ⟨⟨x.val,hx⟩,List.mem_attach _ _,rfl⟩
  · simp only [List.length_map,List.length_attach,rem,List.length_erase_of_mem (hfull p)]
    have := List.length_pos_of_mem (hfull p)
    omega

theorem deficiency_preserved_by_pruning (A : V → V → Prop) (p : V)
    (hs : ∀ x y, A x y → A y x) (hp : ¬ TwoNeighbors A p) (hd : AtMostTwoDeficient A) :
    AtMostTwoDeficient (RAdj A p p) := by
  intro a b c ha hb hc
  have hpd : ¬ ThreeNeighbors A p := fun h => hp (three_to_two h)
  have new_adj (x : Old p p) (hx : ¬ ThreeNeighbors (RAdj A p p) x)
      (h : ThreeNeighbors A x.val) : A p x.val := by
    apply Classical.byContradiction
    intro hnot
    apply hx
    apply restrict_three A p p x h
    intro z hz
    have hn : z≠p := fun hz' => hnot (hs _ _ (hz' ▸ hz))
    exact ⟨hn,hn⟩
  have one_new (x y : Old p p) (hx : ¬ ThreeNeighbors (RAdj A p p) x)
      (hy : ¬ ThreeNeighbors (RAdj A p p) y) (hne : x.val≠y.val)
      (hx' : ThreeNeighbors A x.val) : ¬ ThreeNeighbors A y.val := by
    intro hy'
    exact hp ⟨x.val,y.val,hne,new_adj x hx hx',new_adj y hy hy'⟩
  apply Classical.byContradiction
  intro hbad
  have hab : a.val≠b.val := fun h => hbad (Or.inl (Subtype.ext h))
  have hac : a.val≠c.val := fun h => hbad (Or.inr (Or.inl (Subtype.ext h)))
  have hbc : b.val≠c.val := fun h => hbad (Or.inr (Or.inr (Subtype.ext h)))
  by_cases ha' : ThreeNeighbors A a.val
  · have hb' := one_new a b ha hb hab ha'
    have hc' := one_new a c ha hc hac ha'
    exact (hd p b.val c.val hpd hb' hc').elim (Ne.symm b.property.1)
      (fun h => h.elim c.property.1.symm hbc)
  · by_cases hb' : ThreeNeighbors A b.val
    · have hc' := one_new b c hb hc hbc hb'
      exact (hd p a.val c.val hpd ha' hc').elim a.property.1.symm
        (fun h => h.elim c.property.1.symm hac)
    · exact (hd p a.val b.val hpd ha' hb').elim a.property.1.symm
        (fun h => h.elim b.property.1.symm hab)

theorem roster_three_impossible (A : V → V → Prop) (hi : ∀ x, ¬A x x)
    (hd : AtMostTwoDeficient A) (xs : List V) (hn : xs.Nodup)
    (hfull : ∀ x, x∈xs) : xs.length≠3 := by
  intro hlen
  cases xs with
  | nil => simp at hlen
  | cons a xs => cases xs with
    | nil => simp at hlen
    | cons b xs => cases xs with
      | nil => simp at hlen
      | cons c xs =>
        have hx : xs=[] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at hlen
          omega
        subst xs
        have hlabels (x : V) : x=a ∨ x=b ∨ x=c := by
          simpa using hfull x
        have deficient (x : V) : ¬ ThreeNeighbors A x := by
          rintro ⟨y,z,w,hyz,hyw,hzw,hy,hz,hw⟩
          have xy : y ≠ x := fun e => hi x (e ▸ hy)
          have xz : z ≠ x := fun e => hi x (e ▸ hz)
          have xw : w ≠ x := fun e => hi x (e ▸ hw)
          have ha := hlabels x
          have hb := hlabels y
          have hc := hlabels z
          have hwd := hlabels w
          grind
        have hab : a≠b := fun h => (List.nodup_cons.mp hn).1 (h ▸ List.mem_cons_self)
        have hac : a≠c := fun h => (List.nodup_cons.mp hn).1
           (List.mem_cons_of_mem _ (h ▸ List.mem_cons_self))
        have hbc : b≠c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
           (h ▸ List.mem_cons_self)
        exact (hd a b c (deficient a) (deficient b) (deficient c)).elim hab
          (fun h => h.elim hac hbc)

/-- Iterative deletion of isolated and degree-one vertices. The
deletion cannot introduce two new deficient vertices, and no valid
intermediate roster can have exactly three vertices. -/
theorem prune_to_min_degree_two [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x≠color y) (hs : ∀ x y, A x y → A y x)
    (hd : AtMostTwoDeficient A)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) (hsize : 3≤xs.length) :
    ∃ (W : Type u) (B : W → W → Prop) (c : W → Bool) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ 4≤ys.length ∧ ys.length≤xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x y, B x y → c x≠c y) ∧
      (∀ x, TwoNeighbors B x) ∧ AtMostTwoDeficient B ∧
      ∀ n, Cycle B n → Cycle A n := by
  classical
  have H : ∀ k : Nat, ∀ (X : Type u) [DecidableEq X]
      (D : X → X → Prop) (col : X → Bool)
      (_ : ∀ x y, D x y → col x≠col y) (_ : ∀ x y, D x y → D y x)
      (_ : AtMostTwoDeficient D) (ls : List X) (_ : ls.Nodup)
      (_ : ∀ x, x∈ls) (_ : 3≤ls.length) (_ : ls.length≤k),
      ∃ (Y : Type u) (E : Y → Y → Prop) (cc : Y → Bool) (rs : List Y),
        rs.Nodup ∧ (∀ x, x∈rs) ∧ 4≤rs.length ∧ rs.length≤ls.length ∧
        (∀ x y, E x y → E y x) ∧ (∀ x y, E x y → cc x≠cc y) ∧
        (∀ x, TwoNeighbors E x) ∧ AtMostTwoDeficient E ∧
        ∀ n, Cycle E n → Cycle D n := by
    intro k
    induction k with
    | zero =>
      intro X _ D col hc' hs' hd' ls hls hfull' hsiz hbound
      omega
    | succ k ih =>
      intro X _ D col hc' hs' hd' ls hls hfull' hsiz hbound
      have hne := roster_three_impossible D (fun x h => hc' x x h rfl) hd' ls hls hfull'
      by_cases hm : ∀ x, TwoNeighbors D x
      · exact ⟨X,D,col,ls,hls,hfull',by omega,Nat.le_refl _,hs',hc',hm,hd',fun _ h => h⟩
      · have hex : ∃ p, ¬ TwoNeighbors D p := by
          apply Classical.byContradiction
          intro hnone
          apply hm
          intro x
          apply Classical.byContradiction
          exact fun h => hnone ⟨x,h⟩
        obtain ⟨p,hp⟩ := hex
        obtain ⟨rs,hrs,hrs',hrel⟩ := single_restricted_roster p ls hls hfull'
        obtain ⟨Y,E,cc,out,ho,hof,ho₄,hol,hos,hoc,hom,hod,he⟩ :=
          ih (Old p p) (RAdj D p p) (fun x => col x.val)
            (fun _ _ h => hc' _ _ h) (fun _ _ h => hs' _ _ h)
            (deficiency_preserved_by_pruning D p hs' hp hd') rs hrs hrs' (by omega) (by omega)
        exact ⟨Y,E,cc,out,ho,hof,ho₄,by omega,hos,hoc,hom,hod,
          fun n h => restricted_cycle_lifts D p p n (he n h)⟩
  exact H xs.length V A color hc hs hd xs hn hfull hsize (Nat.le_refl _)

theorem at_most_two_deficient_nonempty_core_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x ≠ color y) (hfour : ¬ Cycle A 4)
    (hs : ∀ x y, A x y → A y x) (hmin : ∀ x, TwoNeighbors A x)
    (hcount : AtMostTwoDeficient A)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) (hsize : 4≤xs.length) :
    ∃ (W : Type u) (B : W → W → Prop) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ 0<ys.length ∧ ys.length≤xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧ MinDegreeThree B ∧
      ∀ n, n%2=0 → Cycle B n → Cycle A n := by
  classical
  by_cases hex : ∃ p, ¬ ThreeNeighbors A p
  · obtain ⟨p,hp⟩ := hex
    by_cases hex' : ∃ q, q≠p ∧ ¬ ThreeNeighbors A q
    · obtain ⟨q,hqp,hq⟩ := hex'
      have hol : ∀ x, x≠p → x≠q → ThreeNeighbors A x := by
        intro x hx hy
        apply Classical.byContradiction
        intro hbad
        exact (hcount p q x hp hq hbad).elim (fun e => hqp e.symm)
          (fun h => h.elim (fun e => hx e.symm) (fun e => hy e.symm))
      by_cases hadj : A p q
      · obtain ⟨Y,B,ys,hy,hf,hlen,hs',hi,hm,he⟩ :=
          adjacent_two_defects_competitor A color hc p q hadj hfour hs
            (exactlyTwo_of_deficient (hmin p) hp) (exactlyTwo_of_deficient (hmin q) hq) hol xs hn hfull
        exact ⟨Y,B,ys,hy,hf,by omega,by omega,hs',hi,hm,he⟩
      · by_cases hcolor : color p=color q
        · obtain ⟨hs',hi,hm,he⟩ :=
            same_part_competitor A color hc p q hqp.symm hcolor hs (hmin p) (hmin q) hol
          exact ⟨V,Added A p q,xs,hn,hfull,by omega,Nat.le_refl _,hs',hi,hm,
            fun n h => (he n h).mp⟩
        · obtain ⟨hs',hi,hm,⟨ys,hy,hf,hlen⟩,he⟩ :=
            opposite_part_competitor A color hc p q hcolor hadj hs (hmin p) (hmin q) hol xs hn hfull
          exact ⟨Quotient p q,QAdj A p q,ys,hy,hf,by omega,by omega,hs',hi,hm,he⟩
    · have hold : ∀ x, x≠p → ThreeNeighbors A x := by
        intro x hx
        apply Classical.byContradiction
        intro hbad
        exact hex' ⟨x,hx,hbad⟩
      obtain ⟨q,_,_,hs',hi,hm,he⟩ := one_defect_competitor A color hc p hs (hmin p) hold
      exact ⟨V,Added A p q,xs,hn,hfull,by omega,Nat.le_refl _,hs',hi,hm,fun n h => (he n h).mp⟩
  · have hm : MinDegreeThree A := by
      intro x
      apply Classical.byContradiction
      intro hbad
      exact hex ⟨x,hbad⟩
    exact ⟨V,A,xs,hn,hfull,by omega,Nat.le_refl _,hs,fun x h => hc x x h rfl,hm,fun _ _ h => h⟩

/-- Full finite shore reduction, including isolated and degree-one
vertices. No connectivity assumption is needed. The competitor is
explicitly nonempty and has no new even simple-cycle lengths. -/
theorem bipartite_at_most_two_deficient_competitor [DecidableEq V]
    (A : V → V → Prop) (color : V → Bool)
    (hc : ∀ x y, A x y → color x≠color y) (hfour : ¬ Cycle A 4)
    (hs : ∀ x y, A x y → A y x) (hd : AtMostTwoDeficient A)
    (xs : List V) (hn : xs.Nodup) (hfull : ∀ x, x∈xs) (hsize : 3≤xs.length) :
    ∃ (W : Type u) (B : W → W → Prop) (ys : List W),
      ys.Nodup ∧ (∀ x, x∈ys) ∧ 0<ys.length ∧ ys.length≤xs.length ∧
      (∀ x y, B x y → B y x) ∧ (∀ x, ¬ B x x) ∧ MinDegreeThree B ∧
      ∀ n, n%2=0 → Cycle B n → Cycle A n := by
  classical
  obtain ⟨Y,D,c,mid,hm,hf,hlarge,hlen,hs',hc',hmin,hd',he⟩ :=
    prune_to_min_degree_two A color hc hs hd xs hn hfull hsize
  obtain ⟨W,B,ys,hys,hf',hpos,hlen',hs'',hi,hdeg,hcycles⟩ :=
    at_most_two_deficient_nonempty_core_competitor D c hc' (fun h => hfour (he 4 h))
      hs' hmin hd' mid hm hf hlarge
  exact ⟨W,B,ys,hys,hf',hpos,Nat.le_trans hlen' hlen,hs'',hi,hdeg,
    fun n hn' h => he n (hcycles n hn' h)⟩

#print axioms bipartite_at_most_two_deficient_competitor
#print axioms prune_to_min_degree_two
#print axioms deficiency_preserved_by_pruning
#print axioms roster_three_impossible
end EGIdentification

namespace EGIdentification
universe u
variable {V W : Type u}

/-- Erdős–Gyárfás target cycle lengths 4,8,16,… . -/
def Dyadic (n : Nat) : Prop := ∃ k : Nat, n = 2^(k+2)

theorem dyadic_four : Dyadic 4 := ⟨0,rfl⟩

theorem dyadic_even {n : Nat} (h : Dyadic n) : n%2=0 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.pow_succ,Nat.mul_mod]
  simp

/-- An injective edge-preserving map, not necessarily induced. -/
def SubgraphVia (A : W → W → Prop) (B : V → V → Prop) (f : W → V) : Prop :=
  (∀ x y, f x=f y → x=y) ∧ ∀ x y, A x y → B (f x) (f y)

theorem mapped_walk (A : W → W → Prop) (B : V → V → Prop) (f : W → V)
    (hf : ∀ x y, A x y → B (f x) (f y)) (x y : W) (l : List W) :
    Walk A x l y → Walk B (f x) (l.map f) (f y) := by
  induction l generalizing x with
  | nil => exact hf x y
  | cons a t ih => intro h; exact ⟨hf x a h.1,ih a h.2⟩

theorem subgraph_cycle (A : W → W → Prop) (B : V → V → Prop) (f : W → V)
    (hf : SubgraphVia A B f) (n : Nat) (h : Cycle A n) :
    Cycle B n := by
  obtain ⟨hmin,x,l,hw,hd,hlen⟩ := h
  exact ⟨hmin,f x,l.map f,mapped_walk A B f hf.2 x x l hw,
    nodup_map_inj f hf.1 (x::l) hd,by simpa using hlen⟩

def NoDyadic (A : V → V → Prop) : Prop := ∀ n, Dyadic n → ¬ Cycle A n

/-- Finite nonempty simple min-degree-three graph with no dyadic cycle. -/
def Counterexample (A : V → V → Prop) (xs : List V) : Prop :=
  xs.Nodup ∧ (∀ x, x∈xs) ∧ 0<xs.length ∧
  (∀ x y, A x y → A y x) ∧ (∀ x, ¬A x x) ∧ MinDegreeThree A ∧ NoDyadic A

/-- Order minimality among finite counterexamples with vertex types in
the same universe; no edge-minimality assumption is made. -/
def MinimumOrder (A : V → V → Prop) (xs : List V) : Prop :=
  Counterexample A xs ∧
  ∀ (W : Type u) (B : W → W → Prop) (ys : List W),
    Counterexample B ys → xs.length≤ys.length

/-- A proper smaller finite nested subgraph of a minimum-order
counterexample cannot be both bipartite and at-most-two-deficient
if it has at least three vertices. -/
theorem minimum_order_excludes_bipartite_shore [DecidableEq W]
    (B : V → V → Prop) (xs : List V) (hmin : MinimumOrder B xs)
    (A : W → W → Prop) (f : W → V) (hf : SubgraphVia A B f)
    (ys : List W) (hn : ys.Nodup) (hall : ∀ x, x∈ys)
    (hsize : 3≤ys.length) (hproper : ys.length<xs.length)
    (hs : ∀ x y, A x y → A y x) (hd : AtMostTwoDeficient A) :
    ¬ ∃ color : W → Bool, ∀ x y, A x y → color x≠color y := by
  rintro ⟨color,hc⟩
  have hnone : NoDyadic A := fun n hdy h => hmin.1.2.2.2.2.2.2 n hdy
    (subgraph_cycle A B f hf n h)
  obtain ⟨T,C,zs,hz,hz',hz₀,hle,hs',hi',hm',he⟩ :=
    bipartite_at_most_two_deficient_competitor A color hc (hnone 4 dyadic_four)
      hs hd ys hn hall hsize
  have hce : Counterexample C zs := ⟨hz,hz',hz₀,hs',hi',hm',
      fun n hdy h => hnone n hdy (he n (dyadic_even hdy) h)⟩
  have hle' := hmin.2 T C zs hce
  omega

#print axioms minimum_order_excludes_bipartite_shore
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

def TwoBoundaryAdj (B : V → V → Prop) (u v : V) (S : V → Prop)
    (x y : Subtype S) : Prop :=
  B x.val y.val ∧ ¬ ((x.val=u ∧ y.val=v) ∨ (x.val=v ∧ y.val=u))

/-- Every candidate shore containing its two possible boundary vertices is
nonbipartite. Interior vertices retain all neighbors; the edge between the
two boundary labels, if present, is omitted. -/
theorem minimum_order_two_boundary_nonbipartite [DecidableEq V]
    (B : V → V → Prop) (xs : List V) (hmin : MinimumOrder B xs)
    (u v : V) (S : V → Prop)
    (hclosed : ∀ x, S x → x≠u → x≠v → ∀ y, B x y → S y)
    (ys : List (Subtype S)) (hn : ys.Nodup) (hf : ∀ x, x∈ys)
    (hsize : 3≤ys.length) (hproper : ys.length<xs.length) :
    ¬ ∃ color : Subtype S → Bool, ∀ x y, TwoBoundaryAdj B u v S x y → color x≠color y := by
  have hs (x y : Subtype S) (h : TwoBoundaryAdj B u v S x y) :
      TwoBoundaryAdj B u v S y x := by
    refine ⟨hmin.1.2.2.2.1 _ _ h.1,?_⟩
    intro hv
    exact h.2 (hv.elim (fun h => Or.inr ⟨h.2,h.1⟩) (fun h => Or.inl ⟨h.2,h.1⟩))
  have hinterior (x : Subtype S) (hx : x.val≠u) (hy : x.val≠v) :
      ThreeNeighbors (TwoBoundaryAdj B u v S) x := by
    obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := hmin.1.2.2.2.2.2.1 x.val
    have hadj (w : V) (hw : B x.val w) :
        TwoBoundaryAdj B u v S x ⟨w,hclosed x.val x.property hx hy w hw⟩ :=
      ⟨hw,fun h => h.elim (fun e => hx e.1) (fun e => hy e.1)⟩
    exact ⟨⟨a,hclosed x.val x.property hx hy a ha⟩,⟨b,hclosed x.val x.property hx hy b hb⟩,
      ⟨c,hclosed x.val x.property hx hy c hc⟩, fun e => hab (congrArg Subtype.val e),
      fun e => hac (congrArg Subtype.val e),fun e => hbc (congrArg Subtype.val e),
      hadj a ha,hadj b hb,hadj c hc⟩
  have hdef (x : Subtype S) (h : ¬ ThreeNeighbors (TwoBoundaryAdj B u v S) x) :
      x.val=u ∨ x.val=v := by
    by_cases hx : x.val=u
    · exact Or.inl hx
    · by_cases hy : x.val=v
      · exact Or.inr hy
      · exact False.elim (h (hinterior x hx hy))
  have hd : AtMostTwoDeficient (TwoBoundaryAdj B u v S) := by
    intro a b c ha hb hc
    rcases hdef a ha with ha'|ha' <;> rcases hdef b hb with hb'|hb'
    · exact Or.inl (Subtype.ext (ha'.trans hb'.symm))
    · exact (hdef c hc).elim
        (fun h => Or.inr (Or.inl (Subtype.ext (ha'.trans h.symm))))
        (fun h => Or.inr (Or.inr (Subtype.ext (hb'.trans h.symm))))
    · exact (hdef c hc).elim
        (fun h => Or.inr (Or.inr (Subtype.ext (hb'.trans h.symm))))
        (fun h => Or.inr (Or.inl (Subtype.ext (ha'.trans h.symm))))
    · exact Or.inl (Subtype.ext (ha'.trans hb'.symm))
  exact minimum_order_excludes_bipartite_shore B xs hmin (TwoBoundaryAdj B u v S)
    Subtype.val ⟨fun _ _ e => Subtype.ext e,fun _ _ h => h.1⟩ ys hn hf hsize hproper hs hd

#print axioms minimum_order_two_boundary_nonbipartite
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

def OddCycleWithin (A : V → V → Prop) (P : V → Prop) : Prop :=
  ∃ root l, Walk A root l root ∧ (root::l).Nodup ∧
    3 ≤ l.length+1 ∧ (l.length+1)%2=1 ∧ ∀ x, x∈root::l → P x

def Mixed (A : V → V → Prop) (P : V → Prop) (color : V → Bool) (t : V) : Prop :=
  ∃ a b, P a ∧ P b ∧ A t a ∧ A t b ∧ color a≠color b

def SimplePathFinder (A : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ a b, P a → P b → a≠b →
    ∃ l, Walk A a l b ∧ (a::(l++[b])).Nodup ∧ ∀ x, x∈l → P x

/-- A terminal with neighbors of both interior colors lies on an odd
simple cycle with all other vertices in that interior. -/
theorem mixed_terminal_odd_cycle
    (A : V → V → Prop) (P : V → Prop) (color : V → Bool) (t : V)
    (hs : ∀ x y, A x y → A y x)
    (hc : ∀ x y, P x → P y → A x y → color x≠color y)
    (hp : SimplePathFinder A P) (ht : ¬ P t) (hm : Mixed A P color t) :
    OddCycleWithin A (fun x => x=t ∨ P x) := by
  obtain ⟨a,b,ha,hb,hta,htb,hcols⟩ := hm
  obtain ⟨l,hw,hn,hinside⟩ := hp a b ha hb (fun e => hcols (congrArg color e))
  have hpar_aux (x y : V) (s : List V) (hx : P x) (hy : P y)
      (hinside' : ∀ z, z∈s → P z) (h : Walk A x s y) :
      (s.length+1)%2 = if color x=color y then 0 else 1 := by
    induction s generalizing x with
    | nil => simp [hc x y hx hy h]
    | cons z s ih =>
      have hz := hinside' z List.mem_cons_self
      have hne := hc x z hx hz h.1
      have hh := ih z hz (fun w h => hinside' w (List.mem_cons_of_mem _ h)) h.2
      cases cx : color x <;> cases cz : color z <;> cases cy : color y <;>
        simp [cx,cz,cy] at hne hh ⊢ <;> omega
  have hpar := hpar_aux a b l ha hb hinside hw
  rw [if_neg hcols] at hpar
  have hmem (x : V) (hx : x∈a::(l++[b])) : P x := by
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    · rcases List.mem_append.mp hx with hl|hl
      · exact hinside x hl
      · simpa using (show x=b → P x by intro e; exact e.symm ▸ hb) (by simpa using hl)
  refine ⟨t,a::(l++[b]),⟨hta,(walk_splice A a b t l []).mpr ⟨hw,hs _ _ htb⟩⟩,
    List.nodup_cons.mpr ⟨fun hm => ht (hmem t hm),hn⟩,?_,?_,?_⟩
  · simp
  · simp only [List.length_cons,List.length_append,List.length_nil]
    omega
  · intro x hx
    exact (List.mem_cons.mp hx).elim Or.inl (fun h => Or.inr (hmem x h))

theorem uniform_or_cross_mixed {I : Type u} (p q : I → Prop)
    (i₀ i₁ : I) (hd : i₀≠i₁) (hall : ∀ i, p i ∨ q i) :
    (∀ i, p i ∧ ¬ q i) ∨ (∀ i, q i ∧ ¬ p i) ∨
    ∃ i j, i≠j ∧ p i ∧ q j := by
  classical
  by_cases hcross : ∃ i j, i≠j ∧ p i ∧ q j
  · exact Or.inr (Or.inr hcross)
  · have noCross (i j : I) (h : i≠j) (hi : p i) (hj : q j) : False :=
      hcross ⟨i,j,h,hi,hj⟩
    rcases hall i₀ with hp|hq
    · have hnq₁ : ¬ q i₁ := noCross i₀ i₁ hd hp
      have hp₁ : p i₁ := (hall _).resolve_right hnq₁
      have hnq i : ¬ q i := by
        by_cases he : i=i₀
        · subst i
          exact noCross _ _ hd.symm hp₁
        · exact noCross _ _ (Ne.symm he) hp
      exact Or.inl (fun i => ⟨(hall i).resolve_right (hnq i),hnq i⟩)
    · have hnp₁ : ¬ p i₁ := fun h => noCross _ _ hd.symm h hq
      have hq₁ : q i₁ := (hall _).resolve_left hnp₁
      have hnp i : ¬ p i := by
        by_cases he : i=i₀
        · subst i
          exact fun h => noCross _ _ hd h hq₁
        · exact fun h => noCross _ _ he h hq
      exact Or.inr (Or.inl (fun i => ⟨(hall i).resolve_left (hnp i),hnp i⟩))
#print axioms mixed_terminal_odd_cycle
#print axioms uniform_or_cross_mixed
end EGIdentification

namespace EGIdentification
universe u
variable {V I : Type u}

noncomputable def terminalTint (A : V → V → Prop) (P : V → Prop)
    (c : V → Bool) (t : V) : Bool := by
  classical
  exact if ∃ a, P a ∧ A t a ∧ c a=true then false else true

theorem terminalTint_ne (A : V → V → Prop) (P : V → Prop)
    (c : V → Bool) (t x : V) (hn : ¬ Mixed A P c t) (hx : P x) (ha : A t x) :
    terminalTint A P c t ≠ c x := by
  classical
  unfold terminalTint
  split
  · rename_i h
    obtain ⟨a,hp,hat,hc⟩ := h
    have he : c a=c x := Classical.byContradiction (fun h => hn ⟨a,x,hp,hx,hat,ha,h⟩)
    rw [←he,hc]
    decide
  · rename_i h
    intro e
    exact h ⟨x,hx,ha,e.symm⟩

def Interior (u v : V) (owner : V → I) (i : I) (x : V) : Prop :=
  x≠u ∧ x≠v ∧ owner x=i

def Shore (u v : V) (owner : V → I) (i : I) (x : V) : Prop :=
  x=u ∨ x=v ∨ Interior u v owner i x

theorem shore_must_mix (A : V → V → Prop) (u v : V) (owner : V → I) (i : I)
    (c : V → Bool) (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hc : ∀ x y, Interior u v owner i x → Interior u v owner i y → A x y → c x≠c y)
    (hn : ¬ ∃ f : Subtype (Shore u v owner i) → Bool,
      ∀ x y, TwoBoundaryAdj A u v (Shore u v owner i) x y → f x≠f y) :
    Mixed A (Interior u v owner i) c u ∨ Mixed A (Interior u v owner i) c v := by
  classical
  by_cases hu : Mixed A (Interior u v owner i) c u
  · exact Or.inl hu
  · by_cases hv : Mixed A (Interior u v owner i) c v
    · exact Or.inr hv
    · exfalso
      apply hn
      let f (x : Subtype (Shore u v owner i)) :=
        if x.val=u then terminalTint A (Interior u v owner i) c u
        else if x.val=v then terminalTint A (Interior u v owner i) c v
        else c x.val
      refine ⟨f,?_⟩
      intro x y h
      have hx (h₁ : x.val≠u) (h₂ : x.val≠v) : Interior u v owner i x.val :=
        x.property.resolve_left h₁ |>.resolve_left h₂
      have hy (h₁ : y.val≠u) (h₂ : y.val≠v) : Interior u v owner i y.val :=
        y.property.resolve_left h₁ |>.resolve_left h₂
      have hxy : x.val≠y.val := fun e => hi _ (e ▸ h.1)
      have toU (e : x.val=u) : A u y.val := by
        exact Eq.mp (congrArg (fun z : V => A z y.val) e) h.1
      have toV (e : x.val=v) : A v y.val := by
        exact Eq.mp (congrArg (fun z : V => A z y.val) e) h.1
      have fromU (e : y.val=u) : A u x.val := by
        exact Eq.mp (congrArg (fun z : V => A z x.val) e) (hs _ _ h.1)
      have fromV (e : y.val=v) : A v x.val := by
        exact Eq.mp (congrArg (fun z : V => A z x.val) e) (hs _ _ h.1)
      by_cases xu : x.val=u <;> by_cases xv : x.val=v <;>
        by_cases yu : y.val=u <;> by_cases yv : y.val=v
      all_goals try solve
        | exact False.elim (hxy (xu.trans yu.symm))
        | exact False.elim (hxy (xv.trans yv.symm))
        | exact False.elim (h.2 (Or.inl ⟨xu,yv⟩))
        | exact False.elim (h.2 (Or.inr ⟨xv,yu⟩))
        | simpa only [f,if_pos xu,if_neg yu,if_neg yv] using terminalTint_ne A (Interior u v owner i) c u y.val hu (hy yu yv) (toU xu)
        | simpa only [f,if_neg xu,if_pos xv,if_neg yu,if_neg yv] using terminalTint_ne A (Interior u v owner i) c v y.val hv (hy yu yv) (toV xv)
        | simpa only [f,if_neg xu,if_neg xv,if_pos yu] using (Ne.symm
            (terminalTint_ne A (Interior u v owner i) c u x.val hu (hx xu xv) (fromU yu)))
        | simpa only [f,if_neg xu,if_neg xv,if_neg yu,if_pos yv] using (Ne.symm
            (terminalTint_ne A (Interior u v owner i) c v x.val hv (hx xu xv) (fromV yv)))
        | simpa [f,xu,xv,yu,yv] using hc x.val y.val (hx xu xv) (hy yu yv) h.1

def BipartiteAway (A : V → V → Prop) (u : V) : Prop :=
  ∃ c : V → Bool, ∀ x y, x≠u → y≠u → A x y → c x≠c y

theorem glue_unmixed_terminal (A : V → V → Prop) (u v : V) (owner : V → I)
    (color : I → V → Bool) (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (hc : ∀ i x y, Interior u v owner i x → Interior u v owner i y → A x y →
      color i x≠color i y)
    (hno : ∀ i, ¬ Mixed A (Interior u v owner i) (color i) v) :
    BipartiteAway A u := by
  classical
  let f (x : V) := if x=v then false else
    !(color (owner x) x == terminalTint A (Interior u v owner (owner x)) (color (owner x)) v)
  refine ⟨f,?_⟩
  intro x y hu hv h
  by_cases xe : x=v <;> by_cases ye : y=v
  · exact False.elim (hi _ (xe.trans ye.symm ▸ (hs _ _ h)))
  · have ht := terminalTint_ne A (Interior u v owner (owner y)) (color (owner y)) v y
        (hno _) ⟨hv,ye,rfl⟩ (xe ▸ h)
    simp [f,xe,ye,Ne.symm ht]
  · have ht := terminalTint_ne A (Interior u v owner (owner x)) (color (owner x)) v x
        (hno _) ⟨hu,xe,rfl⟩ (ye ▸ hs _ _ h)
    simp [f,xe,ye,Ne.symm ht]
  · have ho := hcls x y hu xe hv ye h
    have hcol := hc (owner y) x y ⟨hu,xe,ho⟩ ⟨hv,ye,rfl⟩ h
    simp only [f,if_neg xe,if_neg ye,ho]
    generalize terminalTint A (Interior u v owner (owner y)) (color (owner y)) v = t
    cases hx : color (owner y) x <;> cases hy : color (owner y) y <;> cases t <;>
      simp_all

def DisjointOddCycles (A : V → V → Prop) : Prop :=
  ∃ P Q : V → Prop, (∀ x, P x → ¬ Q x) ∧ OddCycleWithin A P ∧ OddCycleWithin A Q

/-- Two-separator dichotomy when every interior has a supplied
bipartition and explicit simple-path connectivity. -/
theorem two_separator_bipartite_interiors_dichotomy (A : V → V → Prop)
    (u v : V) (hne : u≠v) (owner : V → I) (color : I → V → Bool)
    (i₀ i₁ : I) (hij : i₀≠i₁)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (hc : ∀ i x y, Interior u v owner i x → Interior u v owner i y → A x y →
      color i x≠color i y)
    (hpaths : ∀ i, SimplePathFinder A (Interior u v owner i))
    (hnon : ∀ i, ¬ ∃ f : Subtype (Shore u v owner i) → Bool,
      ∀ x y, TwoBoundaryAdj A u v (Shore u v owner i) x y → f x≠f y) :
    DisjointOddCycles A ∨ BipartiteAway A u ∨ BipartiteAway A v := by
  have h := uniform_or_cross_mixed
    (fun i => Mixed A (Interior u v owner i) (color i) u)
    (fun i => Mixed A (Interior u v owner i) (color i) v) i₀ i₁ hij
    (fun i => shore_must_mix A u v owner i (color i) hs hi (hc i) (hnon i))
  rcases h with h|h|⟨i,j,hij',hu,hv⟩
  · exact Or.inr (Or.inl (glue_unmixed_terminal A u v owner color hs hi hcls hc (fun i => (h i).2)))
  · have hsI i x : Interior v u owner i x ↔ Interior u v owner i x :=
      ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
    apply Or.inr ∘ Or.inr
    apply glue_unmixed_terminal A v u owner color hs hi
      (fun x y hx hy hz hw h => hcls x y hy hx hw hz h)
      (fun i x y hx hy => hc i x y ((hsI i x).mp hx) ((hsI i y).mp hy))
    intro i hm
    obtain ⟨a,b,ha,hb,hua,hub,hc'⟩ := hm
    exact (h i).2 ⟨a,b,(hsI i a).mp ha,(hsI i b).mp hb,hua,hub,hc'⟩
  · apply Or.inl
    refine ⟨(fun x => x=u ∨ Interior u v owner i x),
      (fun x => x=v ∨ Interior u v owner j x),?_,?_,?_⟩
    · intro x h₁ h₂
      rcases h₁ with rfl|h₁
      · exact h₂.elim hne (fun h => h.1 rfl)
      · exact h₂.elim h₁.2.1 (fun h => hij' (h₁.2.2.symm.trans h.2.2))
    · exact mixed_terminal_odd_cycle A _ _ u hs (hc i) (hpaths i) (fun h => h.1 rfl) hu
    · exact mixed_terminal_odd_cycle A _ _ v hs (hc j) (hpaths j) (fun h => h.2.1 rfl) hv

/-- Minimum-order EG specialization: shore nonbipartiteness is derived
from closure and the finite proper rosters, rather than assumed. -/
theorem minimum_order_two_separator_bipartite_interiors [DecidableEq V]
    (A : V → V → Prop) (xs : List V) (hmin : MinimumOrder A xs)
    (u v : V) (hne : u≠v) (owner : V → I) (color : I → V → Bool)
    (i₀ i₁ : I) (hij : i₀≠i₁)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (hc : ∀ i x y, Interior u v owner i x → Interior u v owner i y → A x y →
      color i x≠color i y)
    (hpaths : ∀ i, SimplePathFinder A (Interior u v owner i))
    (roster : ∀ i, List (Subtype (Shore u v owner i)))
    (hn : ∀ i, (roster i).Nodup) (hf : ∀ i x, x∈roster i)
    (hsize : ∀ i, 3≤(roster i).length) (hproper : ∀ i, (roster i).length<xs.length) :
    DisjointOddCycles A ∨ BipartiteAway A u ∨ BipartiteAway A v := by
  refine two_separator_bipartite_interiors_dichotomy A u v hne owner color i₀ i₁ hij
    hmin.1.2.2.2.1 hmin.1.2.2.2.2.1 hcls hc hpaths ?_
  intro i
  apply minimum_order_two_boundary_nonbipartite A xs hmin u v (Shore u v owner i) ?_
    (roster i) (hn i) (hf i) (hsize i) (hproper i)
  intro x hx hxu hxv y hxy
  by_cases hyu : y=u
  · exact Or.inl hyu
  · by_cases hyv : y=v
    · exact Or.inr (Or.inl hyv)
    · have hxi := (hx.resolve_left hxu).resolve_left hxv
      exact Or.inr (Or.inr ⟨hyu,hyv,(hcls x y hxu hxv hyu hyv hxy).symm.trans hxi.2.2⟩)

#print axioms minimum_order_two_separator_bipartite_interiors
#print axioms two_separator_bipartite_interiors_dichotomy
end EGIdentification

namespace EGIdentification
universe u
variable {V : Type u}

theorem repeated_in_list (l : List V) (h : ¬ l.Nodup) :
    ∃ a : V, ∃ pre mid post : List V, l=pre++a::(mid++a::post) := by
  classical
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons x l ih =>
    by_cases hx : x∈l
    · obtain ⟨p,q,he⟩ := List.append_of_mem hx
      exact ⟨x,[],p,q,congrArg (x :: ·) he⟩
    · obtain ⟨a,p,m,q,he⟩ := ih (fun hh => h (List.nodup_cons.mpr ⟨hx,hh⟩))
      exact ⟨a,x::p,m,q,congrArg (x :: ·) he⟩

/-- A loopless graph's odd closed walk contains an odd simple cycle
inside the same vertex predicate. -/
theorem odd_closed_walk_to_simple (A : V → V → Prop) (P : V → Prop) (hi : ∀ x, ¬ A x x)
    (x : V) (l : List V) (h : Walk A x l x) (hx : P x)
    (hl : ∀ y, y∈l → P y) (hodd : (l.length+1)%2=1) :
    OddCycleWithin A P := by
  classical
  have H : ∀ k : Nat, ∀ (a : V) (s : List V), s.length≤k →
      Walk A a s a → P a → (∀ y, y∈s → P y) → (s.length+1)%2=1 → OddCycleWithin A P := by
    intro k
    induction k with
    | zero =>
      intro a s hs hw ha hlabels ho
      have hnil : s=[] := List.eq_nil_of_length_eq_zero (by omega)
      subst s
      exact False.elim (hi a hw)
    | succ k ih =>
      intro a s hs hw ha hlabels ho
      by_cases hnd : (a::s).Nodup
      · have hspos : 0 < s.length := by
          apply Classical.byContradiction
          intro hnot
          have hnil : s=[] := List.eq_nil_of_length_eq_zero (by omega)
          subst s
          exact hi a hw
        exact ⟨a,s,hw,hnd,by omega,ho,fun y hy => (List.mem_cons.mp hy).elim
          (fun e => e.symm ▸ ha) (hlabels y)⟩
      · by_cases ha' : a∈s
        · obtain ⟨p,q,hpq⟩ := List.append_of_mem ha'
          subst s
          have hpq := (walk_splice A a a a p q).mp hw
          simp only [List.length_append,List.length_cons] at hs ho
          by_cases hp : (p.length+1)%2=1
          · exact ih a p (by omega) hpq.1 ha
              (fun z hz => hlabels z (List.mem_append_left _ hz)) hp
          · exact ih a q (by omega) hpq.2 ha
              (fun z hz => hlabels z (List.mem_append_right _ (List.mem_cons_of_mem _ hz)))
              (by omega)
        · obtain ⟨b,p,m,q,hpq⟩ := repeated_in_list s
            (fun hh => hnd (List.nodup_cons.mpr ⟨ha',hh⟩))
          subst s
          have hpq := (walk_splice A a b a p (m++b::q)).mp hw
          have hmq := (walk_splice A b b a m q).mp hpq.2
          have hf := (walk_splice A a b a p q).mpr ⟨hpq.1,hmq.2⟩
          simp only [List.length_append,List.length_cons] at hs ho
          by_cases hm : (m.length+1)%2=1
          · refine ih b m (by omega) hmq.1 ?_ ?_ hm
            · exact hlabels b (List.mem_append_right _ List.mem_cons_self)
            · exact fun z hz => hlabels z
                (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hz)))
          · refine ih a (p++b::q) ?_ hf ha ?_ ?_
            · simp only [List.length_append,List.length_cons]; omega
            · intro z hz
              rcases List.mem_append.mp hz with hh|hh
              · exact hlabels z (List.mem_append_left _ hh)
              · rcases List.mem_cons.mp hh with rfl|hh
                · exact hlabels z (List.mem_append_right _ List.mem_cons_self)
                · exact hlabels z (List.mem_append_right _ (List.mem_cons_of_mem _
                    (List.mem_append_right _ (List.mem_cons_of_mem _ hh))))
            · simp only [List.length_append,List.length_cons]; omega
  exact H l.length x l (Nat.le_refl _) h hx hl hodd

def BipartiteWithin (A : V → V → Prop) (P : V → Prop) : Prop :=
  ∃ c : V → Bool, ∀ x y, P x → P y → A x y → c x≠c y

/-- Bipartition or odd simple cycle in a connected interior, represented
by an explicit simple-path existence premise. -/
theorem bipartite_or_odd_connected (A : V → V → Prop) (P : V → Prop)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hp : SimplePathFinder A P) : BipartiteWithin A P ∨ OddCycleWithin A P := by
  classical
  by_cases hodd : OddCycleWithin A P
  · exact Or.inr hodd
  · apply Or.inl
    by_cases hroot : ∃ r, P r
    · obtain ⟨r,hr⟩ := hroot
      let OddFrom (x : V) : Prop :=
        ∃ l, Walk A r l x ∧ (l.length+1)%2=1 ∧ ∀ z, z∈l → P z
      refine ⟨fun x => decide (OddFrom x),?_⟩
      intro x y hx hy he heq
      have hh : OddFrom x ↔ OddFrom y := by
        constructor
        · intro h
          have ht : decide (OddFrom y) = true := heq.symm.trans (decide_eq_true h)
          exact of_decide_eq_true ht
        · intro h
          have ht : decide (OddFrom x) = true := heq.trans (decide_eq_true h)
          exact of_decide_eq_true ht
      by_cases hox : OddFrom x
      · obtain ⟨l₁,h₁,ho₁,hp₁⟩ := hox
        obtain ⟨l₂,h₂,ho₂,hp₂⟩ := hh.mp ⟨l₁,h₁,ho₁,hp₁⟩
        have hrev := walk_reverse A hs r y l₂ h₂
        have hy' : Walk A x (y::l₂.reverse) r := ⟨he,hrev⟩
        have hw := (walk_splice A r x r l₁ (y::l₂.reverse)).mpr ⟨h₁,hy'⟩
        apply hodd (odd_closed_walk_to_simple A P hi r _ hw hr ?_ ?_)
        · intro z hz
          rcases List.mem_append.mp hz with h|h
          · exact hp₁ z h
          · rcases List.mem_cons.mp h with e|h
            · exact e.symm ▸ hx
            · rcases List.mem_cons.mp h with e|h
              · exact e.symm ▸ hy
              · exact hp₂ z (List.mem_reverse.mp h)
        · simp only [List.length_append,List.length_cons,List.length_reverse]
          omega
      · have hoy : ¬ OddFrom y := fun h => hox (hh.mpr h)
        apply hoy
        by_cases hrx : x=r
        · exact ⟨[],hrx ▸ he,rfl,by simp⟩
        · obtain ⟨l,hw,_,hl⟩ := hp r x hr hx (Ne.symm hrx)
          have heven : (l.length+1)%2=0 := by
            have hn : (l.length+1)%2≠1 := fun h => hox ⟨l,hw,h,hl⟩
            omega
          refine ⟨l++[x],(walk_splice A r x y l []).mpr ⟨hw,he⟩,?_,?_⟩
          · simp only [List.length_append,List.length_cons,List.length_nil]
            omega
          · intro z hz
            exact (List.mem_append.mp hz).elim (hl z)
              (fun h => (show z=x from by simpa using h).symm ▸ hx)
    · exact ⟨fun _ => false,fun x _ hx _ _ => False.elim (hroot ⟨x,hx⟩)⟩

/-- Two-separator dichotomy with arbitrary connected interiors.
A nonbipartite interior supplies an odd cycle avoiding both terminals,
so it can be paired with an odd cycle in any other shore. -/
theorem two_separator_dichotomy (A : V → V → Prop)
    {I : Type u} (u v : V) (hne : u≠v) (owner : V → I)
    (i₀ i₁ : I) (hij : i₀≠i₁)
    (hs : ∀ x y, A x y → A y x) (hi : ∀ x, ¬ A x x)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (hpaths : ∀ i, SimplePathFinder A (Interior u v owner i))
    (hnon : ∀ i, ¬ ∃ f : Subtype (Shore u v owner i) → Bool,
      ∀ x y, TwoBoundaryAdj A u v (Shore u v owner i) x y → f x≠f y) :
    DisjointOddCycles A ∨ BipartiteAway A u ∨ BipartiteAway A v := by
  classical
  by_cases hex : ∃ i, OddCycleWithin A (Interior u v owner i)
  · obtain ⟨i,hodd⟩ := hex
    have hex' : ∃ j, i≠j := by
      by_cases h : i=i₀
      · exact ⟨i₁,fun h' => hij (h.symm.trans h')⟩
      · exact ⟨i₀,h⟩
    obtain ⟨j,hij'⟩ := hex'
    have hdis (x : V) (hx : Interior u v owner i x) : ¬ Interior u v owner j x :=
      fun hj => hij' (hx.2.2.symm.trans hj.2.2)
    apply Or.inl
    rcases bipartite_or_odd_connected A (Interior u v owner j) hs hi (hpaths j) with hj|hj
    · obtain ⟨c,hc⟩ := hj
      rcases shore_must_mix A u v owner j c hs hi hc (hnon j) with hm|hm
      · refine ⟨Interior u v owner i,(fun x => x=u ∨ Interior u v owner j x),?_,hodd,
          mixed_terminal_odd_cycle A _ c u hs hc (hpaths j) (fun h => h.1 rfl) hm⟩
        intro x hx h
        exact h.elim hx.1 (hdis x hx)
      · refine ⟨Interior u v owner i,(fun x => x=v ∨ Interior u v owner j x),?_,hodd,
          mixed_terminal_odd_cycle A _ c v hs hc (hpaths j) (fun h => h.2.1 rfl) hm⟩
        intro x hx h
        exact h.elim hx.2.1 (hdis x hx)
    · exact ⟨Interior u v owner i,Interior u v owner j,hdis,hodd,hj⟩
  · have hcolors (i : I) : BipartiteWithin A (Interior u v owner i) :=
      (bipartite_or_odd_connected A _ hs hi (hpaths i)).resolve_right
        (fun h => hex ⟨i,h⟩)
    let c : I → V → Bool := fun i => Classical.choose (hcolors i)
    exact two_separator_bipartite_interiors_dichotomy A u v hne owner c i₀ i₁ hij
      hs hi hcls (fun i => Classical.choose_spec (hcolors i)) hpaths hnon

/-- Exact minimum-order version, with separate connected interior
path witnesses and proper finite shore rosters. No interior coloring
hypothesis. The separator edge may be present. -/
theorem minimum_order_two_separator_dichotomy [DecidableEq V]
    (A : V → V → Prop) (xs : List V) (hmin : MinimumOrder A xs)
    {I : Type u} (u v : V) (hne : u≠v) (owner : V → I)
    (i₀ i₁ : I) (hij : i₀≠i₁)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (hpaths : ∀ i, SimplePathFinder A (Interior u v owner i))
    (roster : ∀ i, List (Subtype (Shore u v owner i)))
    (hn : ∀ i, (roster i).Nodup) (hf : ∀ i x, x∈roster i)
    (hsize : ∀ i, 3≤(roster i).length) (hproper : ∀ i, (roster i).length<xs.length) :
    DisjointOddCycles A ∨ BipartiteAway A u ∨ BipartiteAway A v := by
  refine two_separator_dichotomy A u v hne owner i₀ i₁ hij hmin.1.2.2.2.1
    hmin.1.2.2.2.2.1 hcls hpaths ?_
  intro i
  apply minimum_order_two_boundary_nonbipartite A xs hmin u v (Shore u v owner i)
    ?_ (roster i) (hn i) (hf i) (hsize i) (hproper i)
  intro x hx hxu hxv y hxy
  by_cases hyu : y=u
  · exact Or.inl hyu
  · by_cases hyv : y=v
    · exact Or.inr (Or.inl hyv)
    · have hxi := (hx.resolve_left hxu).resolve_left hxv
      exact Or.inr (Or.inr ⟨hyu,hyv,(hcls x y hxu hxv hyu hyv hxy).symm.trans hxi.2.2⟩)

#print axioms minimum_order_two_separator_dichotomy
#print axioms two_separator_dichotomy
#print axioms odd_closed_walk_to_simple
#print axioms bipartite_or_odd_connected
end EGIdentification

namespace EGIdentification
universe u
variable {V I : Type u}

def AtLeastNeighbors (A : V → V → Prop) (u : V) (k : Nat) : Prop :=
  ∃ ls : List V, ls.Nodup ∧ ls.length=k ∧ ∀ x, x∈ls → A u x

def AtMostNeighbors (A : V → V → Prop) (u : V) (k : Nat) : Prop :=
  ∀ ls : List V, ls.Nodup → (∀ x, x∈ls → A u x) → ls.length≤k

/-- Every shore forces the *same* apex to hit both actual colors
in that interior for the fixed global coloring away from it. -/
theorem minimum_order_apex_mixed_each_shore [DecidableEq V]
    (A : V → V → Prop) (xs : List V) (hmin : MinimumOrder A xs)
    (u v : V) (hne : u≠v) (owner : V → I) (c : V → Bool)
    (hc : ∀ x y, x≠u → y≠u → A x y → c x≠c y)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (roster : ∀ i, List (Subtype (Shore u v owner i)))
    (hn : ∀ i, (roster i).Nodup) (hf : ∀ i x, x∈roster i)
    (hsize : ∀ i, 3≤(roster i).length) (hproper : ∀ i, (roster i).length<xs.length) :
    ∀ i, Mixed A (Interior u v owner i) c u := by
  intro i
  have hnon : ¬ ∃ f : Subtype (Shore u v owner i) → Bool,
      ∀ x y, TwoBoundaryAdj A u v (Shore u v owner i) x y → f x≠f y := by
    apply minimum_order_two_boundary_nonbipartite A xs hmin u v (Shore u v owner i)
      ?_ (roster i) (hn i) (hf i) (hsize i) (hproper i)
    intro x hx hxu hxv y hxy
    by_cases hyu : y=u
    · exact Or.inl hyu
    · by_cases hyv : y=v
      · exact Or.inr (Or.inl hyv)
      · have hxi := (hx.resolve_left hxu).resolve_left hxv
        exact Or.inr (Or.inr ⟨hyu,hyv,(hcls x y hxu hxv hyu hyv hxy).symm.trans hxi.2.2⟩)
  have hm := shore_must_mix A u v owner i c hmin.1.2.2.2.1 hmin.1.2.2.2.2.1
    (fun x y hx hy => hc x y hx.1 hy.1) hnon
  apply hm.resolve_right
  rintro ⟨a,b,ha,hb,hva,hvb,hcol⟩
  have h₁ := hc v a hne.symm ha.1 hva
  have h₂ := hc v b hne.symm hb.1 hvb
  cases e₀ : c v <;> cases e₁ : c a <;> cases e₂ : c b <;>
    simp [e₀,e₁,e₂] at h₁ h₂ hcol

theorem mixed_two_interiors_apex_degrees (A : V → V → Prop) (u v : V)
    (owner : V → I) (c : V → Bool) (i j : I) (hne : i≠j)
    (hi : Mixed A (Interior u v owner i) c u)
    (hj : Mixed A (Interior u v owner j) c u) :
    AtLeastNeighbors A u 4 ∧ (A u v → AtLeastNeighbors A u 5) := by
  obtain ⟨a,b,ha,hb,haa,hab,hc⟩ := hi
  obtain ⟨d,e,hd,he,had,hae,hc'⟩ := hj
  have ne {x y : V} (hx : Interior u v owner i x) (hy : Interior u v owner j y) :
      x≠y := by
    intro he
    exact hne (hx.2.2.symm.trans ((congrArg owner he).trans hy.2.2))
  have h₁ : a≠b := fun e => hc (congrArg c e)
  have h₂ : d≠e := fun e => hc' (congrArg c e)
  have h₃ := ne ha hd
  have h₄ := ne ha he
  have h₅ := ne hb hd
  have h₆ := ne hb he
  have hs : ([a,b,d,e] : List V).Nodup := by
    simp [h₁,h₂,h₃,h₄,h₅,h₆]
  have hA (x : V) (hx : x∈([a,b,d,e] : List V)) : A u x := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  refine ⟨⟨[a,b,d,e],hs,rfl,hA⟩,fun huv => ⟨[v,a,b,d,e],?_,rfl,?_⟩⟩
  · refine List.nodup_cons.mpr ⟨?_,hs⟩
    simp [ha.2.1.symm,hb.2.1.symm,hd.2.1.symm,he.2.1.symm]
  · intro x hx
    exact (List.mem_cons.mp hx).elim (fun h => h.symm ▸ huv) (hA x)

theorem minimum_order_apex_degree_two_shores [DecidableEq V]
    (A : V → V → Prop) (xs : List V) (hmin : MinimumOrder A xs)
    (u v : V) (hne : u≠v) (owner : V → I)
    (i j : I) (hij : i≠j) (hapex : BipartiteAway A u)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (roster : ∀ i, List (Subtype (Shore u v owner i)))
    (hn : ∀ i, (roster i).Nodup) (hf : ∀ i x, x∈roster i)
    (hsize : ∀ i, 3≤(roster i).length) (hproper : ∀ i, (roster i).length<xs.length) :
    AtLeastNeighbors A u 4 ∧ (A u v → AtLeastNeighbors A u 5) := by
  obtain ⟨c,hc⟩ := hapex
  have hm := minimum_order_apex_mixed_each_shore A xs hmin u v hne owner c hc
    hcls roster hn hf hsize hproper
  exact mixed_two_interiors_apex_degrees A u v owner c i j hij (hm i) (hm j)

theorem mixed_index_list_witness (A : V → V → Prop) (u v : V)
    (owner : V → I) (c : V → Bool)
    (hm : ∀ i, Mixed A (Interior u v owner i) c u)
    (is : List I) (hn : is.Nodup) :
    ∃ ls : List V, ls.Nodup ∧ ls.length=2*is.length ∧
      ∀ x, x∈ls → (A u x ∧ x≠v ∧ owner x∈is) := by
  induction is with
  | nil => exact ⟨[],List.nodup_nil,rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons i is ih =>
    have hnd := List.nodup_cons.mp hn
    obtain ⟨rs,hnr,hr,hh⟩ := ih hnd.2
    obtain ⟨a,b,ha,hb,hAa,hAb,hc⟩ := hm i
    have hab : a≠b := fun e => hc (congrArg c e)
    have hna : a∉rs := fun h => hnd.1 (ha.2.2 ▸ (hh a h).2.2)
    have hnb : b∉rs := fun h => hnd.1 (hb.2.2 ▸ (hh b h).2.2)
    refine ⟨a::b::rs,List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨hnb,hnr⟩⟩,?_,?_⟩
    · intro h
      exact (List.mem_cons.mp h).elim hab hna
    · simp only [List.length_cons,hr]; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hAa,ha.2.1,List.mem_cons.mpr (Or.inl ha.2.2)⟩
      · rcases List.mem_cons.mp hx with rfl|hx
        · exact ⟨hAb,hb.2.1,List.mem_cons.mpr (Or.inl hb.2.2)⟩
        · have hh' := hh x hx
          exact ⟨hh'.1,hh'.2.1,List.mem_cons_of_mem _ hh'.2.2⟩

/-- Each distinct shore contributes two actual neighbors; uv contributes
one more when present. The index list need not be exhaustive. -/
theorem minimum_order_apex_degree_finite_shores [DecidableEq V]
    (A : V → V → Prop) (xs : List V) (hmin : MinimumOrder A xs)
    (u v : V) (hne : u≠v) (owner : V → I) (hapex : BipartiteAway A u)
    (hcls : ∀ x y, x≠u → x≠v → y≠u → y≠v → A x y → owner x=owner y)
    (roster : ∀ i, List (Subtype (Shore u v owner i)))
    (hn : ∀ i, (roster i).Nodup) (hf : ∀ i x, x∈roster i)
    (hsize : ∀ i, 3≤(roster i).length) (hproper : ∀ i, (roster i).length<xs.length)
    (is : List I) (his : is.Nodup) :
    AtLeastNeighbors A u (2*is.length) ∧
      (A u v → AtLeastNeighbors A u (2*is.length+1)) := by
  obtain ⟨c,hc⟩ := hapex
  have hm := minimum_order_apex_mixed_each_shore A xs hmin u v hne owner c hc
    hcls roster hn hf hsize hproper
  obtain ⟨ls,hd,hlen,hh⟩ := mixed_index_list_witness A u v owner c hm is his
  refine ⟨⟨ls,hd,hlen,fun x h => (hh x h).1⟩,fun huv => ⟨v::ls,?_,?_,?_⟩⟩
  · exact List.nodup_cons.mpr ⟨fun h => (hh v h).2.1 rfl,hd⟩
  · simp [hlen]
  · intro x hx
    exact (List.mem_cons.mp hx).elim (fun h => h.symm ▸ huv) (fun h => (hh x h).1)

#print axioms minimum_order_apex_degree_finite_shores
#print axioms minimum_order_apex_mixed_each_shore
#print axioms minimum_order_apex_degree_two_shores
end EGIdentification
