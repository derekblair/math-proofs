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
