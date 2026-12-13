import MathProofs.PosetCoupledSuffix

namespace Peter.IdealPrefix
open Peter.CoupledSuffix
variable {V : Type}

def Extension (lt : V → V → Prop) (keep : V → Bool) (w : List V) : Prop :=
  Legal lt w ∧ ∀ a, a ∈ w ↔ keep a = true

def Ideal (lt : V → V → Prop) (keep : V → Bool) : Prop :=
  ∀ a b, keep a = true → lt b a → keep b = true

private theorem complement (p : V → Bool) (a : V) :
    outside p a = true ↔ p a = false := by simp [outside]

private theorem filter_none (p : V → Bool) (w : List V)
    (h : ∀ a ∈ w, p a = false) : w.filter p = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem legal_filter (lt : V → V → Prop) (p : V → Bool) (w : List V)
    (hw : Legal lt w) : Legal lt (w.filter p) := hw.filter p

theorem restrict_extension (lt : V → V → Prop) (p : V → Bool) (w : List V)
    (hw : Extension lt (fun _ => true) w) : Extension lt p (w.filter p) := by
  refine ⟨legal_filter lt p w hw.1, ?_⟩
  intro a
  have ha : a ∈ w := (hw.2 a).mpr rfl
  simp [ha]

theorem append_extension (lt : V → V → Prop) (p : V → Bool)
    (hi : Ideal lt p) (u v : List V)
    (hu : Extension lt p u) (hv : Extension lt (outside p) v) :
    Extension lt (fun _ => true) (u ++ v) := by
  refine ⟨List.pairwise_append.mpr ⟨hu.1,hv.1,?_⟩, ?_⟩
  · intro a ha b hb
    have ha' := (hu.2 a).mp ha
    have hb' := (complement p b).mp ((hv.2 b).mp hb)
    exact ⟨fun he => by rw [he,hb'] at ha'; contradiction,
      fun hba => by
        have h' := hi a b ha' hba
        rw [hb'] at h'
        contradiction⟩
  · intro a
    simp only [List.mem_append, hu.2 a, hv.2 a, complement, iff_true]
    cases p a <;> simp

theorem restrict_append (lt : V → V → Prop) (p : V → Bool) (u v : List V)
    (hu : Extension lt p u) (hv : Extension lt (outside p) v) :
    (u ++ v).filter p = u ∧ (u ++ v).filter (outside p) = v := by
  have huf : u.filter p = u := List.filter_eq_self.mpr (fun a ha => (hu.2 a).mp ha)
  have hvf : v.filter (outside p) = v := List.filter_eq_self.mpr (fun a ha => (hv.2 a).mp ha)
  have un : u.filter (outside p) = [] :=
    filter_none _ _ (fun a ha => by simp [outside,(hu.2 a).mp ha])
  have vn : v.filter p = [] := filter_none _ _
    (fun a ha => (complement p a).mp ((hv.2 a).mp ha))
  simp [List.filter_append,huf,hvf,un,vn]

def Prefix (p : V → Bool) (w : List V) : Prop :=
  w.filter p ++ w.filter (outside p) = w

def PrefixFiber (lt : V → V → Prop) (p : V → Bool) :=
  {w : List V // Extension lt (fun _ => true) w ∧ Prefix p w}

abbrev SideWords (lt : V → V → Prop) (p : V → Bool) :=
  {w : List V // Extension lt p w} × {w : List V // Extension lt (outside p) w}

def splitProduct (lt : V → V → Prop) (p : V → Bool) (w : PrefixFiber lt p) :
    SideWords lt p :=
  (⟨w.val.filter p,restrict_extension lt p w.val w.property.1⟩,
   ⟨w.val.filter (outside p),restrict_extension lt (outside p) w.val w.property.1⟩)

def joinProduct (lt : V → V → Prop) (p : V → Bool) (hi : Ideal lt p)
    (w : SideWords lt p) : PrefixFiber lt p := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := w
  have h := restrict_append lt p u v hu hv
  exact ⟨u++v,append_extension lt p hi u v hu hv,by simp [Prefix,h.1,h.2]⟩

theorem join_after_split (lt : V → V → Prop) (p : V → Bool) (hi : Ideal lt p)
    (w : PrefixFiber lt p) : joinProduct lt p hi (splitProduct lt p w) = w := by
  apply Subtype.ext
  exact w.property.2

theorem split_after_join (lt : V → V → Prop) (p : V → Bool) (hi : Ideal lt p)
    (w : SideWords lt p) : splitProduct lt p (joinProduct lt p hi w) = w := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := w
  have h := restrict_append lt p u v hu hv
  apply Prod.ext <;> apply Subtype.ext
  · exact h.1
  · exact h.2

theorem union_ideal (lt : V → V → Prop) (A T : V → Bool)
    (ha : Ideal lt A)
    (ht : ∀ a b, T a = true → A b = false → lt b a → T b = true) :
    Ideal lt (fun a => A a || T a) := by
  intro a b h hab
  simp only [Bool.or_eq_true] at h ⊢
  cases h with
  | inl h => exact Or.inl (ha a b h hab)
  | inr h =>
    cases hb : A b with
    | true => exact Or.inl rfl
    | false => exact Or.inr (ht a b h hb hab)

private theorem filter_append_of_split (p : V → Bool) (u v : List V)
    (hu : ∀ a ∈ u, p a = true) (hv : ∀ a ∈ v, p a = false) :
    Prefix p (u ++ v) := by
  have f := List.filter_eq_self.mpr hu
  have g : v.filter (outside p) = v := List.filter_eq_self.mpr (fun a ha => by simp [outside,hv a ha])
  have f' : u.filter (outside p) = [] := filter_none _ _ (fun a ha => by simp [outside,hu a ha])
  have g' := filter_none p v hv
  simp [Prefix,List.filter_append,f,g,f',g']

/-- All of A plus the selected first h exterior elements are literally a prefix. -/
theorem selected_prefix (A T : V → Bool) (h : Nat) (w : List V)
    (hb : Budget A h w) (nd : w.Nodup)
    (hs : ∀ a, T a = true ↔ a ∈ (w.filter (outside A)).take h) :
    Prefix (fun a => A a || T a) w := by
  let u := (split A h w).1
  let v := (split A h w).2
  have hj : u ++ v = w := split_join A h w
  have hf : u.filter (outside A) = (w.filter (outside A)).take h := split_outside_first A h w
  have hv : ∀ a ∈ v, A a = false := split_only_outside_suffix A h w hb
  have hn : (u ++ v).Nodup → ∀ a ∈ v, T a = false := by
    intro nd a ha
    cases he : T a with
    | false => rfl
    | true =>
      have hm := (hs a).mp he
      rw [← hf] at hm
      exact False.elim ((List.nodup_append.mp nd).2.2 a (List.mem_filter.mp hm).1 a ha rfl)
  rw [← hj]
  apply filter_append_of_split _ u v
  · intro a ha
    cases he : A a with
    | true => simp
    | false =>
      have hm := List.mem_filter.mpr ⟨ha, (complement A a).mpr he⟩
      rw [hf] at hm
      simp [(hs a).mpr hm]
  · intro a ha
    have no := hn (hj.symm ▸ nd) a ha
    simp [hv a ha,no]


private theorem factor_mem (a : V) (w : List V) (h : a ∈ w) : ∃ u v, w = u ++ a :: v := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    rcases List.mem_cons.mp h with he|ht
    · subst b
      exact ⟨[],w,rfl⟩
    · obtain ⟨u,v,e⟩ := ih ht
      exact ⟨b::u,v,congrArg (List.cons b) e⟩

private theorem perm_nodup_mem (u v : List V) (hu : u.Nodup) (hv : v.Nodup)
    (hm : ∀ a, a ∈ u ↔ a ∈ v) : u.Perm v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact List.Perm.nil
    | cons a v =>
      have bad := (hm a).mpr (by simp)
      simp at bad
  | cons a u ih =>
    obtain ⟨r,s,he⟩ := factor_mem a v ((hm a).mp (by simp))
    subst v
    have pm : (r ++ a :: s).Perm (a :: (r ++ s)) := List.perm_middle
    have n1 := List.nodup_cons.mp hu
    have n2 := List.nodup_cons.mp (pm.nodup_iff.mp hv)
    have eq : ∀ b, b ∈ u ↔ b ∈ r ++ s := by
      intro b
      have h := (hm b).trans pm.mem_iff
      by_cases e : b = a
      · subst b
        simp [n1.1,n2.1]
      · simpa [List.mem_cons,e] using h
    exact (List.Perm.cons a (ih _ n1.2 n2.2 eq)).trans pm.symm

def FirstExterior (A T : V → Bool) (h : Nat) (w : List V) : Prop :=
  ∀ a, T a = true ↔ a ∈ (w.filter (outside A)).take h

def FirstIdealFiber (lt : V → V → Prop) (A T : V → Bool) (h : Nat) :=
  {w : List V // Extension lt (fun _ => true) w ∧ FirstExterior A T h w}

def DegreeOn (A : V → Bool) (lt : V → V → Prop) (h : Nat) : Prop :=
  ∀ a, A a = true → ∀ w : List V, w.Nodup →
    (∀ b ∈ w, A b = false ∧ b ≠ a ∧ ¬ lt b a ∧ ¬ lt a b) → w.length ≤ h

theorem budget_on (A : V → Bool) (lt : V → V → Prop) (h : Nat) (w : List V)
    (ha : Ideal lt A) (hd : DegreeOn A lt h) (hw : Legal lt w) : Budget A h w := by
  intro p a q he ha'
  rw [he] at hw
  have pairs := List.pairwise_append.mp hw
  have hn : p.Nodup := pairs.1.imp (fun x => x.1)
  apply hd a ha' (p.filter (outside A)) (hn.filter _)
  intro b hb
  have hb' := List.mem_filter.mp hb
  have bc := pairs.2.2 b hb'.1 a (by simp)
  have bo := (complement A b).mp hb'.2
  refine ⟨bo,bc.1,?_,bc.2⟩
  intro rel
  have contra := ha a b ha' rel
  rw [bo] at contra
  contradiction

private theorem take_of_min_length (u v : List V) (h : Nat)
    (hs : u.length = min h (u++v).length) : (u++v).take h = u := by
  by_cases le : h ≤ u.length
  · rw [List.take_append_of_le_length le]
    apply List.take_of_length_le
    omega
  · have vl : v.length = 0 := by
      rw [List.length_append] at hs
      omega
    have ve : v = [] := List.length_eq_zero_iff.mp vl
    subst v
    simp only [List.append_nil]
    apply List.take_of_length_le
    omega

theorem append_first (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (disj : ∀ a, T a = true → A a = false)
    (b t : List V) (hb : b.Nodup) (ht : t.Nodup)
    (bm : ∀ a, a ∈ b ↔ A a = false)
    (tm : ∀ a, a ∈ t ↔ T a = true)
    (size : t.length = min h b.length) (u v : List V)
    (hu : Extension lt (fun a => A a || T a) u)
    (hv : Extension lt (outside (fun a => A a || T a)) v)
    (hi : Ideal lt (fun a => A a || T a)) :
    FirstExterior A T h (u++v) := by
  have eall := append_extension lt _ hi u v hu hv
  have bu : ∀ a, a ∈ (u++v).filter (outside A) ↔ a ∈ b := by
    intro a
    rw [List.mem_filter, bm a, complement]
    exact ⟨And.right, fun ha => ⟨(eall.2 a).mpr rfl,ha⟩⟩
  have tu : ∀ a, a ∈ u.filter (outside A) ↔ a ∈ t := by
    intro a
    rw [List.mem_filter,hu.2 a,tm a,complement,Bool.or_eq_true]
    constructor
    · intro ⟨inU,outA⟩
      rcases inU with ha|tt
      · rw [outA] at ha
        contradiction
      · exact tt
    · intro tt
      exact ⟨Or.inr tt,disj a tt⟩
  have bperm := perm_nodup_mem _ b ((eall.1.imp (fun x => x.1) : (u++v).Nodup).filter _) hb bu
  have tperm := perm_nodup_mem _ t ((hu.1.imp (fun x => x.1) : u.Nodup).filter _) ht tu
  have len : (u.filter (outside A)).length =
      min h ((u.filter (outside A)) ++ (v.filter (outside A))).length := by
    rw [tperm.length_eq, ← List.filter_append, bperm.length_eq]
    exact size
  intro a
  rw [List.filter_append,take_of_min_length _ _ h len,tu a,tm a]

def firstToProduct (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (w : FirstIdealFiber lt A T h) : SideWords lt (fun a => A a || T a) :=
  splitProduct lt _ ⟨w.val,w.property.1,
    selected_prefix A T h w.val (budget_on A lt h w.val ha hd w.property.1.1)
      (w.property.1.1.imp (fun x => x.1)) w.property.2⟩

def productToFirst (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (disj : ∀ a, T a = true → A a = false)
    (b t : List V) (hb : b.Nodup) (ht : t.Nodup)
    (bm : ∀ a, a ∈ b ↔ A a = false)
    (tm : ∀ a, a ∈ t ↔ T a = true)
    (size : t.length = min h b.length)
    (hi : Ideal lt (fun a => A a || T a))
    (w : SideWords lt (fun a => A a || T a)) : FirstIdealFiber lt A T h :=
  ⟨w.1.val ++ w.2.val, append_extension lt _ hi _ _ w.1.property w.2.property,
    append_first lt A T h disj b t hb ht bm tm size _ _ w.1.property w.2.property hi⟩

theorem first_roundtrip (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (disj : ∀ a, T a = true → A a = false)
    (b t : List V) (hb : b.Nodup) (ht : t.Nodup)
    (bm : ∀ a, a ∈ b ↔ A a = false)
    (tm : ∀ a, a ∈ t ↔ T a = true)
    (size : t.length = min h b.length)
    (hi : Ideal lt (fun a => A a || T a))
    (w : FirstIdealFiber lt A T h) :
    productToFirst lt A T h disj b t hb ht bm tm size hi
      (firstToProduct lt A T h ha hd w) = w := by
  apply Subtype.ext
  exact selected_prefix A T h w.val (budget_on A lt h w.val ha hd w.property.1.1)
    (w.property.1.1.imp (fun x => x.1)) w.property.2

theorem product_roundtrip (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (disj : ∀ a, T a = true → A a = false)
    (b t : List V) (hb : b.Nodup) (ht : t.Nodup)
    (bm : ∀ a, a ∈ b ↔ A a = false)
    (tm : ∀ a, a ∈ t ↔ T a = true)
    (size : t.length = min h b.length)
    (hi : Ideal lt (fun a => A a || T a))
    (w : SideWords lt (fun a => A a || T a)) :
    firstToProduct lt A T h ha hd
      (productToFirst lt A T h disj b t hb ht bm tm size hi w) = w := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := w
  have e := restrict_append lt _ u v hu hv
  apply Prod.ext <;> apply Subtype.ext
  · exact e.1
  · exact e.2

#print axioms selected_prefix
#print axioms first_roundtrip
#print axioms product_roundtrip


def productWords (xs ys : List (List V)) : List (List V) :=
  xs.flatMap (fun x => ys.map (fun y => x ++ y))

private theorem nodup_map_of_inj {X Y : Type} (f : X → Y) (xs : List X) (hn : xs.Nodup)
    (hi : ∀ a b, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2⟩
    intro hm
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
    exact hn.1 ((hi b a he) ▸ hb)

theorem product_nodup (lt : V → V → Prop) (p : V → Bool)
    (xs ys : List (List V)) (nx : xs.Nodup) (ny : ys.Nodup)
    (hx : ∀ x ∈ xs, Extension lt p x) (hy : ∀ y ∈ ys, Extension lt (outside p) y) :
    (productWords xs ys).Nodup := by
  induction xs with
  | nil => simp [productWords]
  | cons x xs ih =>
    rw [List.nodup_cons] at nx
    unfold productWords
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨nodup_map_of_inj _ ys ny (fun a b e => List.append_cancel_left e),
      ih nx.2 (fun a ha => hx a (by simp [ha])), ?_⟩
    intro a ha b hb e
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp ha
    obtain ⟨x',hx',hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨y',hy'',rfl⟩ := List.mem_map.mp hm
    have h1 := (restrict_append lt p x y (hx x (by simp)) (hy y hy')).1
    have h2 := (restrict_append lt p x' y' (hx x' (by simp [hx'])) (hy y' hy'')).1
    have ex : x = x' := h1.symm.trans ((congrArg (List.filter p) e).trans h2)
    exact nx.1 (ex.symm ▸ hx')

private theorem countP_map_fixed {X Y : Type} (f : X → Y) (ys : List X)
    (pred : Y → Bool) (b : Bool) (h : ∀ x ∈ ys, pred (f x) = b) :
    (ys.map f).countP pred = if b then ys.length else 0 := by
  induction ys with
  | nil => cases b <;> simp
  | cons y ys ih =>
    have hh := h y (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    cases b <;> simp [hh,ht]

theorem product_count (lt : V → V → Prop) (p : V → Bool)
    (xs ys : List (List V)) (stat : List V → Bool)
    (hx : ∀ x ∈ xs, Extension lt p x) (hy : ∀ y ∈ ys, Extension lt (outside p) y) :
    (productWords xs ys).countP (fun w => stat (w.filter p)) =
      xs.countP stat * ys.length := by
  induction xs with
  | nil => simp [productWords]
  | cons x xs ih =>
    have hh := hx x (by simp)
    have ht := ih (fun a ha => hx a (by simp [ha]))
    unfold productWords at *
    rw [List.flatMap_cons,List.countP_append,ht]
    rw [countP_map_fixed (fun y => x ++ y) ys (fun w => stat (w.filter p)) (stat x)
      (fun y hy' => congrArg stat (restrict_append lt p x y hh (hy y hy')).1)]
    cases e : stat x <;> simp [e,Nat.add_mul,Nat.add_comm]

theorem roster_factorization (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (disj : ∀ a, T a = true → A a = false)
    (b t : List V) (hb : b.Nodup) (ht : t.Nodup)
    (bm : ∀ a, a ∈ b ↔ A a = false)
    (tm : ∀ a, a ∈ t ↔ T a = true)
    (size : t.length = min h b.length)
    (hi : Ideal lt (fun a => A a || T a))
    (ws xs ys : List (List V)) (nw : ws.Nodup) (nx : xs.Nodup) (ny : ys.Nodup)
    (mw : ∀ w, w ∈ ws ↔ Extension lt (fun _ => true) w ∧ FirstExterior A T h w)
    (mx : ∀ x, x ∈ xs ↔ Extension lt (fun a => A a || T a) x)
    (my : ∀ y, y ∈ ys ↔ Extension lt (outside (fun a => A a || T a)) y) :
    ws.Perm (productWords xs ys) := by
  have nx' := fun a (ha : a ∈ xs) => (mx a).mp ha
  have ny' := fun a (ha : a ∈ ys) => (my a).mp ha
  apply perm_nodup_mem ws _ nw (product_nodup lt _ xs ys nx ny nx' ny')
  intro w
  constructor
  · intro hw
    obtain ⟨he,hf⟩ := (mw w).mp hw
    let cut := firstToProduct lt A T h ha hd ⟨w,he,hf⟩
    apply List.mem_flatMap.mpr
    refine ⟨cut.1.val,(mx _).mpr cut.1.property,List.mem_map.mpr ?_⟩
    refine ⟨cut.2.val,(my _).mpr cut.2.property,?_⟩
    exact congrArg Subtype.val
      (first_roundtrip lt A T h ha hd disj b t hb ht bm tm size hi ⟨w,he,hf⟩)
  · intro hw
    obtain ⟨x,hx,rest⟩ := List.mem_flatMap.mp hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp rest
    exact (mw (x++y)).mpr
      (productToFirst lt A T h disj b t hb ht bm tm size hi
        (⟨x,(mx x).mp hx⟩,⟨y,(my y).mp hy⟩)).property

theorem roster_statistic (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (disj : ∀ a, T a = true → A a = false)
    (b t : List V) (hb : b.Nodup) (ht : t.Nodup)
    (bm : ∀ a, a ∈ b ↔ A a = false)
    (tm : ∀ a, a ∈ t ↔ T a = true)
    (size : t.length = min h b.length)
    (hi : Ideal lt (fun a => A a || T a))
    (ws xs ys : List (List V)) (nw : ws.Nodup) (nx : xs.Nodup) (ny : ys.Nodup)
    (mw : ∀ w, w ∈ ws ↔ Extension lt (fun _ => true) w ∧ FirstExterior A T h w)
    (mx : ∀ x, x ∈ xs ↔ Extension lt (fun a => A a || T a) x)
    (my : ∀ y, y ∈ ys ↔ Extension lt (outside (fun a => A a || T a)) y)
    (stat : List V → Bool) :
    ws.countP (fun w => stat (w.filter (fun a => A a || T a))) =
      xs.countP stat * ys.length := by
  rw [(roster_factorization lt A T h ha hd disj b t hb ht bm tm size hi
    ws xs ys nw nx ny mw mx my).countP_eq]
  exact product_count lt _ xs ys stat (fun a ha => (mx a).mp ha) (fun a ha => (my a).mp ha)

#print axioms roster_factorization
#print axioms roster_statistic


/-- The first exterior set is determined by the extension, irrespective of the
order used to present that set. -/
theorem exterior_unique (A T U : V → Bool) (h : Nat) (w : List V)
    (ht : FirstExterior A T h w) (hu : FirstExterior A U h w) : T = U := by
  funext a
  have e := (ht a).trans (hu a).symm
  cases hT : T a <;> cases hU : U a <;> simp_all

private theorem flatMap_partition_nodup {K : Type} (ks : List K)
    (f : K → List (List V)) (nk : ks.Nodup)
    (nf : ∀ k ∈ ks, (f k).Nodup)
    (sep : ∀ a ∈ ks, ∀ b ∈ ks, ∀ w, w ∈ f a → w ∈ f b → a = b) :
    (ks.flatMap f).Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at nk
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨nf k (by simp), ih nk.2 (fun a ha => nf a (by simp [ha]))
      (fun a ha b hb w wa wb => sep a (by simp [ha]) b (by simp [hb]) w wa wb), ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    exact nk.1 ((sep k (by simp) b (by simp [hb]) x hx hy).symm ▸ hb)

private theorem flatMap_countP {K W : Type} (r : W → Bool) (ks : List K) (f : K → List W) :
    (ks.flatMap f).countP r = (ks.map (fun k => (f k).countP r)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [List.countP_append,ih]

theorem partition_count (lt : V → V → Prop) (A : V → Bool) (h : Nat)
    (all : List (List V)) (types : List (V → Bool)) (words : (V → Bool) → List (List V))
    (na : all.Nodup) (nt : types.Nodup)
    (all_exact : ∀ w, w ∈ all ↔ Extension lt (fun _ => true) w)
    (type_cover : ∀ w ∈ all, ∃ T ∈ types, FirstExterior A T h w)
    (fib_nd : ∀ T ∈ types, (words T).Nodup)
    (fib_exact : ∀ T ∈ types, ∀ w, w ∈ words T ↔
      Extension lt (fun _ => true) w ∧ FirstExterior A T h w)
    (stat : List V → Bool) :
    all.countP stat = (types.map (fun T => (words T).countP stat)).sum := by
  have nd := flatMap_partition_nodup types words nt fib_nd
    (fun a ha b hb w wa wb => exterior_unique A a b h w
      ((fib_exact a ha w).mp wa).2 ((fib_exact b hb w).mp wb).2)
  have perm := perm_nodup_mem all _ na nd (fun w => by
    constructor
    · intro hw
      obtain ⟨T,hT,hF⟩ := type_cover w hw
      exact List.mem_flatMap.mpr ⟨T,hT,(fib_exact T hT w).mpr ⟨(all_exact w).mp hw,hF⟩⟩
    · intro hw
      obtain ⟨T,hT,hw⟩ := List.mem_flatMap.mp hw
      exact (all_exact w).mpr ((fib_exact T hT w).mp hw).1)
  exact (perm.countP_eq stat).trans (flatMap_countP stat types words)

theorem interior_stat_unchanged (A T : V → Bool) (w : List V) :
    (w.filter (fun a => A a || T a)).filter A = w.filter A := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases e : A a <;> cases f : T a <;> simp [e,f,ih]

/-- Exact full-extension sum once the finite exterior types and their component
extension lists are enumerated without duplicates. All statistics on A share the
same tail multiplicity. In particular, the constant true predicate counts all
linear extensions. This is not a claim about the completeness of a particular
external cone optimizer's list of candidate types. -/
theorem final_weighted_count (lt : V → V → Prop) (A : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (all : List (List V)) (types : List (V → Bool))
    (words heads tails : (V → Bool) → List (List V))
    (b : List V) (t : (V → Bool) → List V)
    (na : all.Nodup) (nt : types.Nodup)
    (all_exact : ∀ w, w ∈ all ↔ Extension lt (fun _ => true) w)
    (type_cover : ∀ w ∈ all, ∃ T ∈ types, FirstExterior A T h w)
    (fib_nd : ∀ T ∈ types, (words T).Nodup)
    (fib_exact : ∀ T ∈ types, ∀ w, w ∈ words T ↔
      Extension lt (fun _ => true) w ∧ FirstExterior A T h w)
    (hb : b.Nodup) (bm : ∀ a, a ∈ b ↔ A a = false)
    (rosters : ∀ T ∈ types,
      (∀ a, T a = true → A a = false) ∧ (t T).Nodup ∧
      (∀ a, a ∈ t T ↔ T a = true) ∧ (t T).length = min h b.length ∧
      Ideal lt (fun a => A a || T a) ∧
      (heads T).Nodup ∧ (tails T).Nodup ∧
      (∀ x, x ∈ heads T ↔ Extension lt (fun a => A a || T a) x) ∧
      (∀ y, y ∈ tails T ↔ Extension lt (outside (fun a => A a || T a)) y))
    (stat : List V → Bool) :
    all.countP (fun w => stat (w.filter A)) =
      (types.map (fun T => (heads T).countP (fun u => stat (u.filter A)) *
        (tails T).length)).sum := by
  rw [partition_count lt A h all types words na nt all_exact type_cover fib_nd fib_exact]
  apply congrArg List.sum
  apply List.map_congr_left
  intro T hT
  obtain ⟨disj,ht,tm,size,hi,nx,ny,mx,my⟩ := rosters T hT
  have e := roster_statistic lt A T h ha hd disj b (t T) hb ht bm tm size hi
    (words T) (heads T) (tails T) (fib_nd T hT) nx ny (fib_exact T hT) mx my
    (fun u => stat (u.filter A))
  simp only [interior_stat_unchanged] at e
  exact e

#print axioms exterior_unique
#print axioms partition_count
#print axioms final_weighted_count


section FiniteRosters
variable [DecidableEq V]

def observed (A : V → Bool) (h : Nat) (w : List V) : List V :=
  (w.filter (outside A)).take h

def observedType (A : V → Bool) (h : Nat) (w : List V) (a : V) : Bool :=
  (observed A h w).contains a

theorem observed_type_exact (A : V → Bool) (h : Nat) (w : List V) :
    FirstExterior A (observedType A h w) h w := by
  intro a
  exact List.contains_iff_mem

theorem observed_ideal (lt : V → V → Prop) (A : V → Bool) (h : Nat)
    (ha : Ideal lt A) (w : List V) (hw : Extension lt (fun _ => true) w) :
    Ideal lt (fun a => A a || observedType A h w a) := by
  apply union_ideal lt A _ ha
  intro a b ht hb hab
  have haT := (observed_type_exact A h w a).mp ht
  let ws := w.filter (outside A)
  have hw' : Legal lt ws := hw.1.filter _
  have hb' : b ∈ ws := List.mem_filter.mpr ⟨(hw.2 b).mpr rfl,(complement A b).mpr hb⟩
  have pair : Legal lt (ws.take h ++ ws.drop h) := (List.take_append_drop h ws).symm ▸ hw'
  have hm : b ∈ ws.take h ∨ b ∈ ws.drop h :=
    List.mem_append.mp ((List.take_append_drop h ws).symm ▸ hb')
  apply (observed_type_exact A h w b).mpr
  cases hm with
  | inl hh => exact hh
  | inr hh => exact False.elim (((List.pairwise_append.mp pair).2.2 a haT b hh).2 hab)

omit [DecidableEq V] in
theorem observed_type_size (lt : V → V → Prop) (A : V → Bool) (h : Nat)
    (b w : List V) (bn : b.Nodup) (bm : ∀ a, a ∈ b ↔ A a = false)
    (hw : Extension lt (fun _ => true) w) :
    (observed A h w).Nodup ∧ (observed A h w).length = min h b.length := by
  have wn : (w.filter (outside A)).Nodup := (hw.1.imp (fun x => x.1) : w.Nodup).filter _
  have pm := perm_nodup_mem _ b wn bn (fun a => by
    rw [List.mem_filter,bm a,complement]
    exact ⟨And.right,fun ha => ⟨(hw.2 a).mpr rfl,ha⟩⟩)
  refine ⟨(List.take_sublist h _).nodup wn,?_⟩
  rw [observed,List.length_take,pm.length_eq]

def sameMembers (u v : List V) : Bool :=
  u.all (fun a => v.contains a) && v.all (fun a => u.contains a)

theorem same_members_iff (u v : List V) :
    sameMembers u v = true ↔ ∀ a, a ∈ u ↔ a ∈ v := by
  simp only [sameMembers,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun ⟨f,g⟩ a => ⟨f a,g a⟩,fun h => ⟨fun a => (h a).mp,fun a => (h a).mpr⟩⟩

def enumeratedFiber (A : V → Bool) (h : Nat) (all : List (List V)) (t : List V) :
    List (List V) := all.filter (fun w => sameMembers t (observed A h w))

theorem enumerated_fiber_exact (lt : V → V → Prop) (A T : V → Bool) (h : Nat)
    (all : List (List V)) (t : List V)
    (ae : ∀ w, w ∈ all ↔ Extension lt (fun _ => true) w)
    (te : ∀ a, a ∈ t ↔ T a = true) (w : List V) :
    w ∈ enumeratedFiber A h all t ↔ Extension lt (fun _ => true) w ∧ FirstExterior A T h w := by
  rw [enumeratedFiber,List.mem_filter,ae w,same_members_iff]
  exact and_congr_right (fun _ => ⟨fun h a => (te a).symm.trans (h a),
    fun h a => (te a).trans (h a)⟩)

/-- Full-extension product count using the actual filtered fibers, not a
caller-supplied list of fiber members. The finite type cover and exact component
extension enumerations are explicit independent inputs. -/
theorem full_enumerated_count (lt : V → V → Prop) (A : V → Bool) (h : Nat)
    (ha : Ideal lt A) (hd : DegreeOn A lt h)
    (all : List (List V)) (types : List (V → Bool))
    (heads tails : (V → Bool) → List (List V))
    (b : List V) (t : (V → Bool) → List V)
    (na : all.Nodup) (nt : types.Nodup)
    (all_exact : ∀ w, w ∈ all ↔ Extension lt (fun _ => true) w)
    (type_cover : ∀ w ∈ all, observedType A h w ∈ types)
    (hb : b.Nodup) (bm : ∀ a, a ∈ b ↔ A a = false)
    (rosters : ∀ T ∈ types,
      (∀ a, T a = true → A a = false) ∧ (t T).Nodup ∧
      (∀ a, a ∈ t T ↔ T a = true) ∧ (t T).length = min h b.length ∧
      Ideal lt (fun a => A a || T a) ∧
      (heads T).Nodup ∧ (tails T).Nodup ∧
      (∀ x, x ∈ heads T ↔ Extension lt (fun a => A a || T a) x) ∧
      (∀ y, y ∈ tails T ↔ Extension lt (outside (fun a => A a || T a)) y))
    (stat : List V → Bool) :
    all.countP (fun w => stat (w.filter A)) =
      (types.map (fun T => (heads T).countP (fun u => stat (u.filter A)) *
        (tails T).length)).sum := by
  apply final_weighted_count lt A h ha hd all types (fun T => enumeratedFiber A h all (t T))
    heads tails b t na nt all_exact _ _ _ hb bm rosters stat
  · intro w hw
    exact ⟨observedType A h w,type_cover w hw,observed_type_exact A h w⟩
  · intro T hT
    exact na.filter _
  · intro T hT
    exact enumerated_fiber_exact lt A T h all (t T) all_exact (rosters T hT).2.2.1

end FiniteRosters

#print axioms observed_ideal
#print axioms observed_type_size
#print axioms full_enumerated_count

end Peter.IdealPrefix
