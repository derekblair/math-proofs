module

public import D6.CNFCore_D6

/-!
# D6.LeafParamsD6

Pure-`Init` O(1) arithmetic validator and helpers for `CutsD6_*` and `LeavesD6_Data`:
- `validLeafParamsArithD6` and analytical `validLeafParamsD6_of_arith`
  (avoids kernel `maxRecDepth` from evaluating `cpairs`/`degLits` across 60-leaf shards)
- `natListLt` (`List.Lex (· < ·)`) irreflexivity & transitivity for `O(n)` `Nodup` proofs
  via `strictlySortedBy_nodup`
- `leafIdNatKey` and injectivity `leafIdNatKey_inj`
-/

namespace D6

@[expose] public section

private theorem filter_length_mono_mem {α : Type} {p q : α → Bool} {l : List α}
    (hpq : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    have hrest : ∀ y ∈ rest, p y = true → q y = true := fun y hy =>
      hpq y (List.mem_cons_of_mem _ hy)
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · have hq := hpq x List.mem_cons_self hp
      simp only [hp, hq, ↓reduceIte, List.length_cons]
      have := ih hrest; omega
    · rw [Bool.eq_false_iff.mpr hp]
      by_cases hq : q x = true
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := ih hrest; omega
      · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte]
        exact ih hrest

private theorem filter_bne_length_ge {l : List Nat} (hl : l.Nodup) (u : Nat) :
    l.length - 1 ≤ (l.filter (· != u)).length := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.length_cons, List.filter_cons]
    by_cases hxu : (x != u) = true
    · simp only [hxu, ↓reduceIte, List.length_cons]
      have hih := ih hl.2
      omega
    · have hxeq : x = u := by simpa using hxu
      subst hxeq
      have hall : rest.filter (· != x) = rest :=
        List.filter_eq_self.mpr fun y hy => bne_iff_ne.mpr fun heq => hl.1 (heq ▸ hy)
      simp only [hxu, Bool.false_eq_true, ↓reduceIte, hall]
      omega

private theorem list_nodup_filter (p : Nat → Bool) {l : List Nat} (hl : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.filter_cons]
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => hl.1 (List.mem_filter.mp hm).1, ih hl.2⟩
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
      exact ih hl.2

private theorem range_length_sub_ge_three (n u : Nat) :
    n - 3 ≤ ((List.range n).filter fun v => decide (2 ≤ v) && (v != u)).length := by
  have h1 : (List.range n).length - 1 ≤ ((List.range n).filter (· != 0)).length :=
    filter_bne_length_ge List.nodup_range 0
  have hnd1 := list_nodup_filter (· != 0) (List.nodup_range (n := n))
  have h2 := filter_bne_length_ge hnd1 1
  have hnd2 := list_nodup_filter (· != 1) hnd1
  have h3 := filter_bne_length_ge hnd2 u
  rw [List.filter_filter] at h2 h3
  rw [List.filter_filter] at h3
  have hmono : ((List.range n).filter (fun a => (a != u) && ((a != 1) && (a != 0)))).length ≤
      ((List.range n).filter fun v => decide (2 ≤ v) && (v != u)).length :=
    filter_length_mono_mem (fun v _ hv => by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hv ⊢
      omega)
  rw [List.length_range] at h1
  omega

private theorem range_add_split {a b : Nat} (hab : a ≤ b) :
    List.range b = List.range a ++ (List.range (b - a)).map (fun x => a + x) := by
  have h := List.range_add (n := a) (m := b - a)
  rw [show a + (b - a) = b by omega] at h
  exact h

private theorem cpairs_length_ge_21 {n r0 : Nat} (hn : 7 ≤ n) (hr0 : 6 ≤ r0) :
    21 ≤ (cpairs n r0).length := by
  unfold cpairs
  rw [range_add_split hr0, List.flatMap_append, List.length_append]
  have h6 : 21 ≤
      ((List.range 6).flatMap fun u => (List.range (n - (u + 1))).map fun d => (u, u + 1 + d)).length := by
    simp only [List.range_succ, List.range_zero, List.nil_append,
      List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, List.length_range]
    omega
  omega

private theorem degLits_length_ge {n r0 u : Nat} (hr0 : 6 ≤ r0) (hle : r0 ≤ n) :
    max 1 (r0 - 6) ≤ (degLits n r0 u).length := by
  unfold degLits
  rw [List.length_map]
  by_cases hu2 : u < 2
  · have hmono : ((List.range r0).filter (· != u)).length ≤
        ((List.range r0).filter fun v =>
          v != u && !((u < 2 && r0 ≤ v) || (v < 2 && r0 ≤ u))).length :=
      filter_length_mono_mem fun v hv hne => by
        rw [List.mem_range] at hv
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
          Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact ⟨hne, Or.inr (by omega), Or.inr (by omega)⟩
    have hge := filter_bne_length_ge (l := List.range r0) List.nodup_range u
    rw [List.length_range] at hge
    rw [range_add_split hle, List.filter_append, List.length_append]
    omega
  · have hmono : ((List.range n).filter fun v => decide (2 ≤ v) && (v != u)).length ≤
        ((List.range n).filter fun v =>
          v != u && !((u < 2 && r0 ≤ v) || (v < 2 && r0 ≤ u))).length :=
      filter_length_mono_mem fun v _ hv => by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hv ⊢
        exact ⟨hv.2, Or.inl (by omega), Or.inl (by omega)⟩
    have hge := range_length_sub_ge_three n u
    omega

def validLeafParamsArithD6 (leaf : LeafD6) : Bool :=
  decide (6 ≤ leaf.r0 ∧ leaf.r0 ≤ leaf.n ∧ 7 ≤ leaf.n) &&
  match leaf.mode with
  | .unsplit => true
  | .light k11 k10 k01 _ => decide (2 + k11 + k10 + k01 ≤ leaf.n)
  | .r12Light => decide (leaf.r0 = 12)

theorem validLeafParamsD6_of_arith {leaf : LeafD6}
    (h : validLeafParamsArithD6 leaf = true) : ValidLeafParamsD6 6 21 leaf := by
  unfold validLeafParamsArithD6 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hr0, hle, hn7⟩, hmode⟩
  refine ⟨by omega, hle, cpairs_length_ge_21 hn7 hr0, ?_⟩
  cases hm : leaf.mode with
  | unsplit => trivial
  | light k11 k10 k01 useT2m =>
    rw [hm] at hmode
    simp only [decide_eq_true_eq] at hmode
    exact ⟨hmode, fun u _ => degLits_length_ge hr0 hle⟩
  | r12Light =>
    rw [hm] at hmode
    simp only [decide_eq_true_eq] at hmode
    refine ⟨by omega, hmode, fun u _ => ?_⟩
    have := degLits_length_ge (n := leaf.n) (r0 := 12) (u := u) (by omega) (by omega)
    omega

def natListLt (a b : List Nat) : Prop := List.Lex (· < ·) a b

instance : DecidableRel natListLt :=
  fun a b => inferInstanceAs (Decidable (List.Lex (· < ·) a b))

theorem natListLt_irrefl (a : List Nat) : ¬ natListLt a a := by
  have aux : ∀ x y : List Nat, x = y → ¬ List.Lex (· < ·) x y := by
    intro x y hxy h
    induction h with
    | nil => contradiction
    | rel hlt => cases hxy; exact Nat.lt_irrefl _ hlt
    | cons _ ih => injection hxy with _ htl; exact ih htl
  exact aux a a rfl

theorem natListLt_trans (a b c : List Nat) (hab : natListLt a b) (hbc : natListLt b c) :
    natListLt a c := by
  unfold natListLt at hab hbc ⊢
  induction hab generalizing c with
  | nil =>
    cases hbc with
    | rel _ => exact List.Lex.nil
    | cons _ => exact List.Lex.nil
  | rel h1 =>
    cases hbc with
    | rel h2 => exact List.Lex.rel (Nat.lt_trans h1 h2)
    | cons _ => exact List.Lex.rel h1
  | cons _ ih =>
    cases hbc with
    | rel h2 => exact List.Lex.rel h2
    | cons hbc' => exact List.Lex.cons (ih _ hbc')

def leafIdNatKey (leaf : LeafD6) : List Nat :=
  (leafIdD6 leaf).toList.map Char.toNat

private theorem char_toNat_inj {a b : Char} (h : a.toNat = b.toNat) : a = b := by
  rcases a with ⟨⟨va⟩, _⟩
  rcases b with ⟨⟨vb⟩, _⟩
  simp only [Char.toNat, UInt32.toNat] at h
  have hv : va = vb := BitVec.eq_of_toNat_eq h
  subst hv
  rfl

private theorem list_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    {xs ys : List α} (h : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hf x y h.1, ih h.2]

theorem leafIdNatKey_inj {a b : LeafD6} (h : leafIdNatKey a = leafIdNatKey b) :
    leafIdD6 a = leafIdD6 b := by
  unfold leafIdNatKey at h
  have hchar : (leafIdD6 a).toList = (leafIdD6 b).toList :=
    list_map_inj (fun _ _ => char_toNat_inj) h
  rw [← String.ofList_toList (s := leafIdD6 a), ← String.ofList_toList (s := leafIdD6 b), hchar]

def specId (s : Nat × Nat × LeafModeD6) : String :=
  leafIdD6 ⟨s.1, s.2.1, s.2.2, []⟩

def specKey (s : Nat × Nat × LeafModeD6) : List Nat :=
  leafKeyD6 ⟨s.1, s.2.1, s.2.2, []⟩

theorem specKey_inj {a b : Nat × Nat × LeafModeD6} (h : specKey a = specKey b) : a = b := by
  rcases a with ⟨n₁, r₁, m₁⟩
  rcases b with ⟨n₂, r₂, m₂⟩
  cases m₁ with
  | unsplit =>
    cases m₂ with
    | unsplit =>
      simp only [specKey, leafKeyD6, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩; rfl
    | light _ _ _ _ => simp [specKey, leafKeyD6] at h
    | r12Light => simp [specKey, leafKeyD6] at h
  | light k11 k10 k01 t1 =>
    cases m₂ with
    | unsplit => simp [specKey, leafKeyD6] at h
    | light b11 b10 b01 t2 =>
      simp only [specKey, leafKeyD6, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _, rfl, rfl, rfl, ht⟩
      cases t1 <;> cases t2 <;> simp at ht <;> rfl
    | r12Light => simp [specKey, leafKeyD6] at h
  | r12Light =>
    cases m₂ with
    | unsplit => simp [specKey, leafKeyD6] at h
    | light _ _ _ _ => simp [specKey, leafKeyD6] at h
    | r12Light =>
      simp only [specKey, leafKeyD6, List.cons.injEq] at h
      rcases h with ⟨rfl, rfl, _⟩; rfl

private theorem list_append_sep_inj {a₁ a₂ b₁ b₂ : List Char} {sep : Char}
    (ha₁ : sep ∉ a₁) (ha₂ : sep ∉ a₂)
    (h : a₁ ++ sep :: b₁ = a₂ ++ sep :: b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
    cases a₂ with
    | nil => simpa using h
    | cons y ys =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ List.mem_cons_self) ha₂
  | cons x xs ih =>
    cases a₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1.symm ▸ List.mem_cons_self) ha₁
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      have hsub := ih (fun hm => ha₁ (List.mem_cons_of_mem _ hm))
        (fun hm => ha₂ (List.mem_cons_of_mem _ hm)) h.2
      rw [h.1, hsub.1]
      exact ⟨rfl, hsub.2⟩

private theorem toDigits_inj {a b : Nat} (h : Nat.toDigits 10 a = Nat.toDigits 10 b) : a = b := by
  have h1 := congrArg (fun l => Nat.ofDigitChars 10 l 0) h
  simpa using h1

private theorem lit_n_toList : (toString ("n" : String)).toList = ['n'] := by decide
private theorem lit_r_toList : (toString ("_r" : String)).toList = ['_', 'r'] := by decide
private theorem lit_u_toList : (toString ("_" : String)).toList = ['_'] := by decide
private theorem lit_p_toList : (toString ("_p" : String)).toList = ['_', 'p'] := by decide
private theorem lit_us_toList :
    (toString ("_unsplit_t1" : String)).toList = ['_','u','n','s','p','l','i','t','_','t','1'] := by decide
private theorem lit_r12_toList :
    (toString ("_r12light" : String)).toList = ['_','r','1','2','l','i','g','h','t'] := by decide
private theorem lit_t2m_toList : (toString ("t2m" : String)).toList = ['t','2','m'] := by decide
private theorem lit_not2m_toList : (toString ("not2m" : String)).toList = ['n','o','t','2','m'] := by decide

private theorem specId_toList_unsplit (n r0 : Nat) :
    (specId (n, r0, .unsplit)).toList =
      'n' :: (Nat.toDigits 10 n ++ '_' :: 'r' :: (Nat.toDigits 10 r0 ++
        ['_','u','n','s','p','l','i','t','_','t','1'])) := by
  unfold specId leafIdD6
  simp only [String.toList_append, Nat.toList_repr, Nat.toString_eq_repr,
    lit_n_toList, lit_r_toList, lit_us_toList, List.cons_append, List.nil_append, List.append_assoc]

private theorem specId_toList_r12 (n r0 : Nat) :
    (specId (n, r0, .r12Light)).toList =
      'n' :: (Nat.toDigits 10 n ++ '_' :: 'r' :: (Nat.toDigits 10 r0 ++
        ['_','r','1','2','l','i','g','h','t'])) := by
  unfold specId leafIdD6
  simp only [String.toList_append, Nat.toList_repr, Nat.toString_eq_repr,
    lit_n_toList, lit_r_toList, lit_r12_toList, List.cons_append, List.nil_append, List.append_assoc]

private theorem specId_toList_light (n r0 k11 k10 k01 : Nat) (t : Bool) :
    (specId (n, r0, .light k11 k10 k01 t)).toList =
      'n' :: (Nat.toDigits 10 n ++ '_' :: 'r' :: (Nat.toDigits 10 r0 ++
        '_' :: 'p' :: (Nat.toDigits 10 k11 ++ '_' :: (Nat.toDigits 10 k10 ++
          '_' :: (Nat.toDigits 10 k01 ++ '_' :: (if t then ['t','2','m'] else ['n','o','t','2','m'])))))) := by
  unfold specId leafIdD6
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte, String.toList_append, Nat.toList_repr, Nat.toString_eq_repr,
      lit_n_toList, lit_r_toList, lit_p_toList, lit_u_toList, lit_not2m_toList,
      List.cons_append, List.nil_append, List.append_assoc]
  · simp only [↓reduceIte, String.toList_append, Nat.toList_repr, Nat.toString_eq_repr,
      lit_n_toList, lit_r_toList, lit_p_toList, lit_u_toList, lit_t2m_toList,
      List.cons_append, List.nil_append, List.append_assoc]

theorem specId_inj {a b : Nat × Nat × LeafModeD6} (h : specId a = specId b) : a = b := by
  have hl := congrArg String.toList h
  rcases a with ⟨n₁, r₁, m₁⟩
  rcases b with ⟨n₂, r₂, m₂⟩
  have hpref : ∀ n₁ r₁ rest₁ n₂ r₂ rest₂,
      'n' :: (Nat.toDigits 10 n₁ ++ '_' :: 'r' :: (Nat.toDigits 10 r₁ ++ '_' :: rest₁)) =
      'n' :: (Nat.toDigits 10 n₂ ++ '_' :: 'r' :: (Nat.toDigits 10 r₂ ++ '_' :: rest₂)) →
      n₁ = n₂ ∧ r₁ = r₂ ∧ rest₁ = rest₂ := by
    intro n₁ r₁ rest₁ n₂ r₂ rest₂ heq
    injection heq with _ heq1
    obtain ⟨hdn, heq2⟩ := list_append_sep_inj
      (Nat.underscore_not_in_toDigits) (Nat.underscore_not_in_toDigits) heq1
    injection heq2 with _ heq3
    obtain ⟨hdr, hrest⟩ := list_append_sep_inj
      (Nat.underscore_not_in_toDigits) (Nat.underscore_not_in_toDigits) heq3
    exact ⟨toDigits_inj hdn, toDigits_inj hdr, hrest⟩
  cases m₁ <;> cases m₂
  · rw [specId_toList_unsplit, specId_toList_unsplit] at hl
    obtain ⟨rfl, rfl, _⟩ := hpref _ _ _ _ _ _ hl; rfl
  · rw [specId_toList_unsplit, specId_toList_light] at hl
    obtain ⟨_, _, hbad⟩ := hpref _ _ _ _ _ _ hl; simp at hbad
  · rw [specId_toList_unsplit, specId_toList_r12] at hl
    obtain ⟨_, _, hbad⟩ := hpref _ _ _ _ _ _ hl; simp at hbad
  · rw [specId_toList_light, specId_toList_unsplit] at hl
    obtain ⟨_, _, hbad⟩ := hpref _ _ _ _ _ _ hl; simp at hbad
  · rename_i a1 a2 a3 t1 b1 b2 b3 t2
    rw [specId_toList_light, specId_toList_light] at hl
    obtain ⟨rfl, rfl, hrest⟩ := hpref _ _ _ _ _ _ hl
    injection hrest with _ h1
    obtain ⟨hk1, h2⟩ := list_append_sep_inj
      (Nat.underscore_not_in_toDigits) (Nat.underscore_not_in_toDigits) h1
    obtain ⟨hk2, h3⟩ := list_append_sep_inj
      (Nat.underscore_not_in_toDigits) (Nat.underscore_not_in_toDigits) h2
    obtain ⟨hk3, ht⟩ := list_append_sep_inj
      (Nat.underscore_not_in_toDigits) (Nat.underscore_not_in_toDigits) h3
    rw [toDigits_inj hk1, toDigits_inj hk2, toDigits_inj hk3]
    cases t1 <;> cases t2 <;> simp at ht <;> rfl
  · rw [specId_toList_light, specId_toList_r12] at hl
    obtain ⟨_, _, hbad⟩ := hpref _ _ _ _ _ _ hl; simp at hbad
  · rw [specId_toList_r12, specId_toList_unsplit] at hl
    obtain ⟨_, _, hbad⟩ := hpref _ _ _ _ _ _ hl; simp at hbad
  · rw [specId_toList_r12, specId_toList_light] at hl
    obtain ⟨_, _, hbad⟩ := hpref _ _ _ _ _ _ hl; simp at hbad
  · rw [specId_toList_r12, specId_toList_r12] at hl
    obtain ⟨rfl, rfl, _⟩ := hpref _ _ _ _ _ _ hl; rfl

theorem list_nodup_of_map_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hyx⟩
    exact hl.1 (hinj y x hyx ▸ hy)

def strictlySortedAdj {α : Type} (lt : α → α → Prop) [DecidableRel lt] : List (List α) → Bool
  | [] => true
  | [_] => true
  | xs :: ys :: rest =>
    (match xs.getLast?, ys.head? with
     | some a, some b => decide (lt a b)
     | _, _ => true) && strictlySortedAdj lt (ys :: rest)

private theorem strictlySortedBy_append {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    {xs ys : List α} (hxs : strictlySortedBy lt xs = true) (hys : strictlySortedBy lt ys = true)
    (hbr : (match xs.getLast?, ys.head? with
      | some a, some b => decide (lt a b)
      | _, _ => true) = true) :
    strictlySortedBy lt (xs ++ ys) = true := by
  induction xs with
  | nil => simpa using hys
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => simp [strictlySortedBy]
      | cons y ys' =>
        simp only [List.getLast?_singleton, List.head?_cons, decide_eq_true_eq] at hbr
        simp only [List.cons_append, List.nil_append, strictlySortedBy, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hbr, hys⟩
    | cons z zs =>
      simp only [strictlySortedBy, Bool.and_eq_true, decide_eq_true_eq] at hxs
      have hbr' : (match (z :: zs).getLast?, ys.head? with
          | some a, some b => decide (lt a b) | _, _ => true) = true := by
        simpa [List.getLast?_cons_cons] using hbr
      simp only [List.cons_append, strictlySortedBy, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hxs.1, ih hxs.2 hbr'⟩

private theorem getLast?_append_ne_nil {α : Type} {xs ys : List α} (hys : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  cases ys with
  | nil => exact absurd rfl hys
  | cons y ys' =>
    induction xs with
    | nil => simp
    | cons x rest ih =>
      rcases rest with _ | ⟨z, zs⟩
      · simp
      · simpa [List.cons_append, List.getLast?_cons_cons] using ih

private theorem head?_append_ne_nil {α : Type} {ys zs : List α}
    (hys : ys ≠ []) : (ys ++ zs).head? = ys.head? := by
  cases ys with
  | nil => exact absurd rfl hys
  | cons y ys' => simp

theorem strictlySortedBy_flatten {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (xss : List (List α))
    (hmem : ∀ xs ∈ xss, xs ≠ [] ∧ strictlySortedBy lt xs = true)
    (hadj : strictlySortedAdj lt xss = true) :
    strictlySortedBy lt xss.flatten = true := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    have hxs := hmem xs List.mem_cons_self
    have hrest : ∀ ys ∈ rest, ys ≠ [] ∧ strictlySortedBy lt ys = true :=
      fun ys hy => hmem ys (List.mem_cons_of_mem _ hy)
    cases rest with
    | nil => simpa using hxs.2
    | cons ys rest' =>
      simp only [strictlySortedAdj, Bool.and_eq_true] at hadj
      have hys_ne : ys ≠ [] := (hmem ys (List.mem_cons_of_mem _ List.mem_cons_self)).1
      have htail := ih hrest hadj.2
      simp only [List.flatten_cons]
      refine strictlySortedBy_append hxs.2 htail ?_
      rw [head?_append_ne_nil hys_ne]
      exact hadj.1

theorem list_nodup_of_map {α β : Type} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩

end

end D6
