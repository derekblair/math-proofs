import URMPostorderSeparator
import URMPostorderTerminalSplit

/-!
Group whole classes of a labeling constant on surviving edges.
Choose a color per class using the numerical split lemma. Classes
without surviving terminals have no bearing on the two loads.
-/
namespace URMSeparator.TerminalSearch

variable {α : Type} [DecidableEq α]

private theorem representatives (xs : List α) :
    ∃ ys : List α, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,eq⟩ := ih
    by_cases h : x ∈ ys
    · refine ⟨ys,nd,fun a => ?_⟩
      rw [List.mem_cons, ← eq]
      exact ⟨Or.inr, fun e => e.elim (fun ha => ha ▸ h) id⟩
    · exact ⟨x::ys,List.nodup_cons.mpr ⟨h,nd⟩,fun a => by simp [eq]⟩

private def weight (f : Nat → α) (D W : List Nat) (a : α) :=
  (W.filter fun y => decide (y ∉ D ∧ f y = a)).length

private def members (f : Nat → α) (D W : List Nat) (tags : List α) :=
  W.filter fun y => decide (y ∉ D ∧ f y ∈ tags)

private theorem members_iff {f : Nat → α} {D W : List Nat} {tags : List α} {x : Nat} :
    x ∈ members f D W tags ↔ x ∈ W ∧ x ∉ D ∧ f x ∈ tags := by
  simp [members]

private theorem cons_members (f : Nat → α) (D W : List Nat) (a : α)
    (tags : List α) (h : a ∉ tags) :
    weight f D W a + (members f D W tags).length = (members f D W (a::tags)).length := by
  induction W with
  | nil => simp [weight,members]
  | cons x xs ih =>
    unfold weight members at ih ⊢
    by_cases hd : x ∈ D
    · simpa [hd] using ih
    by_cases ha : f x = a
    · simp [hd,ha,h] at ih ⊢; omega
    by_cases hm : f x ∈ tags
    · simp [hd,ha,hm] at ih ⊢; omega
    · simpa [hd,ha,hm] using ih

private theorem measure (f : Nat → α) (D W : List Nat) {tags : List α} (nd : tags.Nodup) :
    load (weight f D W) tags = (members f D W tags).length := by
  induction tags with
  | nil =>
    have e : members f D W [] = [] := List.filter_eq_nil_iff.mpr (by simp)
    rw [e]
    rfl
  | cons a tags ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    rw [← cons_members f D W a tags n, ← ih t]
    simp [load]

/-- Any partition of the survivors into small classes that does
not split a surviving edge yields a feasible two-color certificate. -/
theorem of_classes {adj : Nat → Nat → Bool} {U W : List Nat} {k : Nat} {D : List Nat}
    (f : Nat → α) (hn : W.Nodup) (len : W.length = 3*k+1) (nd : D.Nodup)
    (sub : D ⊆ U) (sz : D.length ≤ k)
    (localEq : ∀ x ∈ U, ∀ y ∈ U, adj x y = true → x ∉ D → y ∉ D → f x = f y)
    (small : ∀ x ∈ W, x ∉ D → (W.filter fun y => decide (y ∉ D ∧ f y = f x)).length ≤ 2*k) :
    ∃ p, Valid adj U W k D p := by
  obtain ⟨tags,nt,eq⟩ := representatives ((W.filter fun x => decide (x ∉ D)).map f)
  have cover (x : Nat) (hx : x ∈ W) (hd : x ∉ D) : f x ∈ tags :=
    (eq _).mpr (List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true hd⟩,rfl⟩)
  have lo : 2*k < load (weight f D W) tags := by
    rw [measure f D W nt]
    have all : W ⊆ D ++ members f D W tags := by
      intro x hx
      by_cases hd : x ∈ D
      · exact List.mem_append_left _ hd
      · exact List.mem_append_right _ (members_iff.mpr ⟨hx,hd,cover x hx hd⟩)
    have := hn.length_le_of_subset all
    rw [List.length_append] at this
    omega
  have hi : load (weight f D W) tags ≤ 3*k+1 := by
    rw [measure f D W nt, ← len]
    exact List.length_filter_le _ _
  have each : ∀ a ∈ tags, weight f D W a ≤ 2*k := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((eq a).mp ha)
    obtain ⟨hx,hd⟩ := List.mem_filter.mp hx
    exact small x hx (of_decide_eq_true hd)
  obtain ⟨l,r,perm,_,hl,_,hr⟩ := URMSeparator.split _ k tags lo hi each
  obtain ⟨nl,nr,_⟩ := List.nodup_append.mp (perm.nodup_iff.mp nt)
  rw [measure f D W nl] at hl
  rw [measure f D W nr] at hr
  refine ⟨fun x => decide (f x ∈ l),nd,sub,sz,?_,?_⟩
  · intro b
    cases b
    · refine Nat.le_trans ((hn.sublist List.filter_sublist).length_le_of_subset ?_) hr
      intro x hx
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        decide_eq_false_iff_not] at hx
      obtain ⟨hx,hd,notLeft⟩ := hx
      have both := perm.mem_iff.mp (cover x hx hd)
      exact members_iff.mpr ⟨hx,hd,(List.mem_append.mp both).resolve_left notLeft⟩
    · refine Nat.le_trans ((hn.sublist List.filter_sublist).length_le_of_subset ?_) hl
      intro x hx
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
      exact members_iff.mpr hx
  · intro x hx y hy e dx dy
    simp only [localEq x hx y hy e dx dy]

end URMSeparator.TerminalSearch

#print axioms URMSeparator.TerminalSearch.of_classes
