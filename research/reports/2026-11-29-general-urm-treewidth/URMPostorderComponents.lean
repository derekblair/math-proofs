import URMPostorderColor
import URMPostorderTerminalSearch

/-!
The decision criterion in terms of ordinary components of the
induced graph after deletion. Neither the search nor its test for
failure takes components, colors, or a tree decomposition as input.
-/
namespace URMSeparator.TerminalSearch

/-- Undirected connectivity on U minus D, extended by isolated
points elsewhere. The edge constructor accepts either input
orientation since one can always reverse the resulting walk. -/
inductive Connected (adj : Nat → Nat → Bool) (U D : List Nat) : Nat → Nat → Prop where
  | refl (x : Nat) : Connected adj U D x x
  | edge {x y} : x ∈ U → y ∈ U → adj x y = true → x ∉ D → y ∉ D → Connected adj U D x y
  | symm {x y} : Connected adj U D x y → Connected adj U D y x
  | trans {x y z} : Connected adj U D x y → Connected adj U D y z → Connected adj U D x z

/-- At most 2k distinct surviving terminals in any single component. -/
structure Balanced (adj : Nat → Nat → Bool) (U W : List Nat) (k : Nat) (D : List Nat) : Prop where
  nodup : D.Nodup
  sub : D ⊆ U
  size : D.length ≤ k
  small : ∀ x ∈ U, x ∉ D → ∀ ts : List Nat, ts.Nodup → ts ⊆ W →
    (∀ y ∈ ts, y ∉ D ∧ Connected adj U D x y) → ts.length ≤ 2*k

variable {adj : Nat → Nat → Bool} {U W D : List Nat} {k x y : Nat} {p : Nat → Bool}

theorem Connected.color (c : Connected adj U D x y) (v : Valid adj U W k D p) :
    p x = p y := by
  induction c with
  | refl => rfl
  | edge hx hy e dx dy => exact v.agree _ hx _ hy e dx dy
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

theorem Valid.balanced (v : Valid adj U W k D p) : Balanced adj U W k D := by
  refine ⟨v.nodup,v.sub,v.size,?_⟩
  intro x _ _ ts nd sub same
  refine Nat.le_trans (nd.length_le_of_subset ?_) (v.balance (p x))
  intro y hy
  obtain ⟨live,c⟩ := same y hy
  exact List.mem_filter.mpr ⟨sub hy,by simp [live,c.color v]⟩

theorem Balanced.color (v : Balanced adj U W k D) (hw : W ⊆ U) (hn : W.Nodup)
    (len : W.length = 3*k+1) : ∃ p, Valid adj U W k D p := by
  letI := Classical.typeDecidableEq (Nat → Prop)
  refine of_classes (Connected adj U D) hn len v.nodup v.sub v.size ?_ ?_
  · intro x hx y hy e dx dy
    have c : Connected adj U D x y := .edge hx hy e dx dy
    exact funext fun _ => propext ⟨c.symm.trans, c.trans⟩
  · intro x hx dx
    apply v.small x (hw hx) dx _ (hn.sublist List.filter_sublist)
    · exact fun _ h => (List.mem_filter.mp h).1
    · intro y hy
      obtain ⟨dy,eq⟩ := of_decide_eq_true (List.mem_filter.mp hy).2
      exact ⟨dy,by rw [← eq]; exact .refl y⟩

theorem result (hu : U.Nodup) (hw : W ⊆ U) (h : search adj U W k = some (D,p)) :
    Balanced adj U W k D := (found hu hw h).balanced

theorem decision (adj : Nat → Nat → Bool) (hu : U.Nodup) (hw : W ⊆ U)
    (hn : W.Nodup) (len : W.length = 3*k+1) :
    search adj U W k ≠ none ↔ ∃ D, Balanced adj U W k D := by
  constructor
  · intro h
    cases e : search adj U W k with
    | none => exact False.elim (h e)
    | some z => exact ⟨z.1,result hu hw e⟩
  · rintro ⟨D,v⟩ e
    obtain ⟨p,b⟩ := v.color hw hn len
    exact failed hu hw e b

end URMSeparator.TerminalSearch

#print axioms URMSeparator.TerminalSearch.Connected.color
#print axioms URMSeparator.TerminalSearch.Valid.balanced
#print axioms URMSeparator.TerminalSearch.Balanced.color
#print axioms URMSeparator.TerminalSearch.result
#print axioms URMSeparator.TerminalSearch.decision
