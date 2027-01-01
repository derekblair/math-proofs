import URMPostorderSeparator

/-!
Ordinary binary bag trees with natural vertex names. The natural carried
at each node is available for accounting and does not affect validity.
The bag bound counts vertices, i.e. it is one more than the width.
-/
namespace URMSeparator

abbrev Bags := Tree (List Nat)
abbrev Adj := Nat → Nat → Bool

namespace Tree

def root : Bags → List Nat
  | .empty => []
  | .bag s _ _ _ => s

def verts : Bags → List Nat
  | .empty => []
  | .bag s _ l r => s ++ (l.verts ++ r.verts)

def covers : Bags → Nat → Nat → Prop
  | .empty, _, _ => False
  | .bag s _ l r, x, y => (x ∈ s ∧ y ∈ s) ∨ l.covers x y ∨ r.covers x y

/-- A vertex shared across a child edge occurs in both endpoint bags. -/
def link (s : List Nat) (l r : Bags) : Prop :=
  ∀ x ∈ l.verts, x ∈ s ∨ x ∈ r.verts → x ∈ s ∧ x ∈ l.root

theorem link_empty (s : List Nat) (r : Bags) : link s .empty r := by
  simp [link,verts]

def Good (k : Nat) : Bags → Prop
  | .empty => True
  | .bag s _ l r => s.length ≤ k ∧ l.Good k ∧ r.Good k ∧ link s l r ∧ link s r l

/-- A witness may contain vertices outside the current induced graph. -/
structure Witness (adj : Adj) (U : List Nat) (k : Nat) (d : Bags) : Prop where
  good : d.Good k
  vertices : U ⊆ d.verts
  edges : ∀ x ∈ U, ∀ y ∈ U, adj x y = true → d.covers x y

variable {adj : Adj} {U V W s : List Nat} {k z x y : Nat} {d l r : Bags}

theorem Witness.restrict (h : Witness adj U k d) (sub : V ⊆ U) : Witness adj V k d :=
  ⟨h.good,sub.trans h.vertices,fun x a y b => h.edges x (sub a) y (sub b)⟩

theorem covers.ends (h : d.covers x y) : x ∈ d.verts ∧ y ∈ d.verts := by
  induction d with
  | empty => contradiction
  | bag s z l r il ir =>
    simp only [verts,List.mem_append]
    rcases h with a|b|c
    · exact ⟨.inl a.1,.inl a.2⟩
    · exact ⟨.inr (.inl (il b).1),.inr (.inl (il b).2)⟩
    · exact ⟨.inr (.inr (ir c).1),.inr (.inr (ir c).2)⟩

/-- Edges incident to a vertex internal to this subtree are covered
here, even though edges incident only to its root might be covered above. -/
def Local (adj : Adj) (U : List Nat) (d : Bags) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, (adj x y = true ∨ adj y x = true) →
    x ∈ d.verts → x ∉ d.root → d.covers x y ∨ d.covers y x

theorem Witness.local_edges (w : Witness adj U k d) : Local adj U d := by
  intro x a y b edge _ _
  exact edge.imp (w.edges x a y b) (w.edges y b x a)

private theorem Local.descend (h : Local adj U (.bag s z l r)) (e : link s l r) :
    Local adj U l := by
  intro x a y b edge xl outside
  have no : ¬(x ∈ s ∨ x ∈ r.verts) := fun v => outside (e _ xl v).2
  have xs : x ∉ s := fun m => no (.inl m)
  have xr : x ∉ r.verts := fun m => no (.inr m)
  have inside : x ∈ (bag s z l r).verts := by simp [verts,xl]
  rcases h x a y b edge inside xs with (u|v|w)|(u|v|w)
  · exact False.elim (xs u.1)
  · exact .inl v
  · exact False.elim (xr w.ends.1)
  · exact False.elim (xs u.2)
  · exact .inr v
  · exact False.elim (xr w.ends.2)

theorem Local.swap (h : Local adj U (.bag s z l r)) : Local adj U (.bag s z r l) := by
  simpa only [Local,root,verts,List.mem_append,covers,or_comm (a := _ ∈ r.verts),
    or_comm (a := r.covers _ _)] using h

private theorem Local.closed (h : Local adj U (.bag s z l r)) (e : link s l r)
    (a : x ∈ U) (b : y ∈ U) (edge : adj x y = true ∨ adj y x = true)
    (xl : x ∈ l.verts) (xs : x ∉ s) : y ∈ l.verts := by
  have inside : x ∈ (bag s z l r).verts := by simp [verts,xl]
  have xr : x ∉ r.verts := fun m => xs (e _ xl (.inr m)).1
  rcases h x a y b edge inside xs with (u|v|w)|(u|v|w)
  · exact False.elim (xs u.1)
  · exact v.ends.2
  · exact False.elim (xr w.ends.1)
  · exact False.elim (xs u.2)
  · exact v.ends.1
  · exact False.elim (xr w.ends.2)

def hit (W : List Nat) (d : Bags) := W.filter fun x => decide (x ∈ d.verts)

/-- Descend through a heavy child, measuring terminals by occurrence.
No assignment or uniqueness assumption on repeated bag occurrences is
needed. At the stopping node, fewer than k+1 terminals are outside. -/
theorem heavy (g : d.Good k) (h : Local adj U d) (big : 2*k < (hit W d).length) :
    ∃ s z l r, (bag s z l r).Good k ∧ Local adj U (.bag s z l r) ∧
      2*k < (hit W (.bag s z l r)).length ∧
      (hit W l).length ≤ 2*k ∧ (hit W r).length ≤ 2*k := by
  induction d with
  | empty =>
    have e : hit W empty = [] := List.filter_eq_nil_iff.mpr (by simp [verts])
    simp [e] at big
  | bag s z l r il ir =>
    by_cases a : 2*k < (hit W l).length
    · exact il g.2.1 (h.descend g.2.2.2.1) a
    by_cases b : 2*k < (hit W r).length
    · exact ir g.2.2.1 (h.swap.descend g.2.2.2.2) b
    exact ⟨s,z,l,r,g,h,big,by omega,by omega⟩

def side (l r : Bags) (x : Nat) : Bool × Bool :=
  (decide (x ∈ l.verts),decide (x ∈ r.verts))

theorem constant_side (g : (bag s z l r).Good k) (h : Local adj U (.bag s z l r))
    (a : x ∈ U) (b : y ∈ U) (edge : adj x y = true) (xs : x ∉ s) (ys : y ∉ s) :
    side l r x = side l r y := by
  have eq : x ∈ l.verts ↔ y ∈ l.verts :=
    ⟨fun m => h.closed g.2.2.2.1 a b (.inl edge) m xs,
     fun m => h.closed g.2.2.2.1 b a (.inr edge) m ys⟩
  have eq' : x ∈ r.verts ↔ y ∈ r.verts :=
    ⟨fun m => h.swap.closed g.2.2.2.2 a b (.inl edge) m xs,
     fun m => h.swap.closed g.2.2.2.2 b a (.inr edge) m ys⟩
  simp [side,eq,eq']

end Tree
end URMSeparator

#print axioms URMSeparator.Tree.Witness.restrict
#print axioms URMSeparator.Tree.heavy
#print axioms URMSeparator.Tree.constant_side
