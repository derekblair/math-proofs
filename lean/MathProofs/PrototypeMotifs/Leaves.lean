import MathProofs.PrototypeMotifs.Layout

namespace PrototypeMotifs
open Finset
variable {B V : Type}

namespace Tree
variable (T : Tree B) (parent : V → B)

def fromLeaf : B ⊕ V → B
  | .inl b => b
  | .inr x => parent x

def above : B ⊕ V → B ⊕ V → Prop
  | .inl b, d => T.up b (fromLeaf parent d)
  | .inr x, d => d = .inr x

def level : B ⊕ V → ℕ
  | .inl i => T.depth i
  | .inr x => T.depth (parent x) + 1

def extend : Tree (B ⊕ V) where
  up := T.above parent
  depth := T.level parent
  root := .inl T.root
  base b := T.base _
  refl b := by cases b; exact T.refl _; exact rfl
  trans := by
    rintro (a|a) (b|b) c e f
    · exact T.trans e f
    · change c = Sum.inr b at f
      exact f.symm ▸ e
    · cases e
    · cases e; exact f
  mono := by
    rintro (a|a) (b|b) u
    · exact T.mono u
    · exact (T.mono u).trans (Nat.le_succ _)
    · cases u
    · cases u; exact le_rfl
  chain := by
    rintro (a|a) (b|b) c p q r
    · exact T.chain p q r
    · cases q; exact p
    · cases p
      have s : T.depth b ≤ T.depth (parent a) := T.mono q
      change T.depth (parent a) + 1 ≤ T.depth b at r
      omega
    · cases p; cases q; exact rfl
  anti := by
    rintro (a|a) (b|b) p q
    · exact congrArg Sum.inl (T.anti p q)
    · cases q
    · cases p
    · exact Eq.symm p

end Tree

variable [DecidableEq V]
namespace Layout
variable (L : Layout B V) (U : Finset V) (A : Fields V)
  (parent : V → B)

def branch : B ⊕ V → Finset V
  | .inl b => L.bag b \ U
  | .inr x => if x ∈ U then insert x (A x) else ∅

/-- Remove the row labels from the old bags and give each its own leaf. -/
def attach (hit : ∀ x, A x ⊆ L.bag (parent x))
    (dis : ∀ x y, y ∈ A x → y ∉ U) : Layout (B ⊕ V) V where
  toTree := L.toTree.extend parent
  bag := L.branch U A
  top x := if x ∈ U then .inr x else .inl (L.top x)
  covers x := by split <;> simp_all [branch,L.covers]
  highest := by
    rintro (b|b) x h
    · obtain ⟨u,v⟩ := mem_sdiff.mp h
      rw [ite_eq_right v]
      exact L.highest u
    · by_cases t : b ∈ U
      · simp only [branch,t,ite_true,mem_insert] at h
        rcases h with rfl|h
        · rw [ite_eq_left t]; exact rfl
        · rw [ite_eq_right (dis _ _ h)]
          exact L.highest (hit b h)
      · simp [branch,t] at h
  path := by
    rintro (b|b) d x h u v
    · by_cases a : x ∈ U
      · rw [ite_eq_left a] at u
        cases u
      rw [ite_eq_right a] at u
      refine mem_sdiff.mpr ⟨?_,a⟩
      cases d with
      | inl i => exact L.path (mem_sdiff.mp h).1 u v
      | inr i =>
        by_cases t : i ∈ U
        · simp only [branch,t,ite_true,mem_insert] at h
          exact L.path (hit i (h.resolve_left (fun e => a (e.symm ▸ t)))) u v
        · simp [branch,t] at h
    · cases v; exact h

end Layout

def includeSelf (A : Fields V) : Fields V := fun x => insert x (A x)

theorem Width.leaves {A : Fields V} {b d : ℕ} (w : Width A b)
    (U : Finset V) (dis : ∀ x y, y ∈ A x → y ∉ U)
    (empty : ∀ x, x ∉ U → A x = ∅) (small : ∀ x, (A x).card ≤ d) [Fintype V] :
    Width (includeSelf A) (max b (d+1)) := by
  obtain ⟨B,n,L,c,a⟩ := w
  choose parent hit using L.clique c
  let M := L.attach U A parent hit dis
  refine ⟨B ⊕ V,inferInstance,M,?_,?_⟩
  · rintro i j ⟨x,l,r⟩
    by_cases t : x ∈ U
    · have eq : M.bag (.inr x) = includeSelf A x := by
        simp [M,Layout.attach,Layout.branch,t,includeSelf]
      exact ⟨.inr x,eq.symm ▸ l,eq.symm ▸ r⟩
    · simp [includeSelf,empty _ t] at l r
      subst i; subst j
      exact ⟨_,M.covers x,M.covers x⟩
  · rintro (i|i)
    · exact (card_le_card sdiff_subset).trans ((a i).trans (le_max_left _ _))
    · change (if i ∈ U then insert i (A i) else ∅).card ≤ _
      split
      · exact (card_insert_le _ _).trans ((Nat.add_le_add_right (small i) _).trans (le_max_right _ _))
      · simp

end PrototypeMotifs
