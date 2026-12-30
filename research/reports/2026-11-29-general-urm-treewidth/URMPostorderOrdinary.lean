import URMPostorderBagRegion

/-!
Ordinary rooted bags with unrestricted branching. Attach a new child
to the old root without changing that root. The bag bound k counts
names, so a width t decomposition allows k = t+1.
-/
namespace URMSeparator

inductive Ordinary where
  | single (s : List Nat)
  | attach (l r : Ordinary)

namespace Ordinary

def root : Ordinary → List Nat
  | .single s => s
  | .attach l _ => l.root

def verts : Ordinary → List Nat
  | .single s => s
  | .attach l r => l.verts ++ r.verts

def covers : Ordinary → Nat → Nat → Prop
  | .single s, x, y => x ∈ s ∧ y ∈ s
  | .attach l r, x, y => l.covers x y ∨ r.covers x y

/-- Shared occurrences across the new edge must include its two ends. -/
def Good (k : Nat) : Ordinary → Prop
  | .single s => s.length ≤ k
  | .attach l r => l.Good k ∧ r.Good k ∧
      ∀ x ∈ l.verts, x ∈ r.verts → x ∈ l.root ∧ x ∈ r.root

structure Witness (adj : Adj) (U : List Nat) (k : Nat) (d : Ordinary) : Prop where
  good : d.Good k
  vertices : U ⊆ d.verts
  edges : ∀ x ∈ U, ∀ y ∈ U, adj x y = true → d.covers x y

/-- Each attachment adds one copy of the old root above both parts. -/
def binary : Ordinary → Bags
  | .single s => .bag s 0 .empty .empty
  | .attach l r => .bag l.root 0 l.binary r.binary

variable {adj : Adj} {U : List Nat} {k x y : Nat} {d : Ordinary}

theorem root_sub (d : Ordinary) : d.root ⊆ d.verts := by
  induction d with
  | single => exact fun _ m => m
  | attach l r il _ => exact fun _ m => List.mem_append_left _ (il m)

theorem root_size (h : d.Good k) : d.root.length ≤ k := by
  induction d with
  | single => exact h
  | attach l r il _ => exact il h.1

theorem root_covers (a : x ∈ d.root) (b : y ∈ d.root) : d.covers x y := by
  induction d with
  | single => exact ⟨a,b⟩
  | attach l r il _ => exact .inl (il a b)

theorem binary_root (d : Ordinary) : d.binary.root = d.root := by
  cases d <;> rfl

theorem binary_verts : x ∈ d.binary.verts ↔ x ∈ d.verts := by
  induction d with
  | single s => simp [binary,Tree.verts,verts]
  | attach l r il ir =>
    simp only [binary,Tree.verts,verts,List.mem_append,il,ir]
    exact ⟨fun h => h.elim (fun m => .inl (l.root_sub m)) id,.inr⟩

theorem binary_covers : d.binary.covers x y ↔ d.covers x y := by
  induction d with
  | single s => simp [binary,Tree.covers,covers]
  | attach l r il ir =>
    simp only [binary,Tree.covers,covers,il,ir]
    exact ⟨fun h => h.elim (fun m => .inl (root_covers m.1 m.2)) id,.inr⟩

theorem binary_good (h : d.Good k) : d.binary.Good k := by
  induction d with
  | single s =>
    exact ⟨h,trivial,trivial,by simp [Tree.link,Tree.verts],by simp [Tree.link,Tree.verts]⟩
  | attach l r il ir =>
    obtain ⟨hl,hr,cross⟩ := h
    refine ⟨root_size hl, il hl, ir hr, ?_, ?_⟩
    · intro x xl m
      have a := m.elim id (fun xr => (cross x (binary_verts.mp xl) (binary_verts.mp xr)).1)
      exact ⟨a,by rwa [binary_root]⟩
    · intro x xr m
      have a := cross x (m.elim (fun a => l.root_sub a) binary_verts.mp) (binary_verts.mp xr)
      exact ⟨a.1,by rw [binary_root]; exact a.2⟩

theorem Witness.binary (h : Witness adj U k d) : Tree.Witness adj U k d.binary :=
  ⟨binary_good h.good, fun _ m => binary_verts.mpr (h.vertices m),
   fun x a y b e => binary_covers.mpr (h.edges x a y b e)⟩

end Ordinary

namespace Tree

/-- Read a binary tree as ordinary bags, including a singleton empty
bag for an empty subtree. -/
def ordinary : Bags → Ordinary
  | .empty => .single []
  | .bag s _ l r => .attach (.attach (.single s) l.ordinary) r.ordinary

variable {adj : Adj} {U : List Nat} {k x y : Nat} {d : Bags}

theorem ordinary_root (d : Bags) : d.ordinary.root = d.root := by
  cases d <;> rfl

theorem ordinary_verts (d : Bags) : d.ordinary.verts = d.verts := by
  induction d with
  | empty => rfl
  | bag s z l r il ir => simp [ordinary,Ordinary.verts,verts,il,ir]

theorem ordinary_covers : d.ordinary.covers x y ↔ d.covers x y := by
  induction d with
  | empty => simp [ordinary,Ordinary.covers,covers]
  | bag s z l r il ir => simp [ordinary,Ordinary.covers,covers,il,ir,or_assoc]

theorem ordinary_good (g : d.Good k) : d.ordinary.Good k := by
  induction d with
  | empty => exact Nat.zero_le _
  | bag s z l r il ir =>
    obtain ⟨hs,hl,hr,la,lb⟩ := g
    refine ⟨⟨hs,il hl,?_⟩,ir hr,?_⟩
    · intro x hx xl
      rw [ordinary_verts] at xl
      rw [ordinary_root]
      exact la x xl (.inl hx)
    · intro x hx xr
      rw [ordinary_verts] at xr
      rw [ordinary_root]
      simp only [Ordinary.verts,ordinary_verts,List.mem_append] at hx
      exact lb x xr hx

theorem Witness.ordinary (h : Witness adj U k d) : Ordinary.Witness adj U k d.ordinary :=
  ⟨ordinary_good h.good, by rw [ordinary_verts]; exact h.vertices,
   fun x a y b e => ordinary_covers.mpr (h.edges x a y b e)⟩

theorem witness_iff (adj : Adj) (U : List Nat) (k : Nat) :
    (∃ d, Witness adj U k d) ↔ ∃ d, Ordinary.Witness adj U k d :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.ordinary⟩,fun ⟨_,h⟩ => ⟨_,h.binary⟩⟩

end Tree
end URMSeparator

#print axioms URMSeparator.Ordinary.binary
#print axioms URMSeparator.Ordinary.binary_root
#print axioms URMSeparator.Ordinary.binary_verts
#print axioms URMSeparator.Ordinary.binary_covers
#print axioms URMSeparator.Ordinary.binary_good
#print axioms URMSeparator.Ordinary.Witness.binary
#print axioms URMSeparator.Tree.ordinary
#print axioms URMSeparator.Tree.ordinary_root
#print axioms URMSeparator.Tree.ordinary_verts
#print axioms URMSeparator.Tree.ordinary_covers
#print axioms URMSeparator.Tree.ordinary_good
#print axioms URMSeparator.Tree.Witness.ordinary
#print axioms URMSeparator.Tree.witness_iff
