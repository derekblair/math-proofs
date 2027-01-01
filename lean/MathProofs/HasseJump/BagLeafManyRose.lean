import MathProofs.HasseJump.BagLeafManySearch

/-! # Starting from ordinary bags with any number of children

An edge covered anywhere in a linked guide is covered in every
subtree containing both ends. In particular each parent may perform
the joint scan with its child regions, without any user-supplied
separation tests or a preliminary binarization of the guide.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Many
open Finset Guide Interior

inductive Rose (n : ℕ) where
  | node {m : ℕ} (U : Area n) (kids : Fin m → Rose n)

namespace Rose

variable {m n k : ℕ} {G : Fin n → Fin n → Bool} {U S : Area n}
  {kids : Fin m → Rose n} {d : Rose n} {x y : Fin n}

def bag : Rose n → Area n
  | .node U _ => U

def names : Rose n → Area n
  | .node U l => region U (fun i => names (l i))

def Linked : Rose n → Prop
  | .node U l =>
    (∀ i, Linked (l i)) ∧ (∀ i, (l i).names ∩ U ⊆ (l i).bag) ∧
      Apart U (fun i => (l i).names)

def Hosts (x y : Fin n) : Rose n → Prop
  | .node U l => (x ∈ U ∧ y ∈ U) ∨ ∃ i, Hosts x y (l i)

def Covers (G : Fin n → Fin n → Bool) (d : Rose n) :=
  ∀ x ∈ d.names, ∀ y ∈ d.names, G x y = true → d.Hosts x y

theorem at_root (p : x ∈ d.bag) (q : y ∈ d.bag) : d.Hosts x y := by
  cases d
  exact .inl ⟨p,q⟩

theorem Hosts.inside (h : d.Hosts x y) : x ∈ d.names ∧ y ∈ d.names := by
  induction d with
  | node U l ih =>
    rw [names]
    rcases h with ⟨p,q⟩ | ⟨i,t⟩
    · exact ⟨mem_region.mpr (.inl p),mem_region.mpr (.inl q)⟩
    exact ⟨mem_region.mpr (.inr ⟨i,(ih i t).1⟩),mem_region.mpr (.inr ⟨i,(ih i t).2⟩)⟩

theorem Covers.child (h : (node U kids).Covers G) (link : (node U kids).Linked)
    (i : Fin m) : (kids i).Covers G := by
  intro x p y q edge
  have up (a : x ∈ U) (b : y ∈ U) : (kids i).Hosts x y :=
    at_root (link.2.1 i (mem_inter.mpr ⟨p,a⟩)) (link.2.1 i (mem_inter.mpr ⟨q,b⟩))
  have sub : (kids i).names ⊆ (node U kids).names :=
    side_le U (fun j => (kids j).names) i
  rcases h x (sub p) y (sub q) edge with ⟨a,b⟩ | ⟨j,t⟩
  · exact up a b
  by_cases eq : i = j
  · subst j
    exact t
  exact up (link.2.2 i j eq (mem_inter.mpr ⟨p,t.inside.1⟩))
    (link.2.2 i j eq (mem_inter.mpr ⟨q,t.inside.2⟩))

def site (link : (node U kids).Linked) (sub : S ⊆ U) : Site m n :=
  ⟨U,S,fun i => (kids i).names,link.2.2,sub⟩

theorem Covers.separates (h : (node U kids).Covers G) (link : (node U kids).Linked)
    (sub : S ⊆ U) (k : ℕ) (price : Area n → ℕ) :
    Separated ⟨site link sub,G,k,price⟩ := by
  intro x p y q e
  rcases h x p y q e with w | ⟨j,t⟩
  · exact .inl w
  exact .inr ⟨j,t.inside⟩

def build (G : Fin n → Fin n → Bool) (k : ℕ)
    (price : Area n → Area n → Area n → ℕ) (out : Area n → Area n → List (Target n)) :
    (d : Rose n) → (S : Area n) → d.Linked → d.Covers G → S ⊆ d.bag → Network G k d.names S
  | .node U l, S, link, cov, sub =>
    .node (site link sub) (price (node U l).names S) (out (node U l).names S)
      (cov.separates link sub _ _)
      (fun i => build G k price out (l i) ((l i).names ∩ U)
        (link.1 i) (cov.child link i) (link.2.1 i))

end Rose
end HasseJump.Frontier.Detour.Leaf.Port.Many
