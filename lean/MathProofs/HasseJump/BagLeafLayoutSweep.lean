import MathProofs.HasseJump.BagLeafLayoutCalls
import MathProofs.HasseJump.BagLeafLayoutGuide
import MathProofs.HasseJump.BagLeafLayoutMaximum

/-! # A fixed split tree suffices at every threshold

The same tree has three guarantees. Its total number of nodes is at
most one plus the number of ordered missing pairs, its leaf widths
decide the whole width, and under the original almost-clique promise
the executable guide search succeeds at every leaf.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select Improve

variable {n a k m t : ℕ} {G H : Fin n → Fin n → Bool} {U : Area n}
  {g : GuideTree n}

inductive Sweep : (Fin n → Fin n → Bool) → Area n → Type where
  | tip {H : Fin n → Fin n → Bool} {U : Area n} (done : Exhausted H U) : Sweep H U
  | fork {H : Fin n → Fin n → Bool} {U X E : Area n} (cut : Eligible H U X E)
      (kids : ∀ C ∈ residualParts H U X, Sweep (saturate H X) (X ∪ C)) : Sweep H U

namespace Sweep

theorem exists_tree (H : Fin n → Fin n → Bool) (U : Area n) (sym : ∀ i j, H i j = H j i) :
    Nonempty (Sweep H U) := by
  classical
  by_cases done : Exhausted H U
  · exact ⟨.tip done⟩
  unfold Exhausted at done
  push Not at done
  obtain ⟨X,E,h⟩ := done
  refine ⟨.fork h ?_⟩
  intro C m
  have less : (X ∪ C).card < U.card := by
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact h.shrinks sym mr
  exact Classical.choice (exists_tree (saturate H X) (X ∪ C) (saturate_sym sym))
termination_by U.card
decreasing_by exact less

def nodes {H : Fin n → Fin n → Bool} {U : Area n} : Sweep H U → ℕ
  | .tip _ => 1
  | @Sweep.fork _ H U X _ _ kids =>
      1 + ∑ C ∈ (residualParts H U X).attach, (kids C.1 C.2).nodes

def Every {H : Fin n → Fin n → Bool} {U : Area n} (P : (Fin n → Fin n → Bool) → Area n → Prop) : Sweep H U → Prop
  | @Sweep.tip _ H U _ => P H U
  | @Sweep.fork _ H U X _ _ kids => ∀ C ∈ (residualParts H U X).attach,
      (kids C.1 C.2).Every P

theorem count (s : Sweep H U) (sym : ∀ i j, H i j = H j i) :
    s.nodes ≤ (omissions H U).card + 1 := by
  induction s with
  | tip => simp [nodes]
  | @fork H U X E cut kids ih =>
    rw [nodes,add_comm]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ C ∈ (residualParts H U X).attach,
          ((omissions (saturate H X) (X ∪ C.1)).card + 1) :=
        sum_le_sum (fun C _ => ih C.1 C.2 (saturate_sym sym))
      _ ≤ _ := by
        rw [sum_attach (residualParts H U X)
          (fun C : Area n => (omissions (saturate H X) (X ∪ C)).card + 1)]
        exact cut.budget sym

theorem width (s : Sweep H U) (sym : ∀ i j, H i j = H j i) :
    TreewidthLE (fun i j => induced H U i j = true) t ↔
      s.Every (fun J V => TreewidthLE (fun i j => induced J V i j = true) t) := by
  induction s with
  | tip => rfl
  | @fork H U X E cut kids ih =>
    rw [Every,cut.width sym]
    constructor
    · intro all C _
      apply (ih C.1 C.2 (saturate_sym sym)).mp
      obtain ⟨r,mr,eq⟩ := mem_image.mp C.2
      rw [← eq]
      exact all r mr
    intro all r mr
    have member : liveSide H (U \ X) r ∈ residualParts H U X := mem_image.mpr ⟨r,mr,rfl⟩
    exact (ih _ member (saturate_sym sym)).mpr (all ⟨_,member⟩ (mem_attach _ _))

theorem trial (s : Sweep (improve G k) univ) (sym : ∀ i j, G i j = G j i) (le : t ≤ k) :
    TreewidthLE (fun i j => G i j = true) t ↔
      s.Every (fun J V => TreewidthLE (fun i j => induced J V i j = true) t) := by
  rw [← s.width (improve_sym sym),induced_univ,improve_trial le]

theorem leaves (s : Sweep H U) (p : Piece G H U) :
    s.Every (fun J V => Piece G J V ∧ Exhausted J V) := by
  induction s with
  | tip done => exact ⟨p,done⟩
  | fork cut _ ih =>
    intro C _
    apply ih C.1 C.2
    obtain ⟨r,mr,eq⟩ := mem_image.mp C.2
    rw [← eq]
    exact .next p cut mr

theorem transfer {P Q : (Fin n → Fin n → Bool) → Area n → Prop}
    (s : Sweep H U) (h : s.Every P) (imp : ∀ J V, P J V → Q J V) : s.Every Q := by
  induction s with
  | tip => exact imp _ _ h
  | fork _ _ ih => exact fun C m => ih _ C.2 (h C m)

theorem screened_guides (s : Sweep (improve G k) univ)
    (sym : ∀ i j, G i j = G j i)
    (low : a ≤ k) (link : g.Linked) (all : g.names = univ)
    (sizes : ∀ B ∈ g.bags, B.card ≤ m) (h : Screened G (improve G k) a g) :
    s.Every (fun J V => ∃ d, Guide.guide (induced J V) (3*a) (max 1 m) = some d ∧
      d.Usable (induced J V) (3*a) (max 1 m) ∧ d.names = univ) :=
  s.transfer (s.leaves .root) (fun _ _ q => q.1.screened_guide q.2 sym low link all sizes h)

theorem guides (s : Sweep (improve G k) univ)
    (sym : ∀ i j, G i j = G j i) (w : TreewidthLE (fun i j => G i j = true) k)
    (low : a ≤ k) (link : g.Linked) (all : g.names = univ) (edges : g.Covers G)
    (sizes : ∀ B ∈ g.bags, B.card ≤ m) (h : Admissible G k a g) :
    s.Every (fun J V => ∃ d, Guide.guide (induced J V) (3*a) (max 1 m) = some d ∧
      d.Usable (induced J V) (3*a) (max 1 m) ∧ d.names = univ) :=
  s.transfer (s.leaves .root) (fun _ _ q => q.1.guide q.2 sym w low link all edges sizes h)

end Sweep

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
