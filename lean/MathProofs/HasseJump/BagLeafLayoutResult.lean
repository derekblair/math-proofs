import MathProofs.HasseJump.BagLeafLayoutSafety
import MathProofs.HasseJump.BagLeafSlackGuide

/-! # Layouts after all eligible splits under the almost-clique promise

Check the promise only on original edges whose empty-mask price is too
high. Neither the improved graph nor its pieces need a supplied guide.
The split may use any feasible exceptions and any residual component.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
open Finset Guide Select Improve

variable {n a k m : ℕ} {G H : Fin n → Fin n → Bool} {P B U X E : Area n}
  {g : GuideTree n} {r : Fin n}

def Admissible (G : Fin n → Fin n → Bool) (k a : ℕ) : GuideTree n → Prop
  | .tip _ => True
  | .fork B l r =>
      (a < toll G B l → Almost (improve G k) (B ∩ l.bag)) ∧
      (a < toll G B r → Almost (improve G k) (B ∩ r.bag)) ∧
      Admissible G k a l ∧ Admissible G k a r

theorem screen_edge (sym : ∀ i j, G i j = G j i)
    (w : TreewidthLE (fun i j => G i j = true) k) (lift : B ∩ g.names ⊆ g.bag)
    (inside : g.Inside G B) (h : Almost (improve G k) (B ∩ g.bag)) :
    Screen (improve G k) B g := by
  intro x mx nx y ny
  have sub : B ∩ g.bag ⊆ g.names := inter_subset_right.trans g.bag_subset_names
  exact ⟨_,subset_inter inter_subset_left sub,h,Guide.Guards.separate
    (h.preserve sym w (Slack.edge_guard lift inside)) mx ny
    (fun m => nx (mem_inter.mp m).1) (fun m => ny (sub m))⟩

theorem Admissible.screened (h : Admissible G k a g) (sym : ∀ i j, G i j = G j i)
    (w : TreewidthLE (fun i j => G i j = true) k) (link : g.Linked)
    (lift : P ∩ g.names ⊆ g.bag) (inside : g.Inside G P) :
    Screened G (improve G k) a g := by
  induction g generalizing P with
  | tip => trivial
  | fork B l r il ir =>
    obtain ⟨hl,hr,sl,sr⟩ := h
    obtain ⟨ll,lr,ul,ur,both⟩ := link
    have el : l.Inside G B := inside.child (r := r) rfl rfl lift both
    have er : r.Inside G B := inside.child (r := l)
      (by rw [GuideTree.names,union_comm l.names])
      (by rw [GuideTree.bags,union_comm l.bags]) lift (by rw [inter_comm]; exact both)
    exact ⟨fun c => screen_edge sym w ul el (hl c),fun c => screen_edge sym w ur er (hr c),
      il sl ll ul el,ir sr lr ur er⟩

theorem Piece.layout (p : Piece (improve G k) H U) (stop : Exhausted H U)
    (sym : ∀ i j, G i j = G j i) (w : TreewidthLE (fun i j => G i j = true) k)
    (low : a ≤ k) (link : g.Linked) (all : g.names = univ) (edges : g.Covers G)
    (sizes : ∀ B ∈ g.bags, B.card ≤ m) (h : Admissible G k a g) :
    ∃ L, Layout (induced H U) (3*a) L U ∧ ∀ C ∈ L, C.card ≤ m := by
  have inside : g.Inside G ∅ :=
    fun x mx y e => edges x (mem_sdiff.mp mx).1 y (by rw [all]; exact mem_univ _) e
  exact p.screened_layout stop sym low link all sizes
    (h.screened sym w link (P := ∅) (by simp) inside)

/-- Each step, including a step at the empty separator, retires
at least one vertex. -/
theorem Eligible.shrinks (h : Eligible H U X E) (sym : ∀ i j, H i j = H j i)
    (mr : r ∈ U \ X) : (retain H U X r).card < U.card := by
  have many : 1 < (fullParts H U X).card := (max_le_iff.mp h.count).1
  obtain ⟨A,ma,B,mb,ne⟩ := one_lt_card.mp many
  have other : ∃ D ∈ fullParts H U X, D ≠ liveSide H (U \ X) r := by
    by_cases eq : A = liveSide H (U \ X) r
    · exact ⟨B,mb,fun e => ne (eq.trans e.symm)⟩
    exact ⟨A,ma,eq⟩
  obtain ⟨D,md,off⟩ := other
  obtain ⟨v,mv,rfl⟩ := mem_image.mp (mem_filter.mp md).1
  have sub : retain H U X r ⊆ U :=
    union_subset h.sub (fun _ m => (mem_sdiff.mp ((mem_liveSide mr).mp m).1).1)
  refine card_lt_card ⟨sub,fun back => ?_⟩
  have inChild := back (mem_sdiff.mp mv).1
  exact off (live_same sym mr ((mem_union.mp inChild).resolve_left (mem_sdiff.mp mv).2))

theorem Piece.terminal {H : Fin n → Fin n → Bool} {U : Area n} (p : Piece G H U) (sym : ∀ i j, G i j = G j i) :
    ∃ J V, Piece G J V ∧ Exhausted J V ∧ V ⊆ U := by
  by_cases done : Exhausted H U
  · exact ⟨H,U,p,done,subset_rfl⟩
  unfold Exhausted at done
  push Not at done
  obtain ⟨X,E,h⟩ := done
  have many : 1 < (fullParts H U X).card := (max_le_iff.mp h.count).1
  obtain ⟨A,ma,_⟩ := one_lt_card.mp many
  obtain ⟨v,mv,_⟩ := mem_image.mp (mem_filter.mp ma).1
  have sub : retain H U X v ⊆ U :=
    union_subset h.sub (fun _ m => (mem_sdiff.mp ((mem_liveSide mv).mp m).1).1)
  obtain ⟨J,V,q,stop,part⟩ := Piece.terminal (.next p h mv) sym
  exact ⟨J,V,q,stop,part.trans sub⟩
termination_by U.card
decreasing_by exact h.shrinks (p.project sym).1 mv

end HasseJump.Frontier.Detour.Leaf.Port.Price.Nested
