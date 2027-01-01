import MathProofs.HasseJump.BagGuideTree

/-! # Reading a guide tree as a decomposition

Use one node for every valid position, including positions with equal bags.
Reverse prefix order supplies the ancestor relation. The highest occurrence
of each name is its home, and connectedness fills the path up to that home.
Every output bag is an original bag, so any restriction on bags survives.
-/

namespace HasseJump.Frontier.Detour.Guide.GuideTree
open Finset

variable {n k : ℕ} {g u v : GuideTree n} {p q : List Bool} {W : Area n}

def positions : GuideTree n → Finset (List Bool)
  | .tip _ => {[]}
  | .fork _ l r => insert [] ((l.positions.image (List.cons false)) ∪
      (r.positions.image (List.cons true)))

theorem mem_positions : p ∈ g.positions ↔ ∃ u, g.at p = some u := by
  induction g generalizing p with
  | tip B => cases p <;> simp [positions]
  | fork B l r il ir =>
    cases p with
    | nil => simp [positions]
    | cons b p =>
      cases b with
      | false => simp [positions, il]
      | true => simp [positions, ir]

theorem bag_at (h : g.at p = some u) : u.bag ∈ g.bags := by
  apply at_bags g p u h
  cases u <;> simp [bag, bags]

theorem position_of_bag (h : W ∈ g.bags) : ∃ p u, g.at p = some u ∧ u.bag = W := by
  induction g with
  | tip B => exact ⟨[], .tip B, rfl, (mem_singleton.mp h).symm⟩
  | fork B l r il ir =>
    rcases mem_insert.mp h with eq | m
    · exact ⟨[], .fork B l r, rfl, eq.symm⟩
    rcases mem_union.mp m with a | b
    · obtain ⟨s, t, hs, ht⟩ := il a
      exact ⟨false :: s, t, hs, ht⟩
    obtain ⟨s, t, hs, ht⟩ := ir b
    exact ⟨true :: s, t, hs, ht⟩

/-- Every position between two occurrences contains the same name. -/
theorem Connected.between (conn : g.Connected) {x : Fin n} {s : List Bool} {t : GuideTree n}
    (top : g.at s = some t) (xt : x ∈ t.bag) (mid : g.at q = some v) (sq : s <+: q)
    (bot : g.at p = some u) (xu : x ∈ u.bag) (qp : q <+: p) : x ∈ v.bag := by
  induction hp : p.length using Nat.strongRecOn generalizing p u with
  | ind m ih =>
    by_cases le : p.length ≤ q.length
    · have eq := qp.eq_of_length_le le
      rw [eq] at mid
      rwa [Option.some.inj (mid.symm.trans bot)]
    rcases conn x p u bot xu with ⟨w, hw, xw⟩ | above
    · have shorter : p.dropLast.length < m := by rw [List.length_dropLast]; omega
      exact ih _ shorter hw xw
        (List.prefix_of_prefix_length_le qp (List.dropLast_prefix p)
          (by rw [List.length_dropLast]; omega)) rfl
    exact (le ((above s t top xt).length_le.trans sq.length_le)).elim

/-- The decomposition uses all positions and exactly their original bags. -/
theorem decomposition {G : Fin n → Fin n → Bool} {R : Fin n → Fin n → Prop}
    (sub : ∀ x y, R x y → G x y = true) (link : g.Linked) (all : g.names = univ)
    (edges : g.Covers G) (small : ∀ W ∈ g.bags, W.card ≤ k+1) :
    ∃ T : Decomposition R k, ∀ i, T.bag i ∈ g.bags := by
  classical
  let I := ↥g.positions
  obtain ⟨F, anc⟩ := forest_of_order (G := fun _ _ : I => False) (d := Fintype.card I)
    (fun i j => j.val <+: i.val) (fun _ => List.prefix_refl _)
    (fun a b => b.trans a)
    (fun a b => Subtype.ext (b.eq_of_length (le_antisymm b.length_le a.length_le)))
    (fun a b => List.prefix_or_prefix_of_prefix b a)
    (fun _ _ a => a.elim) (fun _ s _ => card_le_univ s)
  choose node pos using fun i : I => mem_positions.mp i.property
  let label : I → Area n := fun i => (node i).bag
  have labels (i : I) : label i ∈ g.bags := bag_at (pos i)
  have full (x : Fin n) : x ∈ g.names := by rw [all]; exact mem_univ _
  have conn := linked_connected link
  choose top host ht using fun x => highest conn (full x)
  let home : Fin n → I := fun x => ⟨top x, mem_positions.mpr ⟨host x, (ht x).1⟩⟩
  refine ⟨⟨I, inferInstance, Fintype.card I, F, label, fun i => small _ (labels i),
    home, ?_, ?_, ?_, ?_⟩, labels⟩
  · intro x
    have eq : node (home x) = host x := Option.some.inj ((pos (home x)).symm.trans (ht x).1)
    rw [show label (home x) = (host x).bag by unfold label; rw [eq]]
    exact (ht x).2.1
  · exact fun i x hx => (anc i (home x)).mpr ((ht x).2.2 _ _ (pos i) hx)
  · intro i j x hx ij jx
    exact conn.between (ht x).1 (ht x).2.1 (pos j) ((anc j (home x)).mp jx)
      (pos i) hx ((anc i j).mp ij)
  · intro x y e
    obtain ⟨B, m, xb, yb⟩ := edges x (full x) y (full y) (sub x y e)
    obtain ⟨p, u, hp, hu⟩ := position_of_bag m
    let i : I := ⟨p, mem_positions.mpr ⟨u, hp⟩⟩
    have eq : node i = u := Option.some.inj ((pos i).symm.trans hp)
    have lb : label i = B := by unfold label; rw [eq, hu]
    exact ⟨i, lb.symm ▸ xb, lb.symm ▸ yb⟩

end HasseJump.Frontier.Detour.Guide.GuideTree

namespace HasseJump.Frontier.Exact.Corridor
open Finset HasseTreedepth Param Detour.Guide

theorem compatible_of_guide {P : Poset} {k : ℕ} {g : GuideTree P.code.N}
    {Q : Detour.Area P.code.N → Prop} (link : g.Linked) (all : g.names = univ)
    (edges : g.Covers (graph P)) (small : ∀ W ∈ g.bags, W.card ≤ k+1)
    (keep : ∀ W ∈ g.bags, Q W) : Compatible P k Q := by
  obtain ⟨T, h⟩ := GuideTree.decomposition (fun x y => (graph_iff P x y).mpr) link all edges small
  exact ⟨T, fun i => keep _ (h i)⟩

end HasseJump.Frontier.Exact.Corridor
