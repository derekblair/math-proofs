import MathProofs.HasseJump.BagSelectProduct

/-! # A partition sweep on an ordinary guide

At a fork start with the local graph and attach the left and right
tables in turn. This handles unequal child bags, including empty
intersections. An edge present in two subtrees is tested on both.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Mass Guide

variable {n : ℕ} {G : Graph n} {U C A : Area n} {p : Query n} {t : GuideTree n}

def clip (G : Graph n) (A : Area n) : Graph n :=
  fun x y => decide (x ∈ A ∧ y ∈ A) && G x y

theorem clip_supported : Supported (clip G A) A :=
  fun _ _ h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

def covered (G : Graph n) : GuideTree n → Graph n
  | .tip A => clip G A
  | .fork A l r => edgeOr (edgeOr (clip G A) (covered G l)) (covered G r)

theorem covered_supported (G : Graph n) (t : GuideTree n) : Supported (covered G t) t.names := by
  induction t with
  | tip => exact clip_supported
  | fork A l r il ir =>
    rw [covered,GuideTree.names,← union_assoc]
    exact edgeOr_supported (edgeOr_supported clip_supported il) ir

theorem covered_iff (G : Graph n) (t : GuideTree n) (x y : Fin n) :
    covered G t x y = true ↔ G x y = true ∧ ∃ A ∈ t.bags, x ∈ A ∧ y ∈ A := by
  induction t with
  | tip => simp [covered,clip,GuideTree.bags,and_comm]
  | fork A l r il ir =>
    rw [covered,edgeOr,edgeOr,Bool.or_eq_true,Bool.or_eq_true,il,ir]
    simp only [GuideTree.bags,exists_mem_insert,mem_union,or_and_right,exists_or,
      clip,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ((⟨h,e⟩ | ⟨e,h⟩) | ⟨e,h⟩)
      · exact ⟨e,Or.inl h⟩
      · exact ⟨e,Or.inr (Or.inl h)⟩
      · exact ⟨e,Or.inr (Or.inr h)⟩
    · rintro ⟨e,h | h | h⟩
      · exact Or.inl (Or.inl ⟨h,e⟩)
      · exact Or.inl (Or.inr ⟨e,h⟩)
      · exact Or.inr ⟨e,h⟩

theorem covered_eq (all : t.names = univ) (cov : t.Covers G) : covered G t = G := by
  funext x y
  apply Bool.eq_iff_iff.mpr
  rw [covered_iff]
  exact ⟨And.left,fun e => ⟨e,cov x (all ▸ mem_univ x) y (all ▸ mem_univ y) e⟩⟩

def sweep (G : Graph n) (U C : Area n) (p : Query n) : GuideTree n → Mass.Table (State n)
  | .tip A => start (clip G A) A U C p
  | .fork A l r =>
    let localRows := start (clip G A) A U C p
    let first := attach A l.bag localRows (sweep G U C p l)
    attach A r.bag first (sweep G U C p r)

theorem sweep_counts (links : t.Linked) :
    Counts (covered G t) t.names t.bag U C p (sweep G U C p t) := by
  induction t with
  | tip => exact start_counts
  | fork A l r il ir =>
    obtain ⟨ll,lr,hl,hr,both⟩ := links
    rw [covered,GuideTree.names,← union_assoc,GuideTree.bag,sweep]
    have first := start_counts.attach (il ll) (clip_supported (G := G) (A := A))
      (covered_supported G l) subset_rfl l.bag_subset_names inter_subset_left hl
    have left : (A ∪ l.names) ∩ r.names ⊆ A := by
      intro x m
      obtain ⟨h,i⟩ := mem_inter.mp m
      exact (mem_union.mp h).elim id (fun u => both (mem_inter.mpr ⟨u,i⟩))
    exact first.attach (ir lr) (edgeOr_supported clip_supported (covered_supported G l))
      (covered_supported G r) subset_union_left r.bag_subset_names left
      (fun _ h => hr (mem_inter.mpr ⟨left h,(mem_inter.mp h).2⟩))

theorem sweep_full (links : t.Linked) (all : t.names = univ) (cov : t.Covers G) :
    Counts G univ t.bag U C p (sweep G U C p t) := by
  have a := sweep_counts (G := G) (U := U) (C := C) (p := p) links
  rwa [covered_eq all cov,all] at a

end HasseJump.Frontier.Detour.Select.Colour
