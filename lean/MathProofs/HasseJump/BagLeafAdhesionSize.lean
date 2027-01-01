import MathProofs.HasseJump.BagLeafAdhesionComplete

/-! # Linear size of the tree recovered along a guide

Charge a local fork to a name absent from the local root. As the root
contains the incoming adhesion, only names new to the parent can pay.
Each splice costs exactly one further fork.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide Direction

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {P B : Area n}
  {d g l r : GuideTree n}

theorem spliceAt_forks (S : Area n) (a t : GuideTree n) :
    forks (spliceAt S a t) = forks t + forks a + 1 := by
  induction t with
  | tip W => rfl
  | fork W l r il ir =>
    rw [spliceAt]
    split
    · rfl
    split
    · simp only [forks,il]
      omega
    simp only [forks,ir]
    omega

theorem glueAt_forks (B : Area n) (l r t a b : GuideTree n) :
    forks (glueAt B l r t a b) = forks t + forks a + forks b + 2 := by
  rw [glueAt,spliceAt_forks,spliceAt_forks]
  omega

theorem new_names (meet : l.names ∩ r.names ⊆ B)
    (parent : P ∩ (GuideTree.fork B l r).names ⊆ B) :
    ((GuideTree.fork B l r).names \ P).card =
      (B \ P).card + ((l.names \ B).card + (r.names \ B).card) := by
  have apart : Disjoint (l.names \ B) (r.names \ B) := by
    refine disjoint_left.mpr fun x u v => ?_
    exact (mem_sdiff.mp u).2 (meet (mem_inter.mpr ⟨(mem_sdiff.mp u).1,(mem_sdiff.mp v).1⟩))
  have off : Disjoint (B \ P) ((l.names ∪ r.names) \ B) :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp v).2 (mem_sdiff.mp u).1
  rw [← card_union_of_disjoint apart,← union_sdiff_distrib,← card_union_of_disjoint off]
  apply congrArg Finset.card
  apply Subset.antisymm
  · intro x m
    obtain ⟨i,j⟩ := mem_sdiff.mp m
    by_cases u : x ∈ B
    · exact mem_union_left _ (mem_sdiff.mpr ⟨u,j⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_union.mp i).resolve_left u,u⟩)
  intro x m
  rcases mem_union.mp m with i | j
  · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp i).1,(mem_sdiff.mp i).2⟩
  obtain ⟨u,v⟩ := mem_sdiff.mp j
  have hit : x ∈ (GuideTree.fork B l r).names := mem_union_right _ u
  exact mem_sdiff.mpr ⟨hit,fun h => v (parent (mem_inter.mpr ⟨h,hit⟩))⟩

theorem smallRoot_new (sym : ∀ x y, G x y = G y x)
    (h : smallRoot G B (P ∩ B) k = some g) : forks g ≤ (B \ P).card := by
  obtain ⟨⟨_,_,_,_,up⟩,cost⟩ := smallRoot_result sym h
  apply cost.trans
  apply card_le_card
  intro x m
  obtain ⟨i,j⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨i,fun u => j (up (mem_inter.mpr ⟨u,i⟩))⟩

theorem weave_forks (sym : ∀ x y, G x y = G y x) (link : d.Linked)
    (parent : P ∩ d.names ⊆ d.bag) (h : weave G k d P = some g) :
    forks g ≤ (d.names \ P).card + 2 * forks d := by
  induction d generalizing P g with
  | tip U =>
    rw [weave] at h
    simpa only [GuideTree.names,forks,mul_zero,add_zero] using smallRoot_new sym h
  | fork W l r il ir =>
    obtain ⟨ll,lr,ul,ur,meet⟩ := link
    obtain ⟨t,a,b,ht,ha,hb,rfl⟩ := weave_fork.mp h
    have here := smallRoot_new sym ht
    have left := il ll ul ha
    have right := ir lr ur hb
    rw [glueAt_forks,new_names meet parent,forks]
    omega

theorem stitchGuide_forks (sym : ∀ x y, G x y = G y x) (link : d.Linked)
    (h : stitchGuide G k d = some g) : forks g ≤ d.names.card + 2 * forks d := by
  have cost := weave_forks (P := ∅) (fillAdhesions_sym sym) link (by simp) h
  simpa only [sdiff_empty] using cost

end HasseJump.Frontier.Detour.Leaf
