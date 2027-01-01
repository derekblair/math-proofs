import MathProofs.HasseJump.BagLeafSide
import MathProofs.HasseJump.BagLeafMove

/-! # Computing the message at a retained fork

The two children send only forced components. Their least admissible
extensions at the edge to the parent are sufficient since decreasing
either union preserves the disjointness test. A graft at the new root
cannot change the key sent up from it.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k i : ℕ} {G : Fin n → Fin n → Bool} {U A B C : Area n}
  {s t u : Target n} {L R X Y H : Rows n} {q : Query n} {v : Row n}

def step (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (q : Query n)
    (C : Area n) (i : ℕ) (u : Target n) (L R : Rows n) : Rows n :=
  ((offers U A k C i).filter fun P =>
    ∃ x ∈ side G U A q P L, ∃ y ∈ side G U A q P R, x.2 ∩ y.2 ⊆ P).image (key G U u)

theorem step_sound (sym : ∀ x y, G x y = G y x) (h : Correct G U k q)
    (l : L ⊆ messages G U A k s) (r : R ⊆ messages G U A k t)
    (lift : mergeRows G U A k C i (targetRows G U A k s) (targetRows G U A k t) ⊆
      targetRows G U A k u) :
    step G U A k q C i u L R ⊆ messages G U A k u := by
  intro w m
  obtain ⟨P,b,rfl⟩ := mem_image.mp m
  rw [offers_eq] at b
  obtain ⟨choice,x,hx,y,hy,both⟩ := mem_filter.mp b
  obtain ⟨mx,ax⟩ := side_sound sym h l hx
  obtain ⟨my,ay⟩ := side_sound sym h r hy
  have hit : (P,P ∪ (x.2 ∪ y.2)) ∈ combine G U P x y := by
    rw [combine,ite_eq_left ⟨ax,ay,both⟩]
    exact mem_singleton_self _
  exact mem_image.mpr ⟨_,lift (mem_biUnion.mpr ⟨P,choice,mem_biUnion.mpr
    ⟨x,mx,mem_biUnion.mpr ⟨y,my,hit⟩⟩⟩),rfl⟩

theorem mount_origin (m : v ∈ mount G U A H X) : ∃ w ∈ X, v.1 = w.1 := by
  unfold mount at m
  generalize 3^U.card = j at m
  induction j generalizing v with
  | zero => exact ⟨v,m,rfl⟩
  | succ j ih =>
    rcases mem_union.mp m with old | add
    · exact ih old
    obtain ⟨a,ha,f⟩ := mem_biUnion.mp add
    obtain ⟨_,_,c⟩ := mem_biUnion.mp f
    obtain ⟨w,mw,e⟩ := ih ha
    exact ⟨w,mw,(Book.combine_bag c).trans e⟩

def Sends (G : Fin n → Fin n → Bool) (U : Area n) (s : Target n) (X L : Rows n) :=
  ∀ v ∈ X, key G U s v.1 ∈ L

theorem sends_messages : Sends G U s (targetRows G U A k s) (messages G U A k s) :=
  fun v m => mem_image.mpr ⟨v,m,rfl⟩

theorem step_complete (sym : ∀ x y, G x y = G y x) (h : Correct G U k q)
    (l : X ⊆ targetRows G U A k s) (r : Y ⊆ targetRows G U A k t)
    (a : Sends G U s X L) (b : Sends G U t Y R) :
    Sends G U u (mount G U A H (mergeRows G U A k C i X Y)) (step G U A k q C i u L R) := by
  intro v m
  obtain ⟨w,hw,e⟩ := mount_origin m
  simp only [mergeRows,mem_biUnion] at hw
  obtain ⟨P,choice,x,hx,y,hy,c⟩ := hw
  rw [e,Book.combine_bag c]
  unfold combine at c
  split at c
  · rename_i good
    obtain ⟨mx,hit,sub,_⟩ := side_complete sym h (l hx) (a x hx) good.1
    obtain ⟨my,yes,inc,_⟩ := side_complete sym h (r hy) (b y hy) good.2.1
    rw [step,offers_eq]
    exact mem_image.mpr ⟨P,mem_filter.mpr ⟨choice,mx,hit,my,yes,
      (inter_subset_inter sub inc).trans good.2.2⟩,rfl⟩
  exact (notMem_empty _ c).elim

def tips (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (C : Area n) (i : ℕ) :=
  (offers U A k C i).image (key G U (.tip C i))

theorem tips_eq (sym : ∀ x y, G x y = G y x) :
    tips G U A k C i = messages G U A k (.tip C i) := by
  rw [tips,offers_eq]
  apply Subset.antisymm
  · intro v m
    obtain ⟨B,h,rfl⟩ := mem_image.mp m
    have live : (B,B) ∈ targetRows G U A k (.tip C i) :=
      (mem_fullRows sym).mpr ⟨_,⟨_,.tip C i,.tip h⟩,
        Valid.tip (mem_powerset.mp (mem_filter.mp h).1),rfl⟩
    exact mem_image.mpr ⟨_,live,rfl⟩
  intro v m
  obtain ⟨w,h,rfl⟩ := mem_image.mp m
  obtain ⟨_,⟨_,e,f⟩,_,rfl⟩ := (mem_fullRows sym).mp h
  cases e
  exact mem_image.mpr ⟨_,f.root,rfl⟩

end HasseJump.Frontier.Detour.Leaf.Direction
