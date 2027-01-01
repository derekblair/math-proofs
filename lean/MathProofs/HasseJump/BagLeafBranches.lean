import MathProofs.HasseJump.BagLeafTrace

/-! # Executable reconstruction of unrestricted branches

The keys at every depth agree with the original iteration. Reading a
key descends to the first round that produced it, even if later rounds
also produce the same key with different predecessors.
-/

namespace HasseJump.Frontier.Detour.Leaf
open Finset Guide

variable {n k : ℕ} {G : Fin n → Fin n → Bool} {U : Area n} {L R : Rows n}
  {α β γ : Type} {T : Book n α} {S : Book n β} {P : Row n → α → Prop}
  {Q : Row n → β → Prop} {D : Row n → γ → Prop}

namespace Book

/-- Lift a row transition without changing the forward calculation. -/
def pair (G : Fin n → Fin n → Bool) (U : Area n) (step : Rows n → Rows n → Rows n)
    (T : Book n α) (S : Book n β) (ok : Area n → Row n → Row n → Bool)
    (make : Area n → α → β → γ) : Book n γ :=
  ⟨step T.keys S.keys,back G U T S ok make⟩

theorem Records.pair {step : Rows n → Rows n → Rows n}
    {ok : Area n → Row n → Row n → Bool} {make : Area n → α → β → γ}
    (t : T.Records L P) (s : S.Records R Q)
    (find : ∀ v ∈ step L R, ∃ a ∈ L, ∃ b ∈ R, ok v.1 a b = true ∧ v ∈ combine G U v.1 a b)
    (build : ∀ v ∈ step L R, ∀ x y l r, P x l → Q y r → ok v.1 x y = true →
      v ∈ combine G U v.1 x y → D v (make v.1 l r)) :
    (Book.pair G U step T S ok make).Records (step L R) D := by
  obtain ⟨rfl,left⟩ := t
  obtain ⟨rfl,right⟩ := s
  refine ⟨rfl,?_⟩
  intro v m
  obtain ⟨a,ha,b,hb,e,c⟩ := find v m
  obtain ⟨x,hx,y,hy,h,j,eq⟩ := back_spec (make := make) ha hb e c
  simp only [Book.pair,eq]
  exact build v m x y _ _ (left x hx) (right y hy) h j

end Book

def Branch (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) (v : Row n) (g : GuideTree n) :=
  Small k g ∧ Valid G U g ∧ v = row g

def branchStart (U : Area n) (k : ℕ) : Book n (GuideTree n) :=
  ⟨seeds U k,fun v => .tip v.1⟩

def branchStep (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ)
    (T : Book n (GuideTree n)) :=
  Book.pair G U (fun L R => (freeBags U k).biUnion fun B =>
    L.biUnion fun a => R.biUnion (combine G U B a)) T T (fun _ _ _ => true) GuideTree.fork

theorem branch_start : (branchStart U k).Records (seeds U k) (Branch G U k) := by
  refine ⟨rfl,?_⟩
  intro v m
  obtain ⟨B,h,rfl⟩ := mem_image.mp m
  obtain ⟨sub,bound⟩ := mem_filter.mp h
  exact ⟨small_tip.mpr bound,Valid.tip (mem_powerset.mp sub),rfl⟩

theorem branch_step (sym : ∀ x y, G x y = G y x) {T : Book n (GuideTree n)}
    (t : T.Records L (Branch G U k)) :
    (branchStep G U k T).Records (grow G U k L) (Branch G U k) := by
  unfold branchStep grow
  refine Book.Records.pair t t ?_ ?_
  · intro v m
    simp only [mem_biUnion] at m
    obtain ⟨B,_,a,ha,b,hb,c⟩ := m
    exact ⟨a,ha,b,hb,rfl,by rwa [Book.combine_bag c]⟩
  intro v m x y l r hl hr _ c
  obtain ⟨sl,vl,rfl⟩ := hl
  obtain ⟨sr,vr,rfl⟩ := hr
  have h : v.1 ∈ freeBags U k := by
    simp only [mem_biUnion] at m
    obtain ⟨B,h,_,_,_,_,j⟩ := m
    rwa [Book.combine_bag j]
  obtain ⟨sub,w⟩ := mem_filter.mp h
  exact ⟨small_fork.mpr ⟨w,sl,sr⟩,(combine_iff sym (mem_powerset.mp sub) vl vr).mp c⟩

def branches (G : Fin n → Fin n → Bool) (U : Area n) (k : ℕ) :=
  Book.run (branchStep G U k) (branchStart U k) (3^U.card)

theorem branches_spec (sym : ∀ x y, G x y = G y x) :
    (branches G U k).Records (hidden G U k) (Branch G U k) :=
  Book.Records.run branch_start (fun t => branch_step sym t) _

end HasseJump.Frontier.Detour.Leaf
