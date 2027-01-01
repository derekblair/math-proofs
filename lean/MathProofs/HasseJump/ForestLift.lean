import MathProofs.HasseJump.PairLift

/-! # Feedback vertex sets under private-pair expansion

The leaf test works on every finite subset of surviving vertices. In the
reverse direction keep just the copies used by edges of the subset.
Keeping *all* copies would introduce private leaves, even on a cycle.
-/

namespace HasseJump
open Finset HasseTreedepth
variable {V : Type*}

def ForestAfter (G : V → V → Prop) (A : Finset V) :=
  ∀ s : Finset V, s.Nonempty → (∀ x ∈ s, x ∉ A) →
    ∃ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, G x y → G x z → y = z

namespace PairGraph

abbrev lifted (lt : V → V → Prop) := HasseAdj (LiftRel (Covers lt))

variable {lt : V → V → Prop} {x y z : Node V}

theorem copies_adj :
    lifted lt x y ↔
      (x.2 = false ∧ y.2 = true ∧ (x.1 = y.1 ∨ Covers lt x.1 y.1)) ∨
      (y.2 = false ∧ x.2 = true ∧ (y.1 = x.1 ∨ Covers lt y.1 x.1)) := by
  simp only [lifted, HasseAdj, covers_lift, LiftRel]

theorem away {A : Finset V} : x ∉ A ×ˢ (univ : Finset Bool) ↔ x.1 ∉ A := by simp

theorem mates (e : x.1 = y.1) (ne : x ≠ y) : lifted lt x y := by
  have different : x.2 ≠ y.2 := fun h => ne (Prod.ext e h)
  rw [copies_adj]
  cases hx : x.2 <;> cases hy : y.2 <;> grind

private theorem project (h : lifted lt x y) (ne : x.1 ≠ y.1) : HasseAdj lt x.1 y.1 := by
  rcases copies_adj.mp h with ⟨_,_,c⟩ | ⟨_,_,c⟩
  · exact Or.inl (c.resolve_left ne)
  · exact Or.inr (c.resolve_left (Ne.symm ne))

private theorem unique_end (a : lifted lt x y) (b : lifted lt x z)
    (e : y.1 = z.1) : y = z := by
  apply Prod.ext e
  rw [copies_adj] at a b
  grind

/-- Each original edge uses only one of the two copies at either end. -/
private theorem unique_start [IsStrictOrder V lt] {u v : Node V}
    (a : lifted lt x y) (b : lifted lt u v) (ne : x.1 ≠ y.1)
    (e : x.1 = u.1) (f : y.1 = v.1) : x = u := by
  apply Prod.ext e
  have asym : Covers lt x.1 y.1 → ¬ Covers lt y.1 x.1 :=
    fun p q => asymm_of lt p.1 q.1
  rw [copies_adj] at a b
  rw [← e,← f] at b
  rcases a with ⟨lo,_,p⟩ | ⟨_,hi,p⟩ <;> rcases b with ⟨lo',_,q⟩ | ⟨_,hi',q⟩
  · exact lo.trans lo'.symm
  · exact (asym (p.resolve_left ne) (q.resolve_left (Ne.symm ne))).elim
  · exact (asym (q.resolve_left ne) (p.resolve_left (Ne.symm ne))).elim
  · exact hi.trans hi'.symm

end PairGraph

open PairGraph
variable {lt : V → V → Prop} {A : Finset V}

/-- Both copies of a feedback vertex set suffice, for arbitrary residual trees. -/
theorem ForestAfter.lift [IsStrictOrder V lt] (h : ForestAfter (HasseAdj lt) A) :
    ForestAfter (lifted lt) (A ×ˢ univ) := by
  classical
  intro s hs live
  by_contra bad
  have outside (x) (hx : x ∈ s) : ∃ y ∈ s, lifted lt x y ∧ x.1 ≠ y.1 := by
    by_contra! no
    exact bad ⟨x,hx,fun y hy z hz a b =>
      unique_end a b ((no y hy a).symm.trans (no z hz b))⟩
  obtain ⟨v,hv,leaf⟩ := h (s.image Prod.fst) (hs.image _) (by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact away.mp (live x hx))
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,a,ne⟩ := outside x hx
  have same (z) (hz : z ∈ s) (b : lifted lt x z) : y.1 = z.1 := by
    by_cases eq : x.1 = z.1
    · obtain ⟨u,hu,c,nu⟩ := outside z hz
      have step : HasseAdj lt x.1 u.1 := by rw [eq]; exact project c nu
      have eu := leaf y.1 (mem_image_of_mem Prod.fst hy) u.1
        (mem_image_of_mem Prod.fst hu) (project a ne) step
      have ex := unique_start a c ne eq eu
      subst z
      exact absurd b (by rw [copies_adj]; grind)
    exact leaf y.1 (mem_image_of_mem Prod.fst hy) z.1 (mem_image_of_mem Prod.fst hz)
      (project a ne) (project b eq)
  exact bad ⟨x,hx,fun u hu v hv p q => unique_end p q ((same u hu p).symm.trans (same v hv q))⟩

/-- If the lift outside B is a forest, delete every original vertex hit
by B. The two copies need not have been deleted together. -/
theorem ForestAfter.project_pairs {B : Finset (Node V)}
    (h : ForestAfter (lifted lt) B) (live : ∀ x ∈ B, x.1 ∈ A) :
    ForestAfter (HasseAdj lt) A := by
  classical
  intro s hs ok
  let t := (s ×ˢ (univ : Finset Bool)).filter fun x =>
    ∃ y : Node V, y.1 ∈ s ∧ lifted lt x y ∧ x.1 ≠ y.1
  have base {x : Node V} (hx : x ∈ t) : x.1 ∈ s := (mem_product.mp (mem_filter.mp hx).1).1
  have ends {x y : V} (hx : x ∈ s) (hy : y ∈ s) (e : HasseAdj lt x y) (ne : x ≠ y) :
      ∃ p ∈ t, ∃ q ∈ t, p.1 = x ∧ q.1 = y ∧ lifted lt p q := by
    obtain ⟨i,j,a⟩ : ∃ i j : Bool, lifted lt (x,i) (y,j) := by
      rcases e with c | c
      · exact ⟨false,true,copies_adj.mpr (Or.inl ⟨rfl,rfl,Or.inr c⟩)⟩
      · exact ⟨true,false,copies_adj.mpr (Or.inr ⟨rfl,rfl,Or.inr c⟩)⟩
    exact ⟨(x,i),mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_univ _⟩,(y,j),hy,a,ne⟩,
      (y,j),mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_univ _⟩,(x,i),hx,Or.symm a,Ne.symm ne⟩,
      rfl,rfl,a⟩
  by_cases ht : t.Nonempty
  · obtain ⟨p,hp,leaf⟩ := h t ht (fun x hx hb => ok _ (base hx) (live x hb))
    obtain ⟨q,hq,e,ne⟩ := (mem_filter.mp hp).2
    have hqt : q ∈ t := mem_filter.mpr ⟨mem_product.mpr ⟨hq,mem_univ _⟩,p,base hp,Or.symm e,
      Ne.symm ne⟩
    have only (y) (hy : y ∈ s) (a : HasseAdj lt p.1 y) : q.1 = y := by
      have diff : p.1 ≠ y := by
        rintro rfl
        rcases a with c | c <;> exact c.2 _ c.1 c.1
      obtain ⟨u,hu,v,hv,eu,ev,b⟩ := ends (base hp) hy a diff
      have same : p = u := by
        by_contra neq
        have eq := leaf q hqt u hu e (mates eu.symm neq)
        exact ne (eu.symm.trans (congrArg Prod.fst eq.symm))
      subst u
      exact (congrArg Prod.fst (leaf q hqt v hv e b)).trans ev
    exact ⟨p.1,base hp,fun y hy z hz a b => (only y hy a).symm.trans (only z hz b)⟩
  · obtain ⟨x,hx⟩ := hs
    have only (y) (hy : y ∈ s) (a : HasseAdj lt x y) : x = y := by
      by_contra ne
      obtain ⟨p,hp,_⟩ := ends hx hy a ne
      exact ht ⟨p,hp⟩
    exact ⟨x,hx,fun y hy z hz a b => (only y hy a).symm.trans (only z hz b)⟩

theorem forest_pairs_iff [IsStrictOrder V lt] :
    ForestAfter (lifted lt) (A ×ˢ univ) ↔ ForestAfter (HasseAdj lt) A :=
  ⟨fun h => h.project_pairs (fun _ hx => (mem_product.mp hx).1),fun h => h.lift⟩

end HasseJump
