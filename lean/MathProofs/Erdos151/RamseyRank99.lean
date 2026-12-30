import MathProofs.Erdos151.RamseySlots99
import MathProofs.Erdos151.RamseyLocalNumbering
import MathProofs.Erdos151.RamseyWindow94
import MathProofs.Erdos151.RamseyFree99
import MathProofs.Erdos151.RamseyCopy67Bridge

/-! Supply a numbering only when every restored vertex passes the
prescribed local inequality. The three minimum-score stages use the
same test with different orders, budgets and slopes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99
open Slots99 PackedCuts.Local Window94

/-- The input family covers the smaller cut. Only passing completions
need an image, and its numbering may depend on the completion. -/
def Stage (V : Type) (k n e d c : ℕ) (R : ℕ → ℕ → Prop) (P : Graph → Prop) : Prop :=
  ∃ base : Family, Known V k (n-(d+1)) c base ∧
    ∀ g ∈ base, ∀ xs ∈ completions g k d (e-(c+d)),
      (∀ i ∈ slots g xs, R (degree g xs i) (total g xs i)) → Image P g n xs

variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v : V}
    {k n e d c a : ℕ} {R : ℕ → ℕ → Prop} {P : Graph → Prop}

theorem restore (test : Stage V k n e d c R P)
    (h : Thin G S (k+1)) (size : S.card = n) (m : mass G S = 2*e)
    (i : v ∈ S) (deg : (neighborsIn G S v).card = d) (cut : mass G (dual G S v) = 2*c)
    (rule : ∀ w ∈ S, R (neighborsIn G S w).card (rowsum G S w)) :
    ∃ g, P g ∧ ∃ f, Layout G S g f := by
  obtain ⟨base,known,check⟩ := test
  have := dual_size (G := G) i
  obtain ⟨g,u,f,r⟩ := known (h.away i) (by omega) cut
  have := h.cross i
  have := h.mass_split i
  obtain ⟨ws,p,nd,allW,enc,found⟩ := complete h i r deg (t := e-(c+d)) (by omega)
  have pass : ∀ b ∈ slots g (ws.map p),
      R (degree g (ws.map p) b) (total g (ws.map p) b) := by
    intro b j
    obtain ⟨hd,hs⟩ := Slots99.read h i r nd allW enc j
    rw [hd,hs]
    exact rule _ (point i r allW (p := p) (a := b) (legal.mp j))
  obtain ⟨target,ok,len,order,cert⟩ := check g u _ found pass
  exact ⟨target,ok,realize h i r (size.trans len.symm) nd allW enc cert⟩

def rank (a e d c x s : ℕ) : Prop :=
  2*c + 2*(d*d) + a*x + 2*s ≤ 2*e + 2*(x*x) + a*d

def Stages (V : Type) (k n e a : ℕ) (cuts : List (ℕ × ℕ)) (P : Graph → Prop) : Prop :=
  ∀ z ∈ cuts, Stage V k n e z.1 z.2 (rank a e z.1 z.2) P

theorem assemble {cuts : List (ℕ × ℕ)}
    (tests : Stages V k n e a cuts P)
    (h : Thin G S (k+1)) (size : S.card = n) (m : mass G S = 2*e)
    (best : Minimum G S a cuts) : ∃ g, P g ∧ ∃ f, Layout G S g f := by
  obtain ⟨x,i,b,j,eq,least⟩ := best
  refine restore (tests _ j) h size m i rfl eq ?_
  intro w l
  have bound := least w l
  unfold score at bound
  have := h.mass_split l
  change rank a e (neighborsIn G S x).card b (neighborsIn G S w).card (rowsum G S w)
  unfold rank
  omega

variable [Fintype V] {gs : Family}

theorem inner_known (tests : Stages V 4 14 23 8 Window94.inner (· ∈ gs)) :
    Known V 5 14 23 gs := by
  intro A T h n m
  exact assemble tests h n m (at23 h n m)

theorem middle_known (tests : Stages V 5 19 40 5 Window94.middle (· ∈ gs)) :
    Known V 6 19 40 gs := by
  intro A T h n m
  exact assemble tests h n m (at40 h n m)

open Positive97 in
theorem copy (tests : Stages (Fin 34) 6 25 67 6 Window94.outer
    (fun g => Free99.Excluded g ∨ Covered g))
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph univ v).card = 8 ∧
      mass r.graph (dual r.graph univ v) = 134) : Contains34 X := by
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin,cut.1] at size
  have n : (dual r.graph univ v).card = 25 := by omega
  have h := r.thin34.away (mem_univ v)
  obtain ⟨g,p,f,layout⟩ := assemble tests h n cut.2 (at67 h n cut.2)
  apply of_layout r layout cut.1
  rcases p with no|yes
  · intro xs j
    obtain ⟨m,pass⟩ := List.mem_filter.mp j
    exact (no xs m pass).elim
  exact yes.support

end Erdos151.ActiveCuts.RowMasks.CutSearch.Rank99

namespace Erdos151.MarkSums
open ActiveCuts.RowMasks.CutSearch

theorem Copy67.of_stages (tests : Rank99.Stages (Fin 34) 6 25 67 6 Window94.outer
    (fun g => Positive97.Free99.Excluded g ∨ Positive97.Covered g)) : Copy67 := by
  intro lo hi X r v cut
  exact Rank99.copy tests r v cut

end Erdos151.MarkSums
