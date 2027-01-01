import MathProofs.Erdos151.RamseyLocalNumbering

/-! Cover by graphs satisfying a property. Use the deletion identity
before choosing any particular numbering, as in CutSearch.assemble. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local

def Cover (V : Type*) (k n e : ℕ) (P : Graph → Prop) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V}, Thin G S k → S.card = n → mass G S = 2*e →
    ∃ g, P g ∧ ∃ f, Layout G S g f

def AtCut (V : Type*) (k n e d c : ℕ) (P : Graph → Prop) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V}, Thin G S k → S.card = n → mass G S = 2*e →
    ∀ v ∈ S, (neighborsIn G S v).card = d → mass G (dual G S v) = 2*c →
      ∃ g, P g ∧ ∃ f, Layout G S g f

variable {V : Type*} {P : Graph → Prop} {k n e d c q t : ℕ}

theorem advance (inner : Cover V k q c (Step P k d t n))
    (order : n = q+d+1) (budget : e = c+d+t) :
    AtCut V (k+1) n e d c P := by
  intro G S h size massS v i deg count
  have := dual_size (G := G) i
  obtain ⟨a,u,f,r⟩ := inner (h.away i) (by omega) count
  obtain ⟨ws,p,nd,allW,enc,found⟩ := complete h i r deg (t := t) (by omega)
  obtain ⟨target,prop,len,slots,test⟩ := u _ found
  exact ⟨target,prop,realize h i r (size.trans len.symm) nd allW enc test⟩

theorem via {gs : Family} (known : Known V k q c gs)
    (ok : Each (Step P k d t n) gs) (order : n = q+d+1) (budget : e = c+d+t) :
    AtCut V (k+1) n e d c P := by
  refine advance ?_ order budget
  intro A S h size m
  obtain ⟨g,i,r⟩ := known h size m
  exact ⟨g,ok g i,r⟩

theorem cover [Fintype V] (a b : ℕ) (cuts : List (ℕ × ℕ)) (small : k ≤ 9)
    (score : (n-a)*(2*e) < n*b)
    (table : checkCuts k n e a b (edgeFloor k) cuts = true)
    (cases : ∀ z ∈ cuts, AtCut V (k+1) n e z.1 z.2 P) :
    Cover V (k+1) n e P := by
  intro G S h size massS
  by_contra out
  have line : S.card * b ≤ (S.card-a) * mass G S := by
    apply h.line_bound
    intro v i
    by_contra! lt
    have r := h.away i
    obtain ⟨lim,lb⟩ := edge_bounds k small r
    obtain ⟨c,eq⟩ := mass_even G (dual G S v)
    have ub := r.outside (empty_subset _)
    simp only [card_empty,zero_mul,add_zero,sum_empty] at ub
    have := h.mass_split i
    have := dual_size (G := G) i
    have order : n-((neighborsIn G S v).card+1) = (dual G S v).card := by omega
    have cut := checkCuts_mem table (h.deg i) (c := c) (by omega)
    rw [order] at cut
    have entry := cut lim (by omega) (by omega) (by omega)
    exact out (cases _ entry h size massS v i rfl eq)
  rw [size,massS] at line
  exact (not_lt_of_ge line) score

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts.Local
