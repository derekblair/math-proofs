import MathProofs.Erdos151.RamseyTightChain
import MathProofs.Erdos151.RamseyCutCatalogue

/-! Assemble a family of numberings by selecting one root below a
supporting line. Only the branches below the line require certificates.
A branch may start from any member of the smaller family. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

abbrev Family := List (List ℕ)

/-- Check all possible degrees and residual edge counts below a supporting
line. The two ranges include the endpoints k+1 and e. -/
def checkCuts (k n e a b : ℕ) (lower : ℕ → ℕ) (cuts : List (ℕ × ℕ)) : Bool :=
  (List.range (k+2)).all fun d =>
    (List.range (e+1)).all fun c =>
      let q := n-(d+1)
      decide (q < cutoff k → lower q ≤ c → 2*c ≤ q*k →
        2*c + 2*(d*d) < a*d+b → (d,c) ∈ cuts)

theorem checkCuts_mem {k n e a b : ℕ} {lower : ℕ → ℕ} {cuts : List (ℕ × ℕ)}
    (ok : checkCuts k n e a b lower cuts = true) {d c : ℕ} (degree : d ≤ k+1) (edges : c ≤ e) :
    n-(d+1) < cutoff k → lower (n-(d+1)) ≤ c → 2*c ≤ (n-(d+1))*k →
      2*c + 2*(d*d) < a*d+b → (d,c) ∈ cuts := by
  simp only [checkCuts,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  exact ok d (by omega) c (by omega)

noncomputable section
open scoped Classical

def Known (V : Type*) (k n e : ℕ) (gs : Family) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V}, Thin G S k → S.card = n → mass G S = 2*e →
    ∃ g ∈ gs, ∃ f, Layout G S g f

def Branch (V : Type*) (k n e d c : ℕ) (gs : Family) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V}, Thin G S k → S.card = n → mass G S = 2*e →
    ∀ v ∈ S, (neighborsIn G S v).card = d → mass G (dual G S v) = 2*c →
      ∃ g ∈ gs, ∃ f, Layout G S g f

def Checked (base : Family) (k d t n : ℕ) (gs : Family) : Prop :=
  ∀ g ∈ base, ∃ cert, coversCuts g k d t n gs cert = true

variable {V : Type*} {k n e d c q t : ℕ} {base gs : Family}

theorem Checked.cons {g : List ℕ} {cert : List Record}
    (ok : coversCuts g k d t n gs cert = true) (rest : Checked base k d t n gs) :
    Checked (g :: base) k d t n gs := by
  intro x m
  rcases List.mem_cons.mp m with rfl|i
  · exact ⟨cert,ok⟩
  exact rest x i

theorem Checked.nil : Checked [] k d t n gs :=
  fun _ i => (List.not_mem_nil i).elim

theorem branch_of_checks (known : Known V k q c base)
    (ok : Checked base k d t n gs) (order : n = q+d+1) (budget : e = c+d+t) :
    Branch V (k+1) n e d c gs := by
  intro G S h size massS v i deg count
  have := dual_size (G := G) i
  obtain ⟨g,u,f,r⟩ := known (h.away i) (by omega) count
  obtain ⟨cert,pass⟩ := ok g u
  exact coversCuts_sound h i r pass size deg (by omega)

variable [Fintype V]

theorem assemble (a b : ℕ) (cuts : List (ℕ × ℕ)) (small : k ≤ 9)
    (score : (n-a)*(2*e) < n*b)
    (table : checkCuts k n e a b (edgeFloor k) cuts = true)
    (cases : ∀ z ∈ cuts, Branch V (k+1) n e z.1 z.2 gs) :
    Known V (k+1) n e gs := by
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

omit [Fintype V] in
theorem known2 : Known V 1 2 1 [tight2] :=
  fun h n m => ⟨tight2,List.mem_singleton.mpr rfl,layout2 h n m⟩

theorem known8 : Known V 3 8 10 [tight8] :=
  fun h n m => ⟨tight8,List.mem_singleton.mpr rfl,layout8 h n m⟩

theorem known11 : Known V 4 11 15 [tight11] :=
  fun h n m => ⟨tight11,List.mem_singleton.mpr rfl,layout11 h n m⟩

end
end Erdos151.ActiveCuts.RowMasks.CutSearch
