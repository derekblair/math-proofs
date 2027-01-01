import MathProofs.Erdos151.RamseyBlock19E37
import MathProofs.Erdos151.RamseyBlock20E44

/-! Select a cut below a supporting line for any graph through a
given edge count. At order 26 just two families suffice. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts

def Forbidden (V : Type) (n e d c : ℕ) : Prop :=
  ∀ {G : SimpleGraph V} {S : Finset V}, Thin G S 7 → S.card = n → mass G S ≤ 2*e →
    ∀ v ∈ S, (neighborsIn G S v).card = d → mass G (dual G S v) = 2*c → False

variable {V : Type} [Fintype V] {n e d q c t : ℕ}

theorem via_budget {gs : Family} (known : Known V 6 q c gs)
    (test : Blocked gs 6 d t) (order : n = q+d+1) (cost : e = c+d+t) :
    Forbidden V n e d c := by
  intro G S h size small v m num count
  have := dual_size (G := G) m
  exact test.exclude known h m num (by omega) count (by omega)

theorem via_window (order : n = q+d+1) (many : 6 ≤ d)
    (lo : 19 ≤ q) (hi : q ≤ 21) (small : c ≤ 8*q-116) :
    Forbidden V n e d c := by
  intro G S h size _ v m num count
  have := dual_size (G := G) m
  have low := NoSix.lower (V := V) no_six h m (by omega) (by omega) (by omega)
  omega

theorem from_cuts (a b : ℕ) (cuts : List (ℕ × ℕ))
    (score : (n-a)*(2*e) < n*b)
    (table : checkCuts 6 n e a b FloorCascade.six cuts = true)
    (cases : ∀ z ∈ cuts, Forbidden V n e z.1 z.2) : Floor V 7 n (e+1) := by
  intro G S h size
  by_contra! small
  obtain ⟨_,even⟩ := mass_even G S
  have upper : mass G S ≤ 2*e := by omega
  have line : S.card * b ≤ (S.card-a) * mass G S := by
    apply h.line_bound
    intro v m
    by_contra! lt
    have := h.mass_split m
    have := dual_size (G := G) m
    obtain ⟨c,eq⟩ := mass_even G (dual G S v)
    have order : n-((neighborsIn G S v).card+1) = (dual G S v).card := by omega
    have cut := checkCuts_mem table (h.deg m) (c := c) (by omega)
    rw [order] at cut
    have ub := (h.away m).outside (empty_subset _)
    simp only [card_empty,zero_mul,add_zero,sum_empty] at ub
    have low := FloorCascade.atSix tight_six_floors (h.away m)
    have chosen := cut (edge_bounds 6 (by decide) (h.away m)).1 (by omega) (by omega) (by omega)
    exact cases _ chosen h size upper v m rfl eq
  rw [size] at line
  exact (not_lt_of_ge (line.trans (Nat.mul_le_mul_left _ upper))) score

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

theorem floor26 : Floor V 7 26 73 := by
  refine from_cuts (n := 26) (e := 72) 8 100 [(5,44),(6,37)] (by decide)
    (by decide +kernel) ?_
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact via_budget covered20_44 block26_20_44 rfl rfl
  exact via_budget covered19_37 block26_19_37 rfl rfl

end Erdos151.ActiveCuts.RowMasks.CutSearch.PackedCuts
