import MathProofs.Erdos151.RamseyCutFamily
import MathProofs.Erdos151.RamseyTightFloors

/-! Root at a minimum of the adjusted deletion score. This allows
the restoration search to discard a candidate whenever a different
vertex has smaller score. The three lists give degrees and cut sizes. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window94
open ActiveCuts.RowMasks.CutSearch

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

def score (G : SimpleGraph V) (S : Finset V) (v : V) :=
  mass G (dual G S v) + 2*((neighborsIn G S v).card * (neighborsIn G S v).card)

def Minimum (G : SimpleGraph V) (S : Finset V) (a : ℕ) (cuts : List (ℕ × ℕ)) : Prop :=
  ∃ v ∈ S, ∃ c, ((neighborsIn G S v).card,c) ∈ cuts ∧ mass G (dual G S v) = 2*c ∧
    ∀ w ∈ S, score G S v + a*(neighborsIn G S w).card ≤
      score G S w + a*(neighborsIn G S v).card

theorem choose {k n e a b : ℕ} {cuts : List (ℕ × ℕ)} {f : ℕ → ℕ}
    (h : Thin G S (k+1)) (size : S.card = n) (m : mass G S = 2*e)
    (small : k ≤ 9) (lt : (n-a)*(2*e) < n*b)
    (bound : ∀ T, Thin G T k → 2*f T.card ≤ mass G T)
    (table : checkCuts k n e a b f cuts = true) : Minimum G S a cuts := by
  let rank := fun x => score G S x + (a*(k+1) - a*(neighborsIn G S x).card)
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro eq; rw [eq,zero_mul] at lt; omega)
  obtain ⟨v,i,least⟩ := exists_min_image S rank (card_pos.mp (by omega))
  have best (w) (j : w ∈ S) : score G S v + a*(neighborsIn G S w).card ≤
      score G S w + a*(neighborsIn G S v).card := by
    have le := least w j
    unfold rank at le
    have := Nat.mul_le_mul_left a (h.deg i)
    have := Nat.mul_le_mul_left a (h.deg j)
    omega
  have low : score G S v < a*(neighborsIn G S v).card + b := by
    by_contra! high
    have line : S.card*b ≤ (S.card-a)*mass G S := by
      apply h.line_bound
      intro w j
      have := best w j
      change _ ≤ score G S w
      omega
    rw [size,m] at line
    omega
  obtain ⟨c,eq⟩ := mass_even G (dual G S v)
  refine ⟨v,i,c,?_,eq,best⟩
  have r := h.away i
  have lim := (edge_bounds k small r).1
  have lower := bound _ r
  have ub := r.outside (empty_subset _)
  simp only [card_empty,zero_mul,add_zero,sum_empty] at ub
  have := h.mass_split i
  have := dual_size (G := G) i
  have order : n-((neighborsIn G S v).card+1) = (dual G S v).card := by omega
  have cut := checkCuts_mem table (h.deg i) (c := c) (by omega)
  rw [order] at cut
  unfold score at low
  exact cut lim (by omega) (by omega) (by omega)

def inner : List (ℕ × ℕ) := [(3,10),(3,11),(3,12),(4,7),(4,8),(4,9),(5,4)]
def middle : List (ℕ × ℕ) :=
  [(3,25),(3,26),(3,27),(4,20),(4,21),(4,22),(4,23),(5,15),(5,16)]
def outer : List (ℕ × ℕ) :=
  [(4,44),(4,45),(4,46),(5,37),(5,38),(5,39),(5,40),(6,30),(6,31),(6,32)]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem at23 (h : Thin G S 5) (n : S.card = 14) (m : mass G S = 46) :
    Minimum G S 8 inner := by
  exact choose (a := 8) (n := 14) (k := 4) (e := 23) (b := 20) (f := edgeFloor 4) h n m (by decide)
    (by decide) (fun _ t => (edge_bounds 4 (by decide) t).2) (by decide +kernel)

theorem at40 (h : Thin G S 6) (n : S.card = 19) (m : mass G S = 80) :
    Minimum G S 5 middle := by
  exact choose (a := 5) (n := 19) (k := 5) (e := 40) (b := 59) (f := edgeFloor 5) h n m (by decide)
    (by decide) (fun _ t => (edge_bounds 5 (by decide) t).2) (by decide +kernel)

def raised (q : ℕ) :=
  if q = 19 then 37 else if q = 20 then 44 else if q = 21 then 51 else edgeFloor 6 q

theorem at67 (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 134) :
    Minimum G S 6 outer := by
  refine choose (a := 6) (n := 25) (k := 6) (e := 67) (b := 102) (f := raised) h n m (by decide)
    (by decide) ?_ (by decide +kernel)
  intro T t
  unfold raised
  split
  next i => exact tight_six_floors.1 t i
  split
  next i => exact tight_six_floors.2.1 t i
  split
  next i => exact tight_six_floors.2.2 t i
  exact (edge_bounds 6 (by decide) t).2

end Erdos151.Window94
