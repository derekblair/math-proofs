import MathProofs.Erdos151.RamseyWindow94

/-! Minimum-score choices for the 68-edge search. The 14/23
and 19/40 stages use Window94.at23 and Window94.at40. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window95
open ActiveCuts.RowMasks.CutSearch Window94

variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def first17 : List (ℕ × ℕ) :=
  [(2,10),(2,11),(3,7),(3,8),(4,4)]

theorem at17 (h : Thin G S 5) (n : S.card = 13) (m : mass G S = 34) :
    Minimum G S 5 first17 := by
  exact Window94.choose (a := 5) (n := 13) (k := 4) (e := 17) (b := 21) (f := edgeFloor 4)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 4 (by decide) t).2) (by decide +kernel)

def first18 : List (ℕ × ℕ) :=
  [(2,10),(2,11),(2,12),(3,7),(3,8),(3,9),
   (4,4),(4,5)]

theorem at18 (h : Thin G S 5) (n : S.card = 13) (m : mass G S = 36) :
    Minimum G S 5 first18 := by
  exact Window94.choose (a := 5) (n := 13) (k := 4) (e := 18) (b := 23) (f := edgeFloor 4)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 4 (by decide) t).2) (by decide +kernel)

def atMinimum : List (ℕ × ℕ) :=
  [(3,15)]

theorem at24 (h : Thin G S 6) (n : S.card = 17) (m : mass G S = 48) :
    Minimum G S 2 atMinimum := by
  exact Window94.choose (a := 2) (n := 17) (k := 5) (e := 24) (b := 43) (f := edgeFloor 5)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 5 (by decide) t).2) (by decide +kernel)

def next25 : List (ℕ × ℕ) :=
  [(2,20),(3,15),(3,16)]

theorem at25 (h : Thin G S 6) (n : S.card = 17) (m : mass G S = 50) :
    Minimum G S 2 next25 := by
  exact Window94.choose (a := 2) (n := 17) (k := 5) (e := 25) (b := 45) (f := edgeFloor 5)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 5 (by decide) t).2) (by decide +kernel)

def next26 : List (ℕ × ℕ) :=
  [(2,20),(3,15),(3,16)]

theorem at26 (h : Thin G S 6) (n : S.card = 17) (m : mass G S = 52) :
    Minimum G S 2 next26 := by
  exact Window94.choose (a := 2) (n := 17) (k := 5) (e := 26) (b := 46) (f := edgeFloor 5)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 5 (by decide) t).2) (by decide +kernel)

def middle33 : List (ℕ × ℕ) :=
  [(2,25),(2,26),(3,20),(3,21),(3,22),(3,23),
   (4,15),(4,16),(4,17)]

theorem at33 (h : Thin G S 6) (n : S.card = 18) (m : mass G S = 66) :
    Minimum G S 3 middle33 := by
  exact Window94.choose (a := 3) (n := 18) (k := 5) (e := 33) (b := 56) (f := edgeFloor 5)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 5 (by decide) t).2) (by decide +kernel)

def middle34 : List (ℕ × ℕ) :=
  [(2,25),(2,26),(2,27),(3,20),(3,21),(3,22),
   (3,23),(4,15),(4,16),(4,17),(4,18)]

theorem at34 (h : Thin G S 6) (n : S.card = 18) (m : mass G S = 68) :
    Minimum G S 3 middle34 := by
  exact Window94.choose (a := 3) (n := 18) (k := 5) (e := 34) (b := 57) (f := edgeFloor 5)
    h n m (by decide) (by decide) (fun _ t => (edge_bounds 5 (by decide) t).2) (by decide +kernel)

def outer : List (ℕ × ℕ) :=
  [(4,44),(5,37),(5,38),(5,39),(5,40),(6,30),
   (6,31),(6,32),(6,33),(6,34),(7,24),(7,25),
   (7,26)]

theorem at68 (h : Thin G S 7) (n : S.card = 25) (m : mass G S = 136) :
    Minimum G S 10 Window95.outer := by
  refine Window94.choose (a := 10) (n := 25) (k := 6) (e := 68) (b := 82) (f := raised) h n m (by decide)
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

end Erdos151.Window95
