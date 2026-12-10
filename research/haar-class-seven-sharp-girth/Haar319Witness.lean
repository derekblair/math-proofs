import Lean

/-! Kernel replay of the literal #319 cycles in a packed triangular matrix walk.
This file does not certify the exhaustive girth lower bound or identify the walk with a Mathlib group. -/
namespace Haar319

abbrev Mat := Array Nat
abbrev State := Bool × Mat

def P : Nat := 251
def dim : Nat := 8
def idx (i j : Nat) : Nat := i * (15-i) / 2 + j - i - 1
def ident : Mat := Array.replicate 28 0
def yWeights : Array Nat := #[3,5,11,17,37,67,101]
def weight (c : Fin 3) (j : Nat) : Nat := if c.val = 1 then 1 else yWeights[j-1]!

/-- Appending I+S uses the old previous column. Appending its inverse solves R(I+S)=M
row by row using the new previous column. The triangular diagonal is implicit. -/
def stepMat (positive : Bool) (c : Fin 3) (m : Mat) : Mat := Id.run do
  if c.val = 0 then return m
  let mut out := m
  for i in [0:dim-1] do
    for j in [i+1:dim] do
      let current := m[idx i j]!
      let source := if positive then m else out
      let prev := if j = i+1 then 1 else source[idx i (j-1)]!
      let term := prev * weight c j % P
      let next := if positive then (current + term) % P else (current + P - term) % P
      out := out.set! (idx i j) next
  return out

def step (s : State) (p : Fin 3) : State := (!s.1, stepMat s.1 p s.2)

def start : State := (true, ident)

def key (s : State) : Nat :=
  s.2.foldl (fun k x => k*256+x) (if s.1 then 1 else 0)

def penultimateTrace : State → List (Fin 3) → List State
  | _, [] => []
  | s, p :: w => s :: penultimateTrace (step s p) w

def walk (s : State) (w : List (Fin 3)) : State := w.foldl step s

def w46 : List (Fin 3) := [0,2,1,0,2,1,0,1,2,0,1,2,1,2,0,1,2,0,2,1,0,2,1,0,2,1,0,2,1,0,1,2,0,1,2,1,2,0,1,2,0,2,1,0,2,1]
def w64 : List (Fin 3) := [0,1,0,1,2,0,1,0,2,1,0,2,1,2,1,0,2,1,2,1,0,2,1,2,0,1,2,0,1,0,1,2,0,1,2,1,2,0,1,2,0,1,0,2,1,0,1,0,2,1,0,1,0,2,1,0,2,1,2,0,1,2,1,2]

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem lengths : w46.length = 46 ∧ w64.length = 64 := by decide +kernel

theorem close46 : walk start w46 = start := by decide +kernel
theorem close64 : walk start w64 = start := by decide +kernel

theorem keys46 : ((penultimateTrace start w46).map key).Nodup := by decide +kernel
theorem keys64 : ((penultimateTrace start w64).map key).Nodup := by decide +kernel

theorem node_trace_nodup {s : State} {w : List (Fin 3)}
    (h : ((penultimateTrace s w).map key).Nodup) : (penultimateTrace s w).Nodup :=
  by
    generalize penultimateTrace s w = xs at *
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons, List.nodup_cons] at h
      apply List.nodup_cons.mpr
      exact ⟨fun hm => h.1 (List.mem_map.mpr ⟨x,hm,rfl⟩), ih h.2⟩

theorem vertices46 : (penultimateTrace start w46).Nodup :=
  node_trace_nodup keys46
theorem vertices64 : (penultimateTrace start w64).Nodup :=
  node_trace_nodup keys64

#print axioms lengths
#print axioms close46
#print axioms close64
#print axioms vertices46
#print axioms vertices64
end Haar319
