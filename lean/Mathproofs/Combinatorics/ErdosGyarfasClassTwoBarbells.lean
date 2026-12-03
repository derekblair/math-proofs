import Mathlib

/-! Pure-kernel checks of the 38 literal barbell geometries used in the
last class-two ladder packet. The general voltage-lifting lemma and the
five separate localized-lattice certificates are not formalized here. -/
namespace Mathproofs.ErdosGyarfasClassTwoBarbells

set_option maxRecDepth 4096
set_option maxHeartbeats 0

structure Chart where
  matrix : List (List Nat)
  first : List Nat
  second : List Nat
  bridge : List Nat

def forward (M : List (List Nat)) (u v : Nat) : Bool :=
  let q := 3 ^ M.length
  let a := u / q
  let b := v / q
  let x := u % q
  let y := v % q
  if a < 5 ∧ b = a + 5 then
    x == y
  else if a + 1 = b ∧ b < 5 then
    x == y
  else if 5 ≤ a ∧ a + 1 = b ∧ b < 10 then
    (List.range M.length).all fun i =>
      ((x / (3 ^ i) + (M.getD i []).getD (a - 5) 0) % 3) ==
        ((y / (3 ^ i)) % 3)
  else
    false

def adjacent (M : List (List Nat)) (u v : Nat) : Bool :=
  forward M u v || forward M v u

def pathFrom (M : List (List Nat)) (a : Nat) : List Nat → Bool
  | [] => true
  | b :: rest => adjacent M a b && pathFrom M b rest

def path (M : List (List Nat)) : List Nat → Bool
  | [] => true
  | a :: rest => pathFrom M a rest

def simple (bound : Nat) (w : List Nat) : Bool :=
  decide w.Nodup && w.all (fun j => decide (j < bound))

def closed (M : List (List Nat)) (w : List Nat) : Bool :=
  path M w && adjacent M (w.getLastD 0) (w.headD 0)

def dyadicCycleSize (n : Nat) : Bool :=
  (n == 4) || (n == 8) || (n == 16)

def check (C : Chart) : Bool :=
  let bound := 10 * 3 ^ C.matrix.length
  let len := 2 * (C.first.length + C.second.length) + 4 * (C.bridge.length - 1)
  simple bound C.first && simple bound C.second && simple bound C.bridge &&
  C.first.all (fun x => !(C.second.contains x)) &&
  closed C.matrix C.first && closed C.matrix C.second && path C.matrix C.bridge &&
  dyadicCycleSize C.first.length && dyadicCycleSize C.second.length &&
  decide (2 ≤ C.bridge.length) &&
  C.first.contains (C.bridge.headD bound) &&
  C.second.contains (C.bridge.getLastD bound) &&
  ((C.bridge.drop 1).dropLast).all (fun x => !(C.first.contains x || C.second.contains x)) &&
  ((len == 32) || (len == 64))

def chart0 : Chart := ⟨[[1, 0, 0, 0]], [6, 9, 24, 21], [4, 7, 22, 19], [6, 3, 0, 15, 19]⟩
theorem checked0 : check chart0 = true := by decide

def chart1 : Chart := ⟨[[1, 0, 0, 1]], [3, 6, 21, 18], [1, 4, 19, 22, 7, 10, 13, 28, 24, 9, 12, 27, 26, 23, 20, 16], [18, 17, 2, 5, 8, 11, 26]⟩
theorem checked1 : check chart1 = true := by decide

def chart2 : Chart := ⟨[[1, 0, 0, 2]], [4, 7, 22, 19], [3, 6, 21, 18], [4, 1, 16, 20, 5, 8, 23, 26, 11, 14, 29, 24, 21]⟩
theorem checked2 : check chart2 = true := by decide

def chart3 : Chart := ⟨[[1, 0, 1, 0]], [9, 12, 27, 24], [0, 3, 18, 17, 2, 5, 20, 23, 8, 11, 14, 29, 26, 22, 19, 15], [9, 6, 21, 25, 10, 7, 22]⟩
theorem checked3 : check chart3 = true := by decide

def chart4 : Chart := ⟨[[1, 0, 1, 1]], [4, 7, 22, 19], [3, 6, 21, 18], [4, 1, 16, 20, 5, 8, 23, 24, 28, 13, 10, 25, 21]⟩
theorem checked4 : check chart4 = true := by decide

def chart5 : Chart := ⟨[[1, 0, 1, 2]], [3, 6, 21, 18], [1, 4, 19, 22, 26, 28, 13, 10, 25, 27, 12, 9, 24, 23, 20, 16], [18, 17, 2, 5, 8, 11, 26]⟩
theorem checked5 : check chart5 = true := by decide

def chart6 : Chart := ⟨[[1, 0, 2, 0]], [1, 4, 7, 10, 25, 23, 20, 16], [0, 3, 6, 9, 24, 22, 19, 15], [23, 8, 11, 14, 29, 26, 21, 18, 3]⟩
theorem checked6 : check chart6 = true := by decide

def chart7 : Chart := ⟨[[1, 0, 2, 1]], [3, 6, 9, 12, 27, 26, 21, 18], [1, 4, 19, 22, 24, 28, 13, 10, 25, 29, 14, 11, 8, 23, 20, 16], [18, 17, 2, 5, 20]⟩
theorem checked7 : check chart7 = true := by decide

def chart8 : Chart := ⟨[[1, 0, 2, 2]], [1, 4, 7, 10, 25, 23, 20, 16], [0, 3, 6, 21, 18, 17, 2, 5, 8, 11, 14, 29, 24, 22, 19, 15], [10, 13, 28, 26, 11]⟩
theorem checked8 : check chart8 = true := by decide

def chart9 : Chart := ⟨[[1, 1, 0, 0]], [7, 10, 25, 22], [6, 9, 24, 21], [7, 4, 19, 23, 26, 11, 8, 5, 2, 17, 18, 3, 6]⟩
theorem checked9 : check chart9 = true := by decide

def chart10 : Chart := ⟨[[1, 1, 0, 1]], [6, 9, 24, 21], [0, 3, 18, 22, 7, 4, 19, 15], [9, 12, 27, 26, 11, 8, 5, 20, 16, 1, 4]⟩
theorem checked10 : check chart10 = true := by decide

def chart11 : Chart := ⟨[[1, 1, 0, 2]], [3, 6, 9, 12, 27, 25, 22, 18], [1, 4, 7, 10, 13, 28, 26, 23, 8, 11, 14, 29, 24, 21, 20, 16], [3, 0, 15, 19, 4]⟩
theorem checked11 : check chart11 = true := by decide

def chart12 : Chart := ⟨[[1, 1, 1, 0]], [9, 12, 27, 24], [0, 3, 18, 17, 2, 5, 20, 21, 25, 28, 13, 10, 7, 4, 19, 15], [24, 23, 8, 11, 26, 22, 7]⟩
theorem checked12 : check chart12 = true := by decide

def chart13 : Chart := ⟨[[1, 1, 1, 1]], [1, 4, 7, 22, 18, 17, 2, 5, 8, 11, 14, 29, 25, 21, 20, 16], [0, 3, 6, 9, 24, 23, 19, 15], [7, 10, 13, 28, 24]⟩
theorem checked13 : check chart13 = true := by decide

def chart14 : Chart := ⟨[[1, 1, 1, 2]], [3, 6, 21, 25, 10, 7, 22, 18], [1, 4, 19, 23, 8, 5, 20, 16], [25, 27, 12, 9, 24, 29, 14, 11, 8]⟩
theorem checked14 : check chart14 = true := by decide

def chart15 : Chart := ⟨[[1, 1, 2, 0]], [3, 6, 9, 12, 27, 24, 22, 18], [1, 4, 7, 10, 13, 28, 25, 23, 8, 11, 14, 29, 26, 21, 20, 16], [3, 0, 15, 19, 4]⟩
theorem checked15 : check chart15 = true := by decide

def chart16 : Chart := ⟨[[1, 2, 0, 0]], [6, 9, 24, 21], [1, 4, 7, 10, 25, 22, 20, 16], [21, 19, 4]⟩
theorem checked16 : check chart16 = true := by decide

def chart17 : Chart := ⟨[[1, 2, 0, 1]], [1, 4, 7, 22, 25, 29, 14, 11, 26, 23, 18, 17, 2, 5, 20, 16], [0, 3, 6, 9, 24, 21, 19, 15], [7, 10, 13, 28, 24]⟩
theorem checked17 : check chart17 = true := by decide

def chart18 : Chart := ⟨[[1, 2, 0, 2]], [1, 4, 7, 22, 25, 10, 13, 28, 26, 23, 18, 17, 2, 5, 20, 16], [0, 3, 6, 9, 24, 21, 19, 15], [26, 11, 14, 29, 24]⟩
theorem checked18 : check chart18 = true := by decide

def chart19 : Chart := ⟨[[1, 2, 1, 0]], [4, 7, 10, 13, 28, 25, 21, 19], [3, 6, 9, 12, 27, 24, 23, 18], [4, 1, 16, 20, 22, 26, 11, 8, 23]⟩
theorem checked19 : check chart19 = true := by decide

def chart20 : Chart := ⟨[[1, 2, 2, 0]], [9, 12, 27, 24], [0, 3, 18, 23, 25, 28, 13, 10, 7, 22, 20, 16, 1, 4, 19, 15], [9, 6, 21, 26, 11, 8, 23]⟩
theorem checked20 : check chart20 = true := by decide

def chart21 : Chart := ⟨[[1, 2, 2, 2]], [6, 9, 24, 29, 14, 11, 26, 21], [5, 8, 23, 25, 10, 7, 22, 20], [6, 3, 0, 15, 19, 4, 1, 16, 20]⟩
theorem checked21 : check chart21 = true := by decide

def chart22 : Chart := ⟨[[0, 1, 0, 0]], [9, 12, 27, 24], [0, 3, 18, 15], [24, 21, 20, 5, 8, 23, 19, 4, 7, 10, 25, 22, 18]⟩
theorem checked22 : check chart22 = true := by decide

def chart23 : Chart := ⟨[[0, 1, 0, 1]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 25, 29, 14, 11, 26, 27, 12, 9, 6, 3]⟩
theorem checked23 : check chart23 = true := by decide

def chart24 : Chart := ⟨[[0, 1, 0, 2]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 10, 13, 28, 26, 11, 8, 5, 20, 21, 6, 3]⟩
theorem checked24 : check chart24 = true := by decide

def chart25 : Chart := ⟨[[0, 1, 1, 0]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 26, 11, 8, 23, 24, 27, 12, 9, 6, 3]⟩
theorem checked25 : check chart25 = true := by decide

def chart26 : Chart := ⟨[[0, 1, 1, 1]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 26, 11, 8, 5, 2, 17, 20, 21, 6, 3]⟩
theorem checked26 : check chart26 = true := by decide

def chart27 : Chart := ⟨[[0, 1, 1, 2]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 26, 11, 8, 5, 2, 17, 20, 21, 6, 3]⟩
theorem checked27 : check chart27 = true := by decide

def chart28 : Chart := ⟨[[0, 1, 2, 0]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 10, 25, 23, 8, 5, 2, 17, 20, 21, 6, 3]⟩
theorem checked28 : check chart28 = true := by decide

def chart29 : Chart := ⟨[[0, 1, 2, 1]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 10, 25, 23, 8, 5, 2, 17, 20, 21, 6, 3]⟩
theorem checked29 : check chart29 = true := by decide

def chart30 : Chart := ⟨[[0, 1, 2, 2]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 24, 29, 14, 11, 8, 5, 20, 21, 6, 3]⟩
theorem checked30 : check chart30 = true := by decide

def chart31 : Chart := ⟨[[0, 0, 1, 0]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 26, 11, 8, 23, 24, 27, 12, 9, 6, 3]⟩
theorem checked31 : check chart31 = true := by decide

def chart32 : Chart := ⟨[[0, 0, 1, 1]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 26, 11, 8, 5, 20, 23, 24, 9, 6, 3]⟩
theorem checked32 : check chart32 = true := by decide

def chart33 : Chart := ⟨[[0, 0, 1, 2]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 26, 11, 8, 5, 20, 23, 24, 9, 6, 3]⟩
theorem checked33 : check chart33 = true := by decide

def chart34 : Chart := ⟨[[0, 0, 0, 1]], [1, 4, 19, 16], [0, 3, 18, 15], [4, 7, 22, 25, 29, 14, 11, 26, 27, 12, 9, 6, 3]⟩
theorem checked34 : check chart34 = true := by decide

def chart35 : Chart := ⟨[[1, 0, 0, 0], [0, 1, 0, 0]], [18, 27, 72, 63], [0, 9, 54, 66, 21, 12, 3, 48, 58, 13, 22, 31, 76, 67, 55, 45], [63, 60, 15, 24, 69, 57, 12]⟩
theorem checked35 : check chart35 = true := by decide

def chart36 : Chart := ⟨[[0, 1, 0, 0], [0, 0, 1, 0]], [1, 10, 55, 46], [0, 9, 54, 45], [10, 19, 28, 73, 70, 60, 15, 24, 69, 72, 27, 18, 9]⟩
theorem checked36 : check chart36 = true := by decide

def chart37 : Chart := ⟨[[0, 0, 1, 0], [0, 0, 0, 1]], [1, 10, 55, 46], [0, 9, 54, 45], [10, 19, 64, 74, 29, 20, 11, 56, 65, 72, 27, 18, 9]⟩
theorem checked37 : check chart37 = true := by decide


def certifiedCharts : List Chart :=
  [chart0, chart1, chart2, chart3, chart4, chart5, chart6, chart7, chart8, chart9, chart10, chart11, chart12, chart13, chart14, chart15, chart16, chart17, chart18, chart19, chart20, chart21, chart22, chart23, chart24, chart25, chart26, chart27, chart28, chart29, chart30, chart31, chart32, chart33, chart34, chart35, chart36, chart37]

theorem certifiedCharts_count : certifiedCharts.length = 38 := rfl
theorem all_barbells_checked : certifiedCharts.all check = true := by
  simp [certifiedCharts, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37]

#print axioms all_barbells_checked
end Mathproofs.ErdosGyarfasClassTwoBarbells
