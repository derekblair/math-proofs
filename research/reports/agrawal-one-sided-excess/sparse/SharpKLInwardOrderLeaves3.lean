import SharpKLInwardOrderTerminal

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def orderLeafBatch12 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 8 10 32 32 38 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 9 32 38 44 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 10 32 38 44 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 16 32 26 29 16 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 10 11 32 29 38 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 11 32 38 44 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 11 12 32 29 38 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 11 12 32 38 44 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 16 32 29 38 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 14 32 38 44 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 16 32 38 44 16 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 8 10 32 44 48 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 48 54 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 11 32 44 50 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 12 32 44 50 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 50 54 16 1024 64 16, inwardTerminalDen 64)
]

theorem orderLeafBatch12_ok : orderLeafBatch12.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch13 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 12 13 32 44 50 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 14 32 44 50 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 14 32 50 54 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 44 50 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 16 32 50 54 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 54 58 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 58 64 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 54 58 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 58 64 16 1024 128 16, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 10 32 64 72 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 72 84 16 1024 64 8, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 11 32 64 72 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 12 32 64 72 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 11 32 72 84 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 12 32 72 84 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 13 32 54 58 16 1024 16 16, inwardTerminalDen 16)
]

theorem orderLeafBatch13_ok : orderLeafBatch13.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch14 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 12 13 32 58 64 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 14 32 54 60 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 14 32 60 64 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 13 32 64 72 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 14 32 64 72 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 15 32 54 60 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 15 32 60 64 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 54 60 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 60 64 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 15 32 64 72 16 1024 128 16, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 15 16 32 64 68 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 68 72 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 13 32 72 84 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 14 32 72 76 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 13 14 32 76 84 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 15 32 72 76 16 1024 32 16, inwardTerminalDen 32)
]

theorem orderLeafBatch14_ok : orderLeafBatch14.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch15 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 14 15 32 76 84 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 16 32 72 76 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 76 84 16 1024 128 16, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 10 32 84 104 16 1024 128 8, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 12 32 84 92 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 92 104 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 104 128 16 1024 64 8, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 104 116 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 116 128 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 14 32 84 92 16 1024 128 16, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 13 32 92 104 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 14 32 92 104 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 15 32 84 92 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 84 92 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 15 32 92 104 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 16 32 92 96 16 1024 32 16, inwardTerminalDen 32)
]

theorem orderLeafBatch15_ok : orderLeafBatch15.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel


end SharpKL
