import SharpKLInwardOrderTerminal

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def orderLeafBatch20 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 11 12 32 1344 1664 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 1664 1984 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 864 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 1024 1152 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 1152 1344 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 864 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 1024 1152 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 1152 1344 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 1344 1664 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 1664 1984 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 14 15 32 1344 1664 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 16 32 1344 1664 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 1664 1984 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 9 32 1984 2560 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 10 32 1984 2560 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 9 32 2560 3200 16 1024 128 2, inwardTerminalDen 128)
]

theorem orderLeafBatch20_ok : orderLeafBatch20.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch21 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 9 10 32 2560 3200 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 11 32 1984 2560 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 11 12 32 1984 2560 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 11 32 2560 3200 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 12 32 2560 3200 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 1984 2304 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 2304 2560 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 1984 2304 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 14 16 32 2304 2560 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 13 32 2560 3200 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 14 32 2560 3200 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 15 32 2560 3200 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 16 32 2560 3200 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 9 32 3200 3712 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 10 32 3200 3712 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 9 32 3712 4352 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch21_ok : orderLeafBatch21.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch22 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 9 10 32 3712 4352 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 9 32 272 320 1 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 10 32 272 320 1 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 11 32 3200 3840 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 12 32 3200 3840 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 11 32 3840 4352 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 12 32 3840 4352 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 11 32 272 320 1 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 12 32 272 320 1 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 13 32 3200 3840 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 14 32 3200 3840 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 3840 4352 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 13 32 272 320 1 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 14 32 272 320 1 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 15 32 3200 3840 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 16 32 3200 3840 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch22_ok : orderLeafBatch22.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch23 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 14 16 32 3840 4352 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 14 15 32 272 320 1 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 16 32 272 320 1 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch23_ok : orderLeafBatch23.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel


end SharpKL
