import SharpKLInwardOrderTerminal

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def orderLeafBatch16 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 15 16 32 96 104 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 14 32 104 116 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 116 128 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 15 32 104 116 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 104 116 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 15 32 116 128 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 15 16 32 116 128 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 128 152 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 152 176 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 128 152 16 1024 64 8, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 152 176 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 176 224 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 176 224 16 1024 128 4, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 128 152 16 1024 128 8, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 152 176 16 1024 64 8, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 15 32 128 152 16 1024 32 8, inwardTerminalDen 32)
]

theorem orderLeafBatch16_ok : orderLeafBatch16.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch17 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 15 16 32 128 152 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 152 176 16 1024 128 8, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 176 200 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 14 32 200 224 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 14 16 32 176 200 16 1024 64 8, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 200 224 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 224 272 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 272 304 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 224 272 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 272 304 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 304 368 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 32 368 432 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 304 368 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 368 432 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 14 32 224 272 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 272 304 16 1024 32 4, inwardTerminalDen 32)
]

theorem orderLeafBatch17_ok : orderLeafBatch17.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch18 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 14 16 32 224 272 16 1024 128 8, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 14 16 32 272 304 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 14 32 304 368 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 368 432 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 304 368 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 368 432 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 32 432 496 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 10 32 496 608 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 432 496 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 12 32 496 608 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 32 608 736 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 32 736 864 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 608 736 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 736 864 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 432 496 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 14 32 496 608 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch18_ok : orderLeafBatch18.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch19 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 14 16 32 432 496 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 496 608 16 1024 128 4, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 14 32 608 736 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 14 32 736 864 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 608 736 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 16 32 736 864 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 32 864 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 9 32 1024 1344 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 10 32 1024 1344 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 864 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 1024 1152 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 12 32 1152 1344 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 9 32 1344 1664 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 10 32 1344 1664 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 32 1664 1984 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 11 32 1344 1664 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch19_ok : orderLeafBatch19.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel


end SharpKL
