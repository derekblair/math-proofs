import SharpKLInwardOrderTerminal

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def orderLeafBatch0 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 8 100663296 633825300114114700748351602688 16 176 64 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 2359296 75557863725914323419136 16 176 64 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 9 72057594037927936 288230376151711744 16 29 64 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 9 81920 288230376151711744 29 176 64 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 10 9216 35184372088832 29 176 64 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 9 50331648 34359738368 29 56 64 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 50331648 34359738368 28 54 32 1024 16 4, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 2048 8192 29 40 64 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 160 8192 20 31 32 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 160 8192 31 42 32 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 160 8192 21 27 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 10 128 512 20 25 32 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 10 36 512 25 36 32 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 36 512 18 22 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 10 36 512 22 27 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 12 128 25 44 32 1024 128 8, inwardTerminalDen 128)
]

theorem orderLeafBatch0_ok : orderLeafBatch0.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch1 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 12 32 128 25 28 32 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 15 128 28 44 32 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 15 32 128 28 44 32 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 16 128 22 27 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 12 64 22 27 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 16 64 22 27 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 50331648 34359738368 27 44 16 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 96 8192 27 44 16 1024 16 4, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 26 1024 27 44 16 1024 16 4, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 13 36 512 27 32 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 13 36 512 32 44 16 1024 64 8, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 16 128 27 32 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 16 128 32 38 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 16 128 38 44 16 1024 16 8, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 8 12 64 27 31 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 8 12 64 31 34 16 1024 16 16, inwardTerminalDen 16)
]

theorem orderLeafBatch1_ok : orderLeafBatch1.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch2 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 8 12 64 34 38 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 16 64 27 31 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 16 64 31 34 16 1024 16 16, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 16 64 34 38 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 12 64 38 44 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 16 64 38 44 16 1024 64 16, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 44 96 16 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 2359296 536870912 44 62 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 106496 536870912 62 96 16 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 13 288 65536 62 96 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 48 2048 44 62 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 22 512 44 62 16 1024 16 4, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 48 2048 62 96 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 22 512 62 96 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 24 256 44 62 16 1024 128 4, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 11 24 256 62 76 16 1024 16 4, inwardTerminalDen 16)
]

theorem orderLeafBatch2_ok : orderLeafBatch2.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch3 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 11 24 256 76 96 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 20 128 44 52 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 20 128 52 62 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 44 52 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 44 52 16 1024 32 16, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 52 62 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 52 62 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 20 128 62 76 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 20 128 76 96 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 62 76 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 62 76 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 76 96 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 76 96 16 1024 32 8, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 96 160 16 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 106496 536870912 96 160 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 13 128 65536 96 160 16 1024 32 2, inwardTerminalDen 32)
]

theorem orderLeafBatch3_ok : orderLeafBatch3.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel


end SharpKL
