import SharpKLInwardOrderTerminal

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def orderLeafBatch4 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 8 18 4096 96 160 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 9 28 2048 96 160 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 44 1024 96 120 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 14 44 1024 120 160 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 24 256 96 120 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 24 256 120 160 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 20 128 96 120 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 20 128 120 160 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 13 64 96 120 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 96 120 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 120 160 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 120 160 16 1024 64 4, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 160 256 16 1024 8 2, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 12 106496 536870912 160 256 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 128 65536 160 256 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 18 4096 160 256 16 1024 32 2, inwardTerminalDen 32)
]

theorem orderLeafBatch4_ok : orderLeafBatch4.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch5 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 9 28 2048 160 256 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 14 44 1024 160 208 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 44 1024 208 256 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 24 256 160 208 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 11 24 256 208 256 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 20 128 160 208 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 20 128 208 256 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 13 64 160 208 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 160 208 16 1024 32 4, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 208 256 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 208 256 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 256 512 16 1024 16 2, inwardTerminalDen 16),
  (inwardOrderTerminalNumer 12 106496 536870912 256 384 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 106496 536870912 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 128 65536 256 320 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 128 65536 320 384 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch5_ok : orderLeafBatch5.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch6 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 8 18 4096 256 384 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 72 65536 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 16 8192 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 18 4096 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 18 2048 256 384 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 20 1024 256 384 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 18 2048 384 512 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 20 1024 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 22 512 256 320 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 22 512 320 384 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 16 512 384 512 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 11 256 384 512 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 18 256 256 320 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 12 128 256 320 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 18 256 320 384 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 12 128 320 384 16 1024 32 2, inwardTerminalDen 32)
]

theorem orderLeafBatch6_ok : orderLeafBatch6.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch7 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 11 18 256 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 12 128 384 512 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 20 128 256 320 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 20 128 320 384 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 16 128 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 64 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 13 64 256 320 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 256 320 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 320 384 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 320 384 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 13 64 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 16 64 384 512 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 14167099448608935641088 633825300114114700748351602688 512 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 10240 536870912 512 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 104 524288 512 640 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 104 524288 640 768 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch7_ok : orderLeafBatch7.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel


end SharpKL
