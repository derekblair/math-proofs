import SharpKLInwardOrderTerminal

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def orderLeafBatch8 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 12 10240 536870912 768 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 104 524288 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 104 524288 896 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 13 72 65536 512 640 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 16 8192 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 30 65536 640 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 36 32768 640 768 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 16 8192 640 768 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 18 4096 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 18 4096 640 768 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 13 30 65536 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 15 24 32768 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 18 16384 768 896 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 13 30 65536 896 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 15 24 32768 896 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 18 16384 896 960 16 1024 64 2, inwardTerminalDen 64)
]

theorem orderLeafBatch8_ok : orderLeafBatch8.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch9 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 12 18 16384 960 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 12 8192 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 16 8192 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 12 8192 896 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 16 8192 896 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 12 4096 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 12 4096 896 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 12 18 4096 768 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 18 2048 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 18 2048 640 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 20 1024 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 20 1024 640 768 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 9 13 2048 768 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 18 2048 768 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 13 1024 768 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 20 1024 768 1024 16 1024 128 2, inwardTerminalDen 128)
]

theorem orderLeafBatch9_ok : orderLeafBatch9.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch10 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 10 16 512 512 640 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 11 256 512 640 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 16 512 640 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 11 256 640 768 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 10 16 512 768 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 11 256 768 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 18 256 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 11 18 256 640 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 12 128 512 640 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 9 12 128 640 768 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 11 14 256 768 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 14 18 256 768 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 9 12 128 768 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 12 16 128 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 8 10 64 512 640 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 16 128 640 768 16 1024 32 2, inwardTerminalDen 32)
]

theorem orderLeafBatch10_ok : orderLeafBatch10.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def orderLeafBatch11 : List (Nat × Nat) := [
  (inwardOrderTerminalNumer 8 10 64 640 768 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 12 16 128 768 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 8 10 64 768 1024 16 1024 128 2, inwardTerminalDen 128),
  (inwardOrderTerminalNumer 10 13 64 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 13 64 640 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 16 64 512 640 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 16 64 640 768 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 13 64 768 896 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 10 13 64 896 1024 16 1024 64 2, inwardTerminalDen 64),
  (inwardOrderTerminalNumer 13 16 64 768 896 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 13 16 64 896 1024 16 1024 32 2, inwardTerminalDen 32),
  (inwardOrderTerminalNumer 8 16 32 16 34 64 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 8 16 32 17 30 32 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 8 16 32 30 42 32 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 8 16 32 21 26 16 1024 8 8, inwardTerminalDen 8),
  (inwardOrderTerminalNumer 8 10 32 26 32 16 1024 16 8, inwardTerminalDen 16)
]

theorem orderLeafBatch11_ok : orderLeafBatch11.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel


end SharpKL
