import SharpKLInwardTerminal
namespace SharpKL
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/- Numerical probe for the adaptive leaves. Not a geometric coverage proof. -/
def inwardLeafBatch0 : List (Nat × Nat) := [
  (inwardTerminalNumer 8 117440512 633825300114114700748351602688 16 304 64 512 16 1, inwardTerminalDen 16),
  (inwardTerminalNumer 14 37778931862957161709568 75557863725914323419136 16 32 64 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 14 3145728 75557863725914323419136 16 152 32 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 12 122880 288230376151711744 16 152 32 512 8 64, inwardTerminalDen 8),
  (inwardTerminalNumer 15 15360 35184372088832 16 152 32 512 32 128, inwardTerminalDen 32),
  (inwardTerminalNumer 15 92274688 34359738368 16 28 32 512 8 64, inwardTerminalDen 8),
  (inwardTerminalNumer 15 92274688 34359738368 28 50 32 512 16 32, inwardTerminalDen 16),
  (inwardTerminalNumer 15 92274688 34359738368 25 44 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 15 92274688 34359738368 44 76 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 11 144 4096 16 28 32 512 8 16, inwardTerminalDen 8),
  (inwardTerminalNumer 9 128 256 16 28 32 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 11 144 4096 28 42 32 512 64 32, inwardTerminalDen 64),
  (inwardTerminalNumer 11 144 4096 21 31 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 11 72 4096 31 50 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 9 18 512 31 50 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 11 72 4096 50 76 16 512 16 4, inwardTerminalDen 16)
]

theorem inwardLeafBatch0_ok : inwardLeafBatch0.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch1 : List (Nat × Nat) := [
  (inwardTerminalNumer 9 18 512 50 76 16 512 16 4, inwardTerminalDen 16),
  (inwardTerminalNumer 9 32 256 28 38 32 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 9 32 256 19 22 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 9 32 256 22 26 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 9 24 256 26 34 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 12 16 128 26 34 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 9 24 256 34 42 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 128 34 42 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 9 24 256 42 50 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 12 16 128 42 50 16 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 8 32 64 28 38 32 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 8 12 64 19 24 16 512 8 16, inwardTerminalDen 8),
  (inwardTerminalNumer 8 12 64 24 30 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 12 64 30 38 16 512 128 16, inwardTerminalDen 128),
  (inwardTerminalNumer 8 12 64 38 44 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 8 12 64 44 50 16 512 16 16, inwardTerminalDen 16)
]

theorem inwardLeafBatch1_ok : inwardLeafBatch1.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch2 : List (Nat × Nat) := [
  (inwardTerminalNumer 12 32 64 19 24 16 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 12 15 64 24 30 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 12 15 64 30 34 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 15 20 64 24 30 16 512 8 16, inwardTerminalDen 8),
  (inwardTerminalNumer 15 20 64 30 34 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 12 16 64 34 40 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 34 40 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 40 44 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 12 16 64 44 50 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 40 44 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 44 50 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 10 11 32 24 34 16 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 10 11 32 34 40 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 11 16 32 24 27 16 512 8 8, inwardTerminalDen 8),
  (inwardTerminalNumer 11 12 32 27 40 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 32 27 40 16 512 32 8, inwardTerminalDen 32)
]

theorem inwardLeafBatch2_ok : inwardLeafBatch2.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch3 : List (Nat × Nat) := [
  (inwardTerminalNumer 10 11 32 40 46 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 11 13 32 40 46 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 46 50 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 12 13 32 46 50 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 13 14 32 40 50 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 14 16 32 40 50 16 512 128 8, inwardTerminalDen 128),
  (inwardTerminalNumer 9 26 256 50 60 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 9 26 256 60 76 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 13 20 128 50 60 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 13 20 128 60 76 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 10 13 64 50 60 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 13 16 64 50 60 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 13 64 60 76 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 13 16 64 60 76 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 50 54 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 54 60 16 512 32 16, inwardTerminalDen 32)
]

theorem inwardLeafBatch3_ok : inwardLeafBatch3.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch4 : List (Nat × Nat) := [
  (inwardTerminalNumer 10 12 32 50 54 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 54 60 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 60 68 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 68 76 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 11 32 60 68 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 11 12 32 60 68 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 68 76 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 50 56 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 13 14 32 50 56 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 12 13 32 56 64 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 13 14 32 56 64 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 14 15 32 50 56 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 15 16 32 50 56 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 14 15 32 56 64 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 56 64 16 512 128 16, inwardTerminalDen 128),
  (inwardTerminalNumer 12 13 32 64 76 16 512 128 16, inwardTerminalDen 128)
]

theorem inwardLeafBatch4_ok : inwardLeafBatch4.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch5 : List (Nat × Nat) := [
  (inwardTerminalNumer 13 14 32 64 68 16 512 16 16, inwardTerminalDen 16),
  (inwardTerminalNumer 13 14 32 68 76 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 14 15 32 64 68 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 14 15 32 68 76 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 64 68 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 15 16 32 68 72 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 15 16 32 72 76 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 76 120 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 10 98304 268435456 76 120 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 12 256 32768 76 120 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 8 30 1024 76 120 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 15 24 512 76 120 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 12 22 256 76 120 16 512 128 4, inwardTerminalDen 128),
  (inwardTerminalNumer 11 18 128 76 96 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 76 96 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 11 18 128 96 120 16 512 32 4, inwardTerminalDen 32)
]

theorem inwardLeafBatch5_ok : inwardLeafBatch5.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch6 : List (Nat × Nat) := [
  (inwardTerminalNumer 9 12 64 96 120 16 512 16 4, inwardTerminalDen 16),
  (inwardTerminalNumer 12 16 64 76 96 16 512 64 8, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 76 84 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 84 96 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 96 120 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 96 120 16 512 64 8, inwardTerminalDen 64),
  (inwardTerminalNumer 10 12 32 76 84 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 12 13 32 76 84 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 84 96 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 84 96 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 96 108 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 108 120 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 12 13 32 96 120 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 13 14 32 76 84 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 14 15 32 76 84 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 13 14 32 84 96 16 512 32 16, inwardTerminalDen 32)
]

theorem inwardLeafBatch6_ok : inwardLeafBatch6.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch7 : List (Nat × Nat) := [
  (inwardTerminalNumer 14 15 32 84 96 16 512 128 16, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 76 84 16 512 128 16, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 84 88 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 15 16 32 88 96 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 13 14 32 96 108 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 14 15 32 96 108 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 108 120 16 512 128 16, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 96 108 16 512 64 16, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 108 120 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 120 208 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 10 98304 268435456 120 208 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 12 256 32768 120 208 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 48 1024 120 160 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 20 1024 160 208 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 10 24 512 160 208 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 22 256 120 160 16 512 32 2, inwardTerminalDen 32)
]

theorem inwardLeafBatch7_ok : inwardLeafBatch7.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch8 : List (Nat × Nat) := [
  (inwardTerminalNumer 12 22 256 160 208 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 11 18 128 120 160 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 120 160 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 11 18 128 160 208 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 160 208 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 120 160 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 120 160 16 512 128 8, inwardTerminalDen 128),
  (inwardTerminalNumer 12 16 64 160 208 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 160 208 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 10 13 32 120 136 16 512 128 8, inwardTerminalDen 128),
  (inwardTerminalNumer 10 12 32 136 160 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 12 13 32 136 160 16 512 16 8, inwardTerminalDen 16),
  (inwardTerminalNumer 13 15 32 120 136 16 512 128 16, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 120 136 16 512 32 16, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 136 160 16 512 128 8, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 136 160 16 512 64 16, inwardTerminalDen 64)
]

theorem inwardLeafBatch8_ok : inwardLeafBatch8.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch9 : List (Nat × Nat) := [
  (inwardTerminalNumer 10 13 32 160 184 16 512 128 8, inwardTerminalDen 128),
  (inwardTerminalNumer 10 13 32 184 208 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 13 15 32 160 184 16 512 64 8, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 160 184 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 184 208 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 15 16 32 184 208 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 208 400 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 10 98304 268435456 208 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 120 32768 208 400 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 32 4096 208 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 20 1024 208 272 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 8 20 1024 272 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 24 512 208 272 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 24 512 272 336 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 24 512 336 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 22 256 208 272 16 512 32 2, inwardTerminalDen 32)
]

theorem inwardLeafBatch9_ok : inwardLeafBatch9.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch10 : List (Nat × Nat) := [
  (inwardTerminalNumer 12 22 256 272 336 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 22 256 336 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 11 18 128 208 272 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 12 64 208 272 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 11 18 128 272 336 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 11 18 128 336 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 272 336 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 336 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 208 272 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 208 272 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 12 16 64 272 336 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 336 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 272 336 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 336 400 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 208 272 16 512 128 4, inwardTerminalDen 128),
  (inwardTerminalNumer 12 13 32 208 272 16 512 32 4, inwardTerminalDen 32)
]

theorem inwardLeafBatch10_ok : inwardLeafBatch10.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch11 : List (Nat × Nat) := [
  (inwardTerminalNumer 13 15 32 208 232 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 232 272 16 512 64 8, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 208 272 16 512 128 8, inwardTerminalDen 128),
  (inwardTerminalNumer 10 12 32 272 336 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 272 336 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 10 13 32 336 400 16 512 128 4, inwardTerminalDen 128),
  (inwardTerminalNumer 13 15 32 272 336 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 272 336 16 512 32 8, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 336 400 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 336 400 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 400 800 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 10 98304 268435456 400 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 120 32768 400 544 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 120 32768 544 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 32 4096 400 544 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 15 32 4096 544 800 16 512 32 2, inwardTerminalDen 32)
]

theorem inwardLeafBatch11_ok : inwardLeafBatch11.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch12 : List (Nat × Nat) := [
  (inwardTerminalNumer 8 26 1024 400 544 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 14 1024 544 800 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 14 26 1024 544 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 24 512 400 544 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 24 512 544 672 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 13 24 512 672 800 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 22 256 400 544 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 22 256 544 672 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 22 256 672 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 14 128 400 544 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 14 18 128 400 544 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 400 544 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 18 128 544 672 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 11 18 128 672 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 12 64 544 672 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 12 64 672 800 16 512 32 2, inwardTerminalDen 32)
]

theorem inwardLeafBatch12_ok : inwardLeafBatch12.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch13 : List (Nat × Nat) := [
  (inwardTerminalNumer 12 16 64 400 464 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 464 544 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 400 464 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 10 32 464 544 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 12 16 64 544 672 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 16 64 672 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 544 672 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 672 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 13 32 400 464 16 512 128 4, inwardTerminalDen 128),
  (inwardTerminalNumer 10 13 32 464 544 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 13 15 32 400 464 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 15 16 32 400 464 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 464 544 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 464 544 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 544 672 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 544 672 16 512 32 2, inwardTerminalDen 32)
]

theorem inwardLeafBatch13_ok : inwardLeafBatch13.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch14 : List (Nat × Nat) := [
  (inwardTerminalNumer 10 12 32 672 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 672 800 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 544 672 16 512 64 4, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 544 672 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 672 800 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 672 800 16 512 32 4, inwardTerminalDen 32),
  (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 800 1856 16 512 8 2, inwardTerminalDen 8),
  (inwardTerminalNumer 10 98304 268435456 800 1216 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 98304 268435456 1216 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 64 32768 800 1216 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 15 4096 800 1216 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 15 32 4096 800 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 64 32768 1216 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 15 4096 1216 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 32 4096 1216 1856 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 18 1024 800 1024 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch14_ok : inwardLeafBatch14.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch15 : List (Nat × Nat) := [
  (inwardTerminalNumer 8 18 1024 1024 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 13 512 800 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 20 512 800 1216 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 18 1024 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 18 1024 1536 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 13 512 1216 1856 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 13 20 512 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 20 512 1536 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 16 256 800 1024 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 16 256 1024 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 11 128 800 1024 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 11 128 1024 1216 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 16 256 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 16 256 1536 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 11 128 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 11 128 1536 1856 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch15_ok : inwardLeafBatch15.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch16 : List (Nat × Nat) := [
  (inwardTerminalNumer 11 14 128 800 1024 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 14 18 128 800 1024 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 18 128 1024 1216 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 12 64 800 1024 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 12 64 1024 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 14 128 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 18 128 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 14 128 1536 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 18 128 1536 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 12 64 1216 1536 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 12 64 1536 1856 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 16 64 800 1024 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 16 64 1024 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 800 960 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 32 960 1216 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 14 64 1216 1536 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch16_ok : inwardLeafBatch16.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch17 : List (Nat × Nat) := [
  (inwardTerminalNumer 14 16 64 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 16 64 1536 1856 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 10 32 1216 1536 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 10 32 1536 1856 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 10 12 32 800 960 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 800 960 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 10 12 32 960 1216 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 13 32 960 1216 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 800 960 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 800 960 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 13 15 32 960 1216 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 960 1216 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 12 32 1216 1536 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 13 32 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 11 32 1536 1856 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 11 13 32 1536 1856 16 512 128 2, inwardTerminalDen 128)
]

theorem inwardLeafBatch17_ok : inwardLeafBatch17.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch18 : List (Nat × Nat) := [
  (inwardTerminalNumer 13 14 32 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 15 32 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 1216 1536 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 15 32 1536 1856 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 1536 1856 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 8 23611832414348226068480 633825300114114700748351602688 1856 4608 16 512 16 2, inwardTerminalDen 16),
  (inwardTerminalNumer 10 9216 268435456 1856 2944 16 512 32 2, inwardTerminalDen 32),
  (inwardTerminalNumer 9 96 262144 1856 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 9216 268435456 2944 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 96 262144 2944 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 28 32768 1856 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 32 16384 1856 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 15 4096 1856 2944 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 28 32768 2944 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 32 16384 2944 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 15 4096 2944 4608 16 512 128 2, inwardTerminalDen 128)
]

theorem inwardLeafBatch18_ok : inwardLeafBatch18.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch19 : List (Nat × Nat) := [
  (inwardTerminalNumer 15 32 4096 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 32 4096 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 32 4096 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 32 4096 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 12 1024 1856 2944 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 18 1024 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 18 1024 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 12 1024 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 12 1024 3584 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 18 1024 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 18 1024 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 13 512 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 13 512 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 20 512 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 20 512 2304 2944 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 13 512 2944 3584 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch19_ok : inwardLeafBatch19.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch20 : List (Nat × Nat) := [
  (inwardTerminalNumer 9 13 512 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 13 20 512 2944 3584 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 13 16 512 3584 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 10 256 3584 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 16 256 1856 2304 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 10 13 256 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 16 256 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 11 128 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 11 128 2304 2944 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 10 13 256 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 16 256 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 13 256 3584 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 16 256 3584 4608 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 11 128 2944 3584 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 11 128 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 11 14 128 1856 2304 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch20_ok : inwardLeafBatch20.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch21 : List (Nat × Nat) := [
  (inwardTerminalNumer 14 18 128 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 14 128 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 18 128 2304 2944 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 12 64 1856 2304 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 10 64 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 12 64 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 14 128 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 14 128 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 14 18 128 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 18 128 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 12 64 2944 3584 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 12 64 3584 4096 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 12 64 256 288 1 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 12 14 64 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 16 64 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 14 64 2304 2944 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch21_ok : inwardLeafBatch21.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch22 : List (Nat × Nat) := [
  (inwardTerminalNumer 14 16 64 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 9 32 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 10 32 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 9 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 10 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 14 64 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 16 64 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 14 64 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 14 16 64 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 8 9 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 9 10 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 8 9 32 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 9 10 32 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 10 11 32 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 13 32 1856 2304 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 10 11 32 2304 2944 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch22_ok : inwardLeafBatch22.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch23 : List (Nat × Nat) := [
  (inwardTerminalNumer 11 12 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 14 32 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 15 32 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 1856 2304 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 14 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 15 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 15 16 32 2304 2944 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 11 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 11 12 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 12 13 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 10 11 32 3584 4608 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 11 13 32 3584 4096 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 11 13 32 256 288 1 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 13 14 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 14 15 32 2944 3584 16 512 64 2, inwardTerminalDen 64)
]

theorem inwardLeafBatch23_ok : inwardLeafBatch23.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

def inwardLeafBatch24 : List (Nat × Nat) := [
  (inwardTerminalNumer 15 16 32 2944 3584 16 512 64 2, inwardTerminalDen 64),
  (inwardTerminalNumer 13 15 32 3584 4096 16 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 13 15 32 256 288 1 512 128 2, inwardTerminalDen 128),
  (inwardTerminalNumer 15 16 32 3584 4608 16 512 128 2, inwardTerminalDen 128)
]

theorem inwardLeafBatch24_ok : inwardLeafBatch24.all
    (fun (x,y) => decide (10000*x≤7357*y)) = true := by decide +kernel

#print axioms inwardLeafBatch0_ok
#print axioms inwardLeafBatch24_ok
end SharpKL
