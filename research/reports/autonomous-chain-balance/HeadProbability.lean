import Std

def factorial (n : Nat) : Nat :=
  (List.range n).foldl (fun a k => a * (k+1)) 1

-- Common denominator n! d^n for Σ_{k=0}^n (-a/d)^k/k!.
def tden (d n : Nat) : Int := Int.ofNat (factorial n * d^n)
def tnum (a d n : Nat) : Int :=
  (List.range (n+1)).foldl
    (fun s k => s + (-Int.ofNat a)^k *
      Int.ofNat ((factorial n / factorial k) * d^(n-k))) 0

theorem head_breakpoint :
    2877 * tnum 4246 5754 12 * tden 1000 13
      < 2090 * tnum 418 1000 13 * tden 5754 12 := by decide

theorem head_final_bound :
    2877 * tden 1000 13 * tden 1000 12
      < 2500 * (tden 1000 13 + tnum 836 1000 13) * tden 1000 12
        - 2910 * tnum 1418 1000 12 * tden 1000 13 := by decide

theorem separator_cubic_sign :
    (1369 : Int)^3 + 8*1369^2*2877 + 14*1369*2877^2 - 9*2877^3 < 0 := by decide

#print axioms head_breakpoint
#print axioms head_final_bound
#print axioms separator_cubic_sign
