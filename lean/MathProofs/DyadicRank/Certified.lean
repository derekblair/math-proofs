import MathProofs.DyadicRank.Screen
import MathProofs.DyadicRank.StreamCRT

/-! Consume the prime table with proofs in Prop. There is no second
primality test in the reconstruction loop. The column counts for prime
generation and denominator screening remain separate from the kernel. -/
namespace DyadicRank.Radix

abbrev Oracle := (q : ℕ) → q.Prime → ℕ × ℕ

def consume (b k B : ℕ) (u : Oracle) :
    (qs : List ℕ) → (∀ q ∈ qs, q.Prime) → State × ℕ
  | [], _ => (⟨1,0,0⟩,0)
  | q::qs, h =>
    let s := consume b k B u qs (fun p hp => h p (List.mem_cons_of_mem _ hp))
    let y := u q (h q List.mem_cons_self)
    (step b k B q y.1 s.1,y.2+s.2)

theorem consume_eq (b k B : ℕ) (u : Oracle) (v : ℕ → ℕ × ℕ)
    (hv : ∀ q (hp : q.Prime), u q hp = v q) (qs : List ℕ) (h : ∀ q ∈ qs, q.Prime) :
    consume b k B u qs h = stream b k B v qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp only [consume,stream,ih,hv]

def requests (B : ℕ) := Nat.clog 2 (2*B+1)

theorem certified (D B : ℕ) (hd : 0 < D) :
    ∀ q ∈ (PrimeTable.find D (requests B)).1, q.Prime := by
  rw [(PrimeTable.find_spec D _).1]
  exact fun q h => ((primes_spec D hd (requests B)).2.2.1 q h).1

def generate (D : ℕ) (hd : 0 < D) (b k B : ℕ) (u : Oracle) :=
  let ps := PrimeTable.find D (requests B)
  let s := consume b k B u ps.1 (certified D B hd)
  let t := Wide.finish k B s.1.value
  (t.1,s.2+(s.1.columns+t.2)+ps.2)

theorem generate_eq (D : ℕ) (hd : 0 < D) (b k B : ℕ) (u : Oracle) (v : ℕ → ℕ × ℕ)
    (hv : ∀ q (hp : q.Prime), u q hp = v q) :
    let z := output b k B v (moduli D B)
    generate D hd b k B u = (z.1,z.2+(PrimeTable.find D (requests B)).2) := by
  simp only [generate,consume_eq _ _ _ _ _ hv,(PrimeTable.find_spec D (requests B)).1]
  rfl

end DyadicRank.Radix
