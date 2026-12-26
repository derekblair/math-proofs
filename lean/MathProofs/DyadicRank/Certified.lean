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

theorem certified (σ : PrimeTable.Screening) (D B : ℕ) (hd : 0 < D) :
    ∀ q ∈ (σ.run D (requests B)).1, q.Prime := by
  rw [(σ.spec D _).1]
  exact fun q h => ((primes_spec D hd (requests B)).2.2.1 q h).1

/-- The screening procedure is a parameter. It affects only the charge. -/
def generate (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ) (u : Oracle) :=
  let ps := σ.run D (requests B)
  let s := consume b k B u ps.1 (certified σ D B hd)
  let t := Wide.finish k B s.1.value
  (t.1,s.2+(s.1.columns+t.2)+ps.2)

theorem generate_eq (σ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ) (u : Oracle)
    (v : ℕ → ℕ × ℕ) (hv : ∀ q (hp : q.Prime), u q hp = v q) :
    let z := output b k B v (moduli D B)
    generate σ D hd b k B u = (z.1,z.2+(σ.run D (requests B)).2) := by
  simp only [generate,consume_eq _ _ _ _ _ hv,(σ.spec D (requests B)).1]
  rfl

theorem generate_fst (σ τ : PrimeTable.Screening) (D : ℕ) (hd : 0 < D) (b k B : ℕ)
    (u : Oracle) (v : ℕ → ℕ × ℕ) (hv : ∀ q (hp : q.Prime), u q hp = v q) :
    (generate σ D hd b k B u).1 = (generate τ D hd b k B u).1 := by
  rw [generate_eq σ D hd b k B u v hv,generate_eq τ D hd b k B u v hv]

/-- Keep each charge at the modulus that incurred it. -/
theorem generate_priced (σ : PrimeTable.Screening) (D B b k : ℕ) (c : ℕ → ℕ) (hd : 0 < D)
    (u : Oracle) (z : ℤ) (hz : |z| ≤ (B : ℤ))
    (hb : ∀ q ∈ moduli D B, q ≤ 2^b) (hk : (moduli D B).prod < 2^k)
    (hu : ∀ q ∈ moduli D B, ∀ hp : Nat.Prime q, u q hp = ((z : ZMod q).val,c q)) :
    generate σ D hd b k B u =
      (z, ((moduli D B).map c).sum + (requests B*fee b k+k) + (σ.run D (requests B)).2) := by
  obtain ⟨hl,co,hp,hs⟩ := moduli_spec D B hd
  let y := fun q : ℕ => if h : q.Prime then u q h else (0,0)
  have hy (q : ℕ) (h : q ∈ moduli D B) : y q = ((z : ZMod q).val,c q) := by
    rw [show y q = u q (hp q h).1 by simp [y,(hp q h).1]]
    exact hu q h (hp q h).1
  have hr := recover_spec b k B (fun q => (z : ZMod q)) (fun q => (y q).1)
    (moduli D B) co (fun q h => ⟨(hp q h).1,hb q h,congrArg Prod.fst (hy q h)⟩) hs hk
  rw [signedCRT_exact _ _ (fun q h => (hp q h).1.ne_zero) _ hs _ z hz (fun _ _ => rfl)] at hr
  have hc : (moduli D B).map (fun q => (y q).2) = (moduli D B).map c :=
    List.map_congr_left fun q h => congrArg Prod.snd (hy q h)
  simp only [generate_eq σ D hd b k B u y (fun q h => by simp [y,h]),output_eq,hr,hc,hl,requests]

/-- An oracle with a fixed per-residue charge, on exactly the requested list.
The stream consumes the primality proofs supplied by the screen. -/
theorem generate_fixed (σ : PrimeTable.Screening) (D B b k c : ℕ) (hd : 0 < D)
    (u : Oracle) (z : ℤ) (hz : |z| ≤ (B : ℤ))
    (hb : ∀ q ∈ moduli D B, q ≤ 2^b) (hk : (moduli D B).prod < 2^k)
    (hu : ∀ q ∈ moduli D B, ∀ hp : Nat.Prime q, u q hp = ((z : ZMod q).val,c)) :
    generate σ D hd b k B u =
      (z, requests B*c + (requests B*fee b k+k) + (σ.run D (requests B)).2) := by
  simpa only [List.map_const',List.sum_replicate,smul_eq_mul,(moduli_spec D B hd).1,requests]
    using generate_priced σ D B b k (fun _ => c) hd u z hz hb hk hu

end DyadicRank.Radix
