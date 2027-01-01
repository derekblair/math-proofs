import MathProofs.DyadicRank.StoredBitPinDigit

/-! One reverse traversal of the screened primes. Each turn opens
the residue pair provider once. Charge one prime read, two residue
reads per site, the bank traffic and the initial clearing pass. -/
namespace DyadicRank.StoredBit.Pins
open Radix.Joint

structure Frame (k : ℕ) where
  modulus : ℕ
  bank : Bank k
  columns : ℕ
  accesses : ℕ

def turn (b k B n q : ℕ) (y : ℕ → ZMod q × ZMod q) (f : Frame k) : Frame k :=
  let c := seed b k B f.modulus q
  let m := Wide.multiply k f.modulus (b + 1) q
  let p := visit (fun i x =>
    let r := y i
    site b k f.modulus q c r.1.val r.2.val x) f.bank n
  ⟨m.1, p.bank, f.columns + ((c.columns + m.2) + p.columns),
    f.accesses + (1 + 2 * n + p.accesses)⟩

def scan (b k B n : ℕ) (y : Pairs) : List ℕ → Frame k
  | [] => ⟨1, Array.replicate n (low k 0), 0, n⟩
  | q :: qs => turn b k B n q (y q) (scan b k B n y qs)

def turnFee (b k n : ℕ) := commonFee b k + n * siteFee b k

structure Matches (b k B n : ℕ) (y : Pairs) (qs : List ℕ) (f : Frame k) : Prop where
  modulus : f.modulus = qs.prod
  size : f.bank.size = n
  columns : f.columns = qs.length * turnFee b k n
  accesses : f.accesses = n + qs.length * (1 + 4 * n)
  entries : ∀ i < n, load f.bank i = (scalar b k B y i qs).value

variable {b k B n q : ℕ} {qs : List ℕ} {y : Pairs}

theorem Matches.next {f : Frame k} (h : Matches b k B n y qs f)
    (co : (q :: qs).Pairwise Nat.Coprime)
    (hp : ∀ p ∈ q :: qs, p.Prime ∧ p ≤ 2 ^ b)
    (hB : B < 2 ^ k) (hk : (q :: qs).prod < 2 ^ k) :
    Matches b k B n y (q :: qs) (turn b k B n q (y q) f) := by
  obtain ⟨pq, hq⟩ := hp q List.mem_cons_self
  let : Fact q.Prime := ⟨pq⟩
  have hk' : q * qs.prod < 2 ^ k := by simpa only [List.prod_cons] using hk
  have ht : qs.prod < 2 ^ k := (Nat.le_mul_of_pos_left _ pq.pos).trans_lt hk'
  have hcop : q.Coprime qs.prod := by
    rw [Nat.coprime_list_prod_right_iff]
    exact (List.pairwise_cons.mp co).1
  have hm := Wide.multiply_spec k qs.prod (b + 1) q ht
    (by rw [pow_succ]; have := pq.pos; omega)
    (by rw [Nat.mul_comm]; exact hk')
  have hc : (seed b k B qs.prod q).columns + (Wide.multiply k qs.prod (b + 1) q).2 =
      commonFee b k := by
    rw [seed_spec b k B qs.prod hq hB ht hcop, hm]
    rfl
  let op := fun i x => site b k qs.prod q (seed b k B qs.prod q)
    (y q i).1.val (y q i).2.val x
  let x := fun i => (scalar b k B y i (q :: qs)).value
  have ok := fun i => scalar_valid y i co hp hB hk
  have hop (i : ℕ) (hi : i < n) : op i (load f.bank i) = (x i, siteFee b k) := by
    rw [h.entries i hi]
    exact site_spec y i hq
      (scalar_valid y i (List.pairwise_cons.mp co).2
        (fun _ h' => hp _ (List.mem_cons_of_mem _ h')) hB ht)
      (ok i) hc
  have hx (i : ℕ) (_ : i < n) : x i < 2 ^ k :=
    (ok i).lt.trans ((ok i).prod.trans_lt hk)
  obtain ⟨hs, hu, ha, he⟩ := visit_spec op f.bank x (siteFee b k) h.size.ge hop hx
  unfold turn
  rw [h.modulus]
  constructor
  · rw [List.prod_cons]
    exact (congrArg Prod.fst hm).trans (Nat.mul_comm _ _)
  · exact hs.trans h.size
  · change f.columns + ((_ + _) + (visit op f.bank n).columns) = _
    simp only [hc, hu, h.columns, List.length_cons, Nat.succ_mul, turnFee]
  · change f.accesses + (1 + 2 * n + (visit op f.bank n).accesses) = _
    rw [ha, h.accesses, List.length_cons, Nat.succ_mul]
    omega
  · intro i hi
    exact (he i).trans (ite_eq_left hi)

theorem scan_spec (y : Pairs) (n : ℕ) (co : qs.Pairwise Nat.Coprime)
    (hp : ∀ p ∈ qs, p.Prime ∧ p ≤ 2 ^ b) (hB : B < 2 ^ k) (hk : qs.prod < 2 ^ k) :
    Matches b k B n y qs (scan b k B n y qs) := by
  induction qs with
  | nil =>
    refine ⟨rfl, Array.size_replicate, by simp [scan], by simp [scan], ?_⟩
    intro i hi
    simp [scan, load, low, hi, scalar, Radix.accumulate]
  | cons q qs ih =>
    have hk' : q * qs.prod < 2 ^ k := by simpa only [List.prod_cons] using hk
    have ht : qs.prod < 2 ^ k :=
      (Nat.le_mul_of_pos_left _ (hp q List.mem_cons_self).1.pos).trans_lt hk'
    rw [scan]
    exact (ih (List.pairwise_cons.mp co).2
      (fun _ h => hp _ (List.mem_cons_of_mem _ h)) ht).next co hp hB hk

end DyadicRank.StoredBit.Pins
