import MathProofs.DyadicRank.PanelFeed

/-! Supply both reconstructions from the same packed overlap rectangle.
The projection takes a prefix of the selection bank. The determinant
still generates its own odd primes. Neither pass needs the host. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sparse Finset
variable {n p : ℕ} {h : Heap n} {N : Input n} {xs ys : List (Fin n)}

/-- Even for a full-size board, the original bank has room for the
projection's extra factor of d times the support bound. -/
theorem projection_prefix {d : ℕ} (hd : d ≤ n) :
    (shared n).take (Radix.requests (radius (Fin n) d)) = moduli 1 (radius (Fin n) d) := by
  let W := limit (Fin n)
  let u := Nat.clog 2 n + Nat.clog 2 W
  have hc : Gram.cap d W ≤ 2^(u*d) := by
    refine (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) ?_)
    exact (Gram.cap_bits d W).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.clog_mono_right 2 hd) _))
  have hb : radius (Fin n) d ≤ 2^(u*d+u) := by
    rw [radius,← mul_assoc,mul_comm _ (Gram.cap _ _),pow_add]
    apply Nat.mul_le_mul hc
    change d*W ≤ 2^(Nat.clog 2 n + Nat.clog 2 W)
    rw [pow_add]
    exact Nat.mul_le_mul (hd.trans (Nat.le_pow_clog (by decide) _)) (Nat.le_pow_clog (by decide) _)
  have hl : Radix.requests (radius (Fin n) d) ≤ u*d+u+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have : 0 < 2^(u*d+u) := by positivity
    omega
  have ht : u*d+u+2 ≤ PrimeTable.ceiling n W := by
    change u*d+u+2 ≤ (n+1)*(u+2)
    nlinarith [Nat.mul_le_mul_left u hd]
  rw [shared,PrimeTable.bank,(PrimeTable.enumerate_eq _).1]
  exact PrimeTable.take_eq (hl.trans ht)

variable {I : Type} [DecidableEq I] [Fintype I]

/-- One list of feeds. The prime guard of the general-purpose feed
can be dropped because the bank prefix consists entirely of primes. -/
def blockTable (n α : ℕ) (s : Finset I) (M : Matrix I s ℤ) :=
  let L := limit (Fin n)
  let b := Bits.wordWidth (s.card+1) L
  let k := Nat.clog 2 (L+1)
  let B := radius (Fin n) s.card
  let qs := (shared n).take (Radix.requests B)
  let G := restrictRows s M
  Bits.tableUsing α b B s qs fun q =>
    Bits.uniformStep b q (Bits.blockWords b k q G) (Bits.feedBlock b k q M)

theorem blockTable_eq (α : ℕ) (R : I → Finset (Fin n)) (s : Finset I) (hs : s.card ≤ n) :
    blockTable n α s (Sparse.cross R s) = Bits.uniformTable α R s := by
  let b := Bits.wordWidth (s.card+1) (limit (Fin n))
  let k := Nat.clog 2 (limit (Fin n)+1)
  let qs := moduli 1 (radius (Fin n) s.card)
  let f := fun q => Bits.uniformStep b q (Bits.blockWords b k q (gram R s))
    (Bits.feedBlock b k q (Sparse.cross R s))
  have he : (qs.map fun q => (q,f q)) = qs.map fun q => (q,Bits.uniformFeed b k q R s) := by
    apply List.map_congr_left
    intro q hq
    rw [Bits.uniformFeed,dite_eq_left ((moduli_spec 1 _ Nat.one_pos).2.2.1 q hq).1]
    rfl
  simp only [blockTable,Bits.uniformTable,projection_prefix hs]
  change Bits.tableUsing α b _ s qs f = Bits.tableUsing α b _ s qs (fun q => Bits.uniformFeed b k q R s)
  simp only [Bits.tableUsing,he]

def blockDivisor (n : ℕ) (s : Finset I) (M : Matrix I s ℤ) :=
  let L := limit (Fin n)
  let B := L^s.card
  let b := Bits.panelWidth B
  let k := Nat.clog 2 (L+1)
  let G := restrictRows s M
  Radix.generate PrimeTable.direct 2 (by decide) b (b*Radix.requests B+1) B fun q hp =>
    Bits.panelStep b q hp s (Bits.blockWords b k q G)

omit [Fintype I] [DecidableEq I] in
theorem blockDivisor_eq (R : I → Finset (Fin n)) (s : Finset I) :
    blockDivisor n s (Sparse.cross R s) = Bits.boardDivisor R s := by rfl

def packOutputs (α : ℕ) (xs : List (Fin n)) (z : Selected xs.toFinset)
    (words : Words (bits (limit (Fin n)))) : Panel xs × ℕ :=
  let s := keys z.ids
  let M := decode (rowOrder xs) (winnerOrder z) words
  let g := blockDivisor n s M
  let b := spanBits n s.card
  let u := blockTable n α s M
  (⟨z,bias b g.1,pack (rowOrder xs) (winnerOrder z) (fun i j => bias b (u.1 i j))⟩,u.2 + g.2)

def packedRun (α : ℕ) (h : Heap n) (p : ℕ) (xs : List (Fin n)) : Panel xs × ℕ :=
  let z := chosen h p xs
  packOutputs α xs z (rectangleWords h p xs z)

/-- Equality includes the counters as well as the packed identifiers,
signed coefficients and divisor. -/
theorem packedRun_eq (α : ℕ) (t : Index h p (panel N xs ys).1) :
    packedRun α h p xs = chosenRun α h p xs := by
  have hs : (keys (chosen h p xs).ids).card ≤ n := by
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_coe]
    simpa using card_le_univ xs.toFinset
  simp only [packedRun,packOutputs,chosenRun,rectangleWords_eq t,supports_eq t,blockDivisor_eq,
    blockTable_eq α (support N xs.toFinset ys.toFinset) _ hs]

end DyadicRank.Cache.Slots
