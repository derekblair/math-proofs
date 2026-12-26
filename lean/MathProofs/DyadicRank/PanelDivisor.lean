import MathProofs.DyadicRank.PanelSchedule
import MathProofs.DyadicRank.Certified

/-! Stream odd-prime panel determinants into one signed reconstruction.
The exclusion integer is two, regardless of the unknown determinant. -/
noncomputable section
namespace DyadicRank.Radix

/-- An oracle with a fixed per-residue charge, on exactly the requested list.
The stream consumes the primality proofs supplied by the screen. -/
theorem generate_fixed (σ : PrimeTable.Screening) (D B b k c : ℕ) (hd : 0 < D)
    (u : Oracle) (z : ℤ) (hz : |z| ≤ (B : ℤ))
    (hb : ∀ q ∈ moduli D B, q ≤ 2^b) (hk : (moduli D B).prod < 2^k)
    (hu : ∀ q ∈ moduli D B, ∀ hp : Nat.Prime q, u q hp = ((z : ZMod q).val,c)) :
    generate σ D hd b k B u =
      (z, requests B*c + (requests B*fee b k+k) + (σ.run D (requests B)).2) := by
  obtain ⟨hl,co,hp,hs⟩ := moduli_spec D B hd
  let y := fun q : ℕ => if h : q.Prime then u q h else (0,0)
  have hy (q : ℕ) (h : q ∈ moduli D B) : y q = ((z : ZMod q).val,c) := by
    rw [show y q = u q (hp q h).1 by simp [y,(hp q h).1]]
    exact hu q h _
  have hr := recover_spec b k B (fun q => (z : ZMod q)) (fun q => (y q).1)
    (moduli D B) co (fun q h => ⟨(hp q h).1,hb q h,congrArg Prod.fst (hy q h)⟩) hs hk
  rw [signedCRT_exact _ _ (fun q h => (hp q h).1.ne_zero) _ hs _ z hz (fun _ _ => rfl)] at hr
  have hc : (moduli D B).map (fun q => (y q).2) = (moduli D B).map (fun _ => c) :=
    List.map_congr_left fun q h => congrArg Prod.snd (hy q h)
  simp only [generate_eq σ D hd b k B u y (fun q h => by simp [y,h]),output_eq,hr,hc,
    List.map_const',List.sum_replicate,smul_eq_mul,hl,requests]

end DyadicRank.Radix

namespace DyadicRank.Bits
open Sparse
variable {I J : Type} [DecidableEq I] [DecidableEq J]

/-- Use the same bijection for the two axes, so the reindexing has no sign.
Each trial shares its coefficient words over the entire recursion. -/
def panelTrial (b k : ℕ) (R : I → Finset J) (s : Finset I) : Radix.Oracle :=
  fun p hp =>
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let g := gramWords b k p hp R s
    let t := Rank48.prepare b p hp
    let m := Nat.clog 2 s.card
    (PanelDet.detW (Rank48.kernel b p t.1) b p (g.1.submatrix e e),
     g.2 + t.2 + PanelDet.detCost b m + PanelDet.traffic m m)

theorem panelTrial_spec (b k p : ℕ) (hp : p.Prime) (ho : p.Coprime 2)
    (hb : p ≤ 2^b) (R : I → Finset J) (s : Finset I)
    (hk : ∀ x y : s, (gram R s x y).natAbs < 2^k) :
    panelTrial b k R s p hp =
      (((gram R s).det : ZMod p).val,PanelDet.trialCost b k s.card) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hn : p ≠ 2 := by
    intro h
    exact hp.coprime_iff_not_dvd.mp ho (by simp [h])
  have ht : SevenWords.Correct (Rank48.kernel b p (Rank48.generate b p)) p := by
    simpa only [PanelVote.engine,if_neg hn] using (PanelVote.engine_ok (n := s.card) hb)
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let A := Gram.reduce p (gram R s)
  obtain ⟨hg,hc⟩ := gramWords_spec b k hp hb R s hk
  have hd := PanelDet.detW_ok _ ht hb (A.submatrix e e)
  rw [Matrix.det_submatrix_equiv_self e] at hd
  simp only [panelTrial,Rank48.prepare_spec,hg,hc]
  exact Prod.ext (hd.trans (congrArg ZMod.val (Int.cast_det _).symm)) rfl

/-- The search for odd primes needs one extra bit of exclusion weight.
The requested list length is unchanged. -/
def panelWidth (B : ℕ) := Nat.clog 2 (PrimeTable.limitFor 2 (Radix.requests B))

theorem panelPrime_fits (B q : ℕ) (hq : q ∈ moduli 2 B) : q ≤ 2^panelWidth B :=
  (prime_bound 2 (Radix.requests B) q hq).trans (Nat.le_pow_clog (by decide) _)

def panelRun (B k : ℕ) (R : I → Finset J) (s : Finset I) :=
  let b := panelWidth B
  Radix.generate PrimeTable.direct 2 (by decide) b (b*Radix.requests B+1) B
    (panelTrial b k R s)

def panelBudget (B k d : ℕ) :=
  let l := Radix.requests B
  let b := panelWidth B
  let N := PrimeTable.limitFor 2 l
  l * PanelDet.trialCost b k d + tableEntryColumns b l +
    (PrimeTable.searchColumns N + PrimeTable.screeningColumns 2 N)

/-- No nonsingularity premise, even at primes dividing the answer. -/
theorem panelRun_spec (B k : ℕ) (R : I → Finset J) (s : Finset I)
    (hz : |(gram R s).det| ≤ (B : ℤ)) (hk : ∀ x y : s, (gram R s x y).natAbs < 2^k) :
    (panelRun B k R s).1 = (gram R s).det ∧
    (panelRun B k R s).2 ≤ panelBudget B k s.card := by
  let b := panelWidth B
  have hfit : (moduli 2 B).prod < 2^(b*Radix.requests B+1) := by
    have he : (moduli 2 B).length = Radix.requests B := (moduli_spec 2 B (by decide)).1
    rw [← he]
    exact (Radix.product_fits b _ (panelPrime_fits B)).trans_lt
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
  have he := Radix.generate_fixed PrimeTable.direct 2 B b _ (PanelDet.trialCost b k s.card)
    (by decide) (panelTrial b k R s) _ hz (panelPrime_fits B) hfit (fun q h hp =>
      panelTrial_spec b k q hp ((moduli_spec 2 B (by decide)).2.2.1 q h).2
        (panelPrime_fits B q h) R s hk)
  dsimp only [panelRun]
  rw [he]
  exact ⟨rfl,Nat.add_le_add le_rfl (PrimeTable.find_spec 2 (Radix.requests B)).2⟩

end DyadicRank.Bits
