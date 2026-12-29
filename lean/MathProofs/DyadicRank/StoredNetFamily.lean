import MathProofs.DyadicRank.StoredNetLink

/-! The program and the relocation price use the same prime.
At order zero there is no auxiliary host or relocation. -/
noncomputable section
namespace DyadicRank.StoredNet
open StoredJet (Site Program Family)
open StoredPad (hostList)
open MomentLocal (quota)
open Route (Input)
variable {n p b r : ℕ} {N : Input n}

def generate (o : Order (Fin n)) (N : Input n) (p b : ℕ) :
    Radix.PrimeTape.Entry → Program n p × ℕ :=
  if hn : 0 < n then
    let a : Fin n := ⟨0,hn⟩
    let P := builder (n+n) p b (StoredPad.order o) (hostList N a)
    fun q => wrap a (P q)
  else fun _ => (StoredPad.empty n p,0)

def family (o : Order (Fin n)) (N : Input n) (p b : ℕ) : Family n p :=
  let F := generate o N p b
  fun q => (F q).1

theorem family_eq (o : Order (Fin n)) (N : Input n) (p b : ℕ) :
    family o N p b = StoredPad.family o N (builder (n+n) p b) := by
  funext q
  by_cases h : 0 < n
  · simp only [family,generate,StoredPad.family,dite_eq_left h,wrap_eq]
  · simp only [family,generate,StoredPad.family,dite_eq_right h]

def coefficient (n p b : ℕ) := StoredPad.coefficient p (allowance (n+n) p b)

def relocation (n p b Q : ℕ) :=
  linkPrice (n+n) p (4*Q*allowance (n+n) p b) + shiftPrice p (Q*coefficient n p b)

set_option maxHeartbeats 1200000 in
theorem generate_spec (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r)
    (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0) :
    let Q := quota n (Arena.entries N) r p
    StoredPhysical.Valid N (Q*coefficient n p b) q.val (family o N p b q) ∧
      (generate o N p b q).2 ≤ relocation n p b Q := by
  have hf := supplies (n+n) b hr hp
  have hv : StoredPhysical.Valid N (quota n (Arena.entries N) r p * coefficient n p b)
      q.val (family o N p b q) := by
    rw [family_eq]
    exact StoredPad.family_valid o hn hr hp ha hf q hq ho
  refine ⟨hv,?_⟩
  by_cases h : 0 < n
  · let a : Fin n := ⟨0,h⟩
    have he := hf (StoredPad.order o) _ (StoredPad.loopless a hn)
      (StoredPad.rank_bound o a hr ha) q hq ho
    have hl := Nat.mul_le_mul_right (allowance (n+n) p b) (StoredPad.quota_le N a hr hp)
    dsimp only [family] at hv
    rw [generate,dite_eq_left h] at hv ⊢
    exact wrap_bound (L := 4*quota n (Arena.entries N) r p*allowance (n+n) p b)
      a (builder (n+n) p b (StoredPad.order o) (hostList N a) q)
      ⟨he.2.1,he.2.2.1.trans hl,he.2.2.2.trans hl⟩ hv.2.2.1 hv.2.2.2
  · rw [generate,dite_eq_right h]
    exact Nat.zero_le _

end DyadicRank.StoredNet
