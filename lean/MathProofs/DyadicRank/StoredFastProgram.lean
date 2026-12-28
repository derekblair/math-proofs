import MathProofs.DyadicRank.StoredFastBudget

/-! Select the program from the length allowance alone. It implements
the whole function on dual inputs, with no choice depending on the
evaluation point or the adjoint seed. -/
noncomputable section
namespace DyadicRank.StoredFast
open Finset StoredJet StoredCut
open Sieve.Pinned (term)
open MomentLocal (quota)
open scoped Classical
variable {n p b q r L : ℕ} {N : Fin n → List (Fin n)}

set_option maxHeartbeats 2000000 in
theorem represent [Fact q.Prime] (o : Order (Fin n)) (hn : ∀ x, x ∉ N x)
    (hr : 1 ≤ r) (hp : 3 ≤ p) (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hq : q ≤ 2^b) (ho : (16 : ZMod q) ≠ 0) (hg : q.Coprime (divisor o N)) :
    Can ∅ ((quota n (Arena.entries N) r p*factor (depth o) p b+1)*multiplier p)
      (polynomial N p (DualNumber (ZMod q))) := by
  let v := freeInputs (Site n p) (DualNumber (ZMod q))
  have hi (i : Site n p) : Can ∅ 0 (v i) := input _ _
  change Can ∅ _ (∑ x, ∑ y, ∑ f : Fin p → Fin n, term N v x y f)
  rw [← literal N v (leafSum N v) (fun _ => rfl)]
  refine StoredCut.eliminate (mids v) _ (fun i x => hi (.inr i,x))
    (le_refl (grow p 0)) ?_
  intro zs hl hz
  rw [leaf_rect N hn v zs,← o.covers]
  have hd : 0+(depth o+1)*r+1 ≤ (depth o+2)*r := by rw [Nat.succ_mul (depth o+1)]; omega
  have ht := visit hq ho (by omega : 1 ≤ (depth o+2)*r) hp _ _
    (fun x => hi (.inl false,x)) (fun y => hi (.inl true,y))
    zs hl hz (depth o) o.vertices 0 o.nodup (Nat.le_pow_clog (by decide) _) hg ha hd
    (by rw [o.covers]; exact top N _ _ zs)
  apply ht.raise
  rw [o.covers,Arena.length_eq]
  exact root_bound o N b hr hp

def GoodFormula (o : Order (Fin n)) (N : Fin n → List (Fin n)) (L : ℕ)
    (q : Radix.PrimeTape.Entry) (a : Tape.Formula (Site n p)) :=
  @Implements n p q.val ⟨q.property⟩ o N 0 (StoredDag.program a) ∧
    Tape.Ram.SimpleFormula a ∧ (StoredDag.keys a).card+2 ≤ L

def select (o : Order (Fin n)) (N : Fin n → List (Fin n)) (L p : ℕ)
    (q : Radix.PrimeTape.Entry) : Tape.Formula (Site n p) :=
  if h : ∃ a : Tape.Formula (Site n p), GoodFormula o N L q a then Classical.choose h else .lit 0

def family (o : Order (Fin n)) (N : Fin n → List (Fin n)) (L p : ℕ) : Family n p :=
  fun q => StoredDag.program (select o N L p q)

theorem selected (o : Order (Fin n)) (hn : ∀ x, x ∉ N x) (hr : 1 ≤ r) (hp : 3 ≤ p)
    (ha : bounded (Sparse.host N) r (depth o) o.vertices)
    (hl : quota n (Arena.entries N) r p * coefficient (depth o) p b ≤ L)
    (q : Radix.PrimeTape.Entry) (hq : q.val ≤ 2^b) (ho : (16 : ZMod q.val) ≠ 0)
    (hg : q.val.Coprime (divisor o N)) :
    @Implements n p q.val ⟨q.property⟩ o N 0 (family o N L p q) ∧
    Tape.Ram.SimpleFormula (select o N L p q) ∧ (StoredDag.keys (select o N L p q)).card+2 ≤ L := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  have hex : ∃ a : Tape.Formula (Site n p), GoodFormula o N L q a := by
    obtain ⟨a,s,hs,he,hk,hc⟩ := represent o hn hr hp ha hq ho hg
    rw [empty_union] at hk
    refine ⟨a,?_,hs,(Nat.add_le_add_right ((card_le_card hk).trans hc) 2).trans
      ((code_bound _ _ _ _ hr hp).trans hl)⟩
    intro v
    rw [StoredDag.program_eq,he,apply_poly,StoredJet.contract_eq q.val o N hn hg]
  unfold family
  rw [select,dif_pos hex]
  exact Classical.choose_spec hex

end DyadicRank.StoredFast
