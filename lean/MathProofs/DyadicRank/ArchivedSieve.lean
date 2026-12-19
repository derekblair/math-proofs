import MathProofs.DyadicRank.Archive
import MathProofs.DyadicRank.ImageSolve
import MathProofs.DyadicRank.ForestSpace
import MathProofs.DyadicRank.SelectionCost

/-! The stored projection arrays, screened prime stream and signed
injection result on the original input. Selection, storage and
arithmetic charges are separate. Abstract leaf costs are not bits. -/
noncomputable section
namespace DyadicRank.Cache
open Arena Route Sieve
open scoped Classical
variable {n : ℕ}

def columns (σ : PrimeTable.Screening) (n D M p : ℕ) :=
  let L := PrimeTable.limitFor D (Radix.requests (WordSieve.bound n M p))
  WordSieve.rounds n M p * WordSieve.unitPrice n M p + WordSieve.wide n M p +
    (PrimeTable.searchColumns L + σ.bound D L)

theorem from_lists (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x) (r R M : ℕ)
    (hr : 1 ≤ r) (h : bounded (Sparse.host N) r (depth o) o.vertices)
    (u v : Weight (Fin n)) {p : ℕ} (w : Fin p → Weight (Fin n)) (hm : 1 ≤ M)
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    let raw := Arena.compile o N
    let a := restore n raw
    let t := prepare (shared n) a.mem (depth o) o.vertices a.root
    let z := solve σ (Archive.mk (o := o) a t.saved) R M u v w
    z.1 = (∑ x, ∑ y, if x ≠ y then u x * v y *
      ∑ f : Fin p → Fin n, if Function.Injective f ∧
        ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
        then ∏ i, w i (f i) else 0 else 0) ∧
    z.2 ≤ columns σ n (Sparse.common N (depth o) o.vertices) M p ∧
    sizeBits raw + storage (depth o) o.vertices t.saved ≤
      (2*setup n (Arena.entries N)+3)*word n (Arena.entries N) + capacity n r (height n) n ∧
    (charge (word n (Arena.entries N)) o a t : ℝ) ≤ Cache.allowance o N r := by
  let a := restore n (Arena.compile o N)
  have e : Ready o N a := (compiled o N).1
  have he := solve_eq σ e R M u v w
  have hd : Arena.avoid a o = Sparse.common N (depth o) o.vertices := by
    rw [Arena.avoid,Arena.exclusions_eq _ _ _ e.tree,max_eq_right (Sparse.common_pos _ _ _)]
  obtain ⟨hz,hc,_⟩ := WordSieve.from_lists o N hn R M u v w hm hu hv hw
  refine ⟨(congrArg Prod.fst he).trans hz,?_,retained o N r h,charge_le o N r hr h⟩
  change (solve σ (freeze o a) R M u v w).2 ≤ _
  rw [he,← hd]
  exact Nat.add_le_add hc (σ.spec _ _).2

def divideCopies (σ : PrimeTable.Screening) {o : Order (Fin n)} (a : Archive o) (R p : ℕ) :=
  let z := solve σ a R 1 (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)
  Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs

theorem divideCopies_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (hn : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (R p : ℕ) (hp : 3 ≤ p) :
    divideCopies σ (Cache.build o N) R p =
      ((edgeSets (fun x => (N x).toFinset) p).card,0,
        inputBits n p * (Nat.clog 2 (2*p.factorial)+1)) := by
  rw [divideCopies,Cache.build,solve_eq σ (compiled o N).1]
  exact WordSieve.divideCopies_spec o N hn hs R p hp

end DyadicRank.Cache
