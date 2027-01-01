import MathProofs.DyadicRank.SlotArchive
import MathProofs.DyadicRank.ArchivedSieve

/-! The signed injection sieve on the slot archive. The oracle reuses
one opened store across the leaves of each residue. -/
noncomputable section
namespace DyadicRank.Cache.Slots
open Arena Route Sieve
open scoped Classical
variable {n p : ℕ} {N : Input n} {o : Order (Fin n)} {v : Image n}

def injectOracle (o : Order (Fin n)) (v : Image n) (f : Tree (depth o) o.vertices)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) : Radix.Oracle :=
  fun q hp =>
    let : Fact q.Prime := ⟨hp⟩
    let t := factors (ZMod q) v (depth o) o.vertices v.root f
    let leaf := if (16 : ZMod q) = 0 then WordSieve.onStore o q 0 t
      else fun x y zs =>
        (GridMoments.visit (Nat.clog 2 q) false (zs.map fun a => [WordSieve.unpack q a])
          (WordSieve.unpack q x) (WordSieve.unpack q y) (depth o) o.vertices (Hier.stored o t)).val
    WordSieve.onLeaf (max (WordSieve.bits n M p) (Nat.clog 2 q)) q M leaf u z w

theorem injectOracle_eq (e : Ready o N v) (M : ℕ) (u z : Weight (Fin n))
    (w : Fin p → Weight (Fin n)) :
    injectOracle o v (record v.mem (depth o) o.vertices v.root) M u z w =
      Cache.oracle (freeze o v) 0 M u z w := by
  funext q hp
  let : Fact q.Prime := ⟨hp⟩
  have he : fieldStore (freeze o v) (ZMod q) = Sparse.buildOver (ZMod q) N (depth o) o.vertices :=
    openTree_eq _ e e.tree
  simp only [injectOracle,Cache.oracle,he,factors_eq _ e e.tree]
  split
  · rfl
  next hn =>
    simp only [GridMoments.visit_eq (Nat.le_pow_clog (by decide) _) hn]
    rfl

def inject (σ : PrimeTable.Screening) (o : Order (Fin n)) (v : Image n)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  let f := record v.mem (depth o) o.vertices v.root
  let D := divisors (depth o) o.vertices f
  Radix.generate σ (max 1 D) (Nat.lt_of_succ_le (le_max_left _ _))
    (WordSieve.bits n M p) (WordSieve.wide n M p) (WordSieve.bound n M p)
    (injectOracle o v f M u z w)

theorem inject_eq (σ : PrimeTable.Screening) (e : Ready o N v)
    (M : ℕ) (u z : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :
    inject σ o v M u z w = Cache.solve σ (freeze o v) 0 M u z w := by
  simp only [inject,Cache.solve,injectOracle_eq e,divisor,freeze,divisors_eq e.tree,product_eq e.tree]

theorem from_lists (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n)
    (hn : ∀ x, x ∉ N x) (M : ℕ) (u v : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hm : 1 ≤ M) (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    let z := inject σ o (restore n (Arena.compile o N)) M u v w
    z.1 = (∑ x, ∑ y, if x ≠ y then u x * v y *
      ∑ f : Fin p → Fin n, if Function.Injective f ∧
        ∀ i, f i ≠ x ∧ f i ≠ y ∧ f i ∈ N x ∧ y ∈ N (f i)
        then ∏ i, w i (f i) else 0 else 0) ∧
    z.2 ≤ Cache.columns σ n (Sparse.common N (depth o) o.vertices) M p := by
  let a := restore n (Arena.compile o N)
  have e : Ready o N a := (compiled o N).1
  have hd : Arena.avoid a o = Sparse.common N (depth o) o.vertices := by
    rw [Arena.avoid,Arena.exclusions_eq _ _ _ e.tree,max_eq_right (Sparse.common_pos _ _ _)]
  obtain ⟨hz,hc,_⟩ := WordSieve.from_lists o N hn 0 M u v w hm hu hv hw
  have he := (inject_eq σ e M u v w).trans (Cache.solve_eq σ e 0 M u v w)
  refine ⟨(congrArg Prod.fst he).trans hz,?_⟩
  change (inject σ o a M u v w).2 ≤ _
  rw [he,← hd]
  exact Nat.add_le_add hc (σ.spec _ _).2

def copies (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n) (p : ℕ) :=
  let z := inject σ o (restore n (Arena.compile o N)) 1 (fun _ => 1) (fun _ => 1)
    (fun _ : Fin p => fun _ => 1)
  Bits.divide (Nat.clog 2 (2*p.factorial)) (2*p.factorial) (inputBits n p) z.1.natAbs

theorem copies_spec (σ : PrimeTable.Screening) (o : Order (Fin n)) (N : Input n)
    (hn : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (hp : 3 ≤ p) :
    copies σ o N p = ((edgeSets (fun x => (N x).toFinset) p).card,0,
      inputBits n p * (Nat.clog 2 (2*p.factorial)+1)) := by
  rw [copies,inject_eq σ (compiled o N).1]
  exact Cache.divideCopies_spec σ o N hn hs 0 p hp

end DyadicRank.Cache.Slots
