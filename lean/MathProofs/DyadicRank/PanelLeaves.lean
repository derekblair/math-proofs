import MathProofs.DyadicRank.LeafTally
import MathProofs.DyadicRank.SieveField

/-! Path construction and contraction on a supplied store. Use the
schoolbook moment schedule at every prime. The rank bound is needed
only in the estimate. -/
noncomputable section
namespace DyadicRank.Hier
open Sparse
variable {n q r : ℕ} [Fact q.Prime] {o : Order (Fin n)} {N : Route.Input n}

def leafColumns (n d b r k m j : ℕ) :=
  let R := width d r k
  (m*n*pathRate d r R + n*(j+3+d*(2*(10*j+20)*R^j+3))) * opColumns b

/-- Each path is built once. For at least two paths, cutoff base one
selects the two moment tables on every nontrivial split. -/
def contractWords (b : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (diag : Bool) (ks : List (List (Fin n → ZMod q))) (u v : Fin n → ZMod q) :=
  let y := countT 1 diag ks u v (depth o) o.vertices (stored o t)
  (y.val.val,((ks.map (chainCost o t)).sum + y.ops)*opColumns b)

theorem contractWords_le (b : ℕ) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (diag : Bool) (ks : List (List (Fin n → ZMod q))) (u v : Fin n → ZMod q)
    (k : ℕ) (hk : ∀ ws ∈ ks, ws.length ≤ k) :
    (contractWords b o t diag ks u v).2 ≤
      leafColumns n (depth o) b r k (internal ks) ks.length := by
  let R := width (depth o) r k
  have hR : 1 ≤ R := hr.trans (Nat.le_add_right _ _)
  have hf (ws) (h : ws ∈ ks) : width (depth o) r ws.length ≤ R :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (hk ws h)) _
  have hc := chainSum_le o t ks r R ht hf
  have hy := countT_ops_at R 1 hR diag ks u v hR (depth o) o.vertices (stored o t)
    (Nat.le_pow_clog (by decide) _) (fun ws h =>
      weaken (flip_fits (chain_fits o t ws r ht)) (hf ws h))
  rw [Arena.length_eq] at hc hy
  exact Nat.mul_le_mul_right _ (Nat.add_le_add hc hy)

theorem contractWords_spec (b : ℕ) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (edge (ZMod q) N) (depth o) o.vertices t)
    (diag : Bool) (ks : List (Weights (Fin n))) (u v : Fin n → ℤ)
    (k : ℕ) (hk : ∀ ws ∈ ks, ws.length ≤ k) :
    let y := contractWords b o t diag (ks.map (liftPath (ZMod q)))
      (fun x => (u x : ZMod q)) (fun x => (v x : ZMod q))
    y.1 = (masked diag N ks u v : ZMod q).val ∧
    y.2 ≤ leafColumns n (depth o) b r k (internal ks) ks.length := by
  constructor
  · simp only [contractWords,countT_val,count_cast _ diag o N t he 1 ks u v]
  · have hf : ∀ ws ∈ ks.map (liftPath (ZMod q)), ws.length ≤ k := by
      intro ws hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      simpa only [liftPath,List.length_map] using hk w hw
    have hc := contractWords_le (o := o) b t ht hr diag _ (fun x => (u x : ZMod q))
      (fun x => (v x : ZMod q)) k hf
    simpa only [internal,List.map_map,Function.comp_def,liftPath,List.length_map] using hc

end DyadicRank.Hier

namespace DyadicRank.WordSieve
open Sieve Hier Finset
variable {n q r p : ℕ} [Fact q.Prime] {o : Order (Fin n)} {N : Route.Input n}

/-- Only one internal vertex per surviving path, even after many merges. -/
def injectionLeaves (n d b r p : ℕ) :=
  leafSum p (fun j => leafColumns n d b r 1 j j)

theorem injectionLeaves_le (n d b r p : ℕ) (hr : 1 ≤ r) :
    injectionLeaves n d b r p ≤ p.factorial * leafColumns n d b r 1 p p := by
  unfold injectionLeaves
  apply leafSum_le
  intro j hj
  have hw : 1 ≤ width d r 1 := hr.trans (Nat.le_add_right _ _)
  dsimp only [leafColumns]
  gcongr

def injectLeaf (b : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (x y : Row (Fin n)) (zs : List (Row (Fin n))) :=
  contractWords b o t false (zs.map fun z => [unpack q z]) (unpack q x) (unpack q y)

theorem unpack_repr (w : Weight (Fin n)) :
    unpack q (reprRow q w) = fun i => (w i : ZMod q) := by
  funext i
  simp [unpack,reprRow]

theorem injectLeaf_spec (b : ℕ) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (u v : Weight (Fin n)) (zs : List (Weight (Fin n))) :
    let y := injectLeaf b o t (reprRow q u) (reprRow q v) (zs.map (reprRow q))
    y.1 = (masked false N (Sieve.paths zs) u v : ZMod q).val ∧
    y.2 ≤ leafColumns n (depth o) b r 1 zs.length zs.length := by
  have hk : ∀ ws ∈ Sieve.paths zs, ws.length ≤ 1 := by
    intro ws hw
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
    exact le_rfl
  have h := contractWords_spec (o := o) b t ht hr he false (Sieve.paths zs) u v 1 hk
  rw [path_count] at h
  simpa only [injectLeaf,List.map_map,Function.comp_def,Sieve.paths,liftPath,
    List.map_cons,List.map_nil,unpack_repr,List.length_map] using h

/-- Share the input reductions and signed recurrence across contraction
algorithms. The terminal callback receives the two reduced endpoints. -/
def evalRows (b q M : ℕ) (eval : Row (Fin n) → Row (Fin n) → List (Row (Fin n)) → ℕ × ℕ)
    (u v : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  let k := Nat.clog 2 (M+1)
  let x := input b q k u
  let y := input b q k v
  let z := fun i => input b q k (w i)
  let a := runWith b q p (fun i => (z i).1) (eval x.1 y.1)
  (a.1,x.2+y.2+(∑ i, (z i).2)+a.2)

theorem evalRows_spec (b M : ℕ) (hq : q ≤ 2^b)
    (eval : Row (Fin n) → Row (Fin n) → List (Row (Fin n)) → ℕ × ℕ)
    (u v : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i))
    (F : ℕ → ℕ) (hs : ∀ zs : List (Weight (Fin n)),
      let y := eval (reprRow q u) (reprRow q v) (zs.map (reprRow q))
      y.1 = (masked false N (Sieve.paths zs) u v : ZMod q).val ∧ y.2 ≤ F zs.length) :
    let y := evalRows b q M eval u v w
    y.1 = (target N u v w : ZMod q).val ∧ y.2 ≤ columns b n M p + leafSum p F := by
  let f := fun zs => masked false N (Sieve.paths zs) u v
  let g := eval (reprRow q u) (reprRow q v)
  let e := fun zs : List (Weight (Fin n)) => (g (zs.map (reprRow q))).2
  have ha := runWith_spec b hq p w f e g (fun zs => Prod.ext (hs zs).1 rfl)
  have hc : Sieve.visit (· + ·) p w e ≤ leafSum p F :=
    visit_le_leafSum p w e F (fun zs => (hs zs).2)
  unfold g at ha
  simp only [evalRows,input_spec b hq M _ hu,input_spec b hq M _ hv,
    fun i => input_spec b hq M _ (hw i),ha,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,columns]
  refine ⟨rfl,?_⟩
  rw [← Nat.add_assoc]
  refine Nat.add_le_add (le_of_eq ?_) hc
  ring

def injectStore (b M : ℕ) (o : Order (Fin n)) (t : Store (Fin n) (ZMod q) (depth o))
    (u v : Weight (Fin n)) (w : Fin p → Weight (Fin n)) :=
  evalRows b q M (injectLeaf b o t) u v w

theorem injectStore_spec (b M : ℕ) (hq : q ≤ 2^b) (t : Store (Fin n) (ZMod q) (depth o))
    (ht : Fits r (depth o) t) (hr : 1 ≤ r)
    (he : Holds (Sparse.edge (ZMod q) N) (depth o) o.vertices t)
    (u v : Weight (Fin n)) (w : Fin p → Weight (Fin n))
    (hu : small M u) (hv : small M v) (hw : ∀ i, small M (w i)) :
    let y := injectStore b M o t u v w
    y.1 = (target N u v w : ZMod q).val ∧
    y.2 ≤ columns b n M p + injectionLeaves n (depth o) b r p := by
  exact evalRows_spec b M hq (injectLeaf b o t) u v w hu hv hw
    (fun j => leafColumns n (depth o) b r 1 j j) (injectLeaf_spec (o := o) b t ht hr he u v)

end DyadicRank.WordSieve
