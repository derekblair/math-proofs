import MathProofs.DyadicRank.StoredChainRead

/-! Traverse the panel once for endpoint jobs. On a successful
inspection this is a field-independent program for all inputs. -/
namespace DyadicRank.StoredChain
open Finset Tape Tape.Formula
open Route (Input Panel)
open StoredJet (Site Program)
open Sieve.Pinned.Discovery (prepare keys keys_spec ids)
variable {n p : ℕ} {N : Input n} {R : Type} [CommRing R]

def pair (p : ℕ) (x y : Fin n) : Expr n p :=
  node true (node true (.leaf (.inl (.inl false,x))) (.leaf (.inl (.inl true,y))))
    (fold p (diff x y))

def line (b : Panel n) (p : ℕ) (x : Fin n) :=
  collect (pair p x) (keys b x)

def body (b : Panel n) (p : ℕ) := collect (line b p) (List.finRange n)

def generate (N : Input n) (p : ℕ) : Program n p :=
  let b := (prepare N).1
  StoredBind.program (table b p) (body b p)

theorem pair_value (h : Law N) (v : Site n p → R) {x y : Fin n} (hy : y ∈ N x) :
    value (view (prepare N).1 v) (pair p x y) = StoredQuot.raw N v x y :=
  congrArg (fun a => v (.inl false,x) * v (.inl true,y) * a) (middle_value h v hy)

theorem body_value (h : Law N) (hp : 0 < p) (v : Site n p → R) :
    value (view (prepare N).1 v) (body (prepare N).1 p) = StoredCut.polynomial N p R v := by
  rw [← arcs h hp v,body,value_collect,← List.sum_toFinset _ (List.nodup_finRange n),ids]
  refine sum_congr rfl fun x _ => ?_
  rw [line,value_collect,← List.sum_toFinset _ (keys_spec N x).1,(keys_spec N x).2]
  exact sum_congr rfl fun y hy => pair_value h v (List.mem_toFinset.mp hy)

theorem generate_eq (h : Law N) (hp : 0 < p) (v : Site n p → R) :
    StoredSynth.result (generate N p) v = StoredCut.polynomial N p R v :=
  (StoredBind.program_eq (table (prepare N).1 p) (body (prepare N).1 p) v).trans
    (body_value h hp v)

end DyadicRank.StoredChain
