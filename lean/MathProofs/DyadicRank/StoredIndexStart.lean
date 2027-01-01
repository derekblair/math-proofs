import MathProofs.DyadicRank.StoredIndexBank
import MathProofs.DyadicRank.StoredPortsCompile
import MathProofs.DyadicRank.StoredDispatchGenerator

/-! Close over the installed directory. Each specialization takes a
fresh traversal of its roots. The comparison with the previous compiler
is exact for all entries and all initial workspaces. -/
noncomputable section
namespace DyadicRank.StoredIndex
open Route (Input route)
open StoredDispatch (Work Source)
open StoredIssue (Generator)
open StoredBuild (prepare)
open StoredHead (envelope)
open StoredFlat (panels)
open Radix.PrimeTape (Entry)
variable {n e : ℕ} {s : Space}

structure Machine (n p : ℕ) where
  run : Generator n p Work
  setup : ℕ
  roots : ℕ

def start (o : Order (Fin n)) (N : Input n) (e p b r : ℕ) (f : Source n)
    (s : Space) : Machine n p :=
  let B := prepare N
  let T := route B.1.rows (depth o) o.vertices
  let D := install (address n e) (panels n (depth o) T.1) s
  let F := fun (q : Entry) (x : Work) =>
    letI : Fact q.val.Prime := ⟨q.property⟩
    let V := load (address n e) D
    let z := (StoredPorts.compile (p := p) (envelope n (depth o)) b q.val r f B.1
      (depth o) o.vertices V.1 0 (fun _ => []) x).1
    (StoredNet.program z.1,z.2)
  ⟨F,B.2+T.2+D.fee,D.length*StoredRoots.cost (address n e)⟩

theorem increment_cost (A x y c : ℕ) : (Bits.adc A x y c).2 = A := by
  induction A generalizing x y c with
  | zero => rfl
  | succ A ih => simp only [Bits.adc,ih]

theorem load_fee (A : ℕ) (D : Directory n) :
    (load A D).2 = D.length*StoredRoots.cost A := by
  change (StoredRoots.scan A D.space.roots D.length 0).2 = _
  generalize D.length = k
  suffices h : ∀ c, (StoredRoots.scan A D.space.roots k c).2 = k*StoredRoots.cost A from h 0
  induction k with
  | zero => simp [StoredRoots.scan]
  | succ k ih =>
    intro c
    simp only [StoredRoots.scan,ih,increment_cost,Sieve.Pinned.Discovery.Bitmap.Slab.fetch_probes,
      Nat.succ_mul]
    rw [Nat.add_comm _ (k*_)]
    rfl

set_option maxHeartbeats 1600000 in
theorem start_spec (o : Order (Fin n)) (N : Input n) (p b r : ℕ) (f : Source n)
    (hs : Fits n (Arena.entries N) s) :
    let e := Arena.entries N
    let a := start o N e p b r f s
    let t := StoredDispatch.start o N p b r f
    a.run = t.1 ∧ a.setup ≤ t.2 + storeFee n e ∧ a.roots ≤ rootFee n e := by
  let h := depth o
  let T := (route (StoredStream.clean N) h o.vertices).1
  let D := install (address n (Arena.entries N)) (panels n h T) s
  obtain ⟨_,_,hc,he,hr⟩ := install_spec _ hs (StoredFlat.nodes_le o N) (StoredFlat.trees_le o T)
  refine ⟨?_,Nat.add_le_add_left hc _,(load_fee _ D).symm.trans_le hr⟩
  funext q x
  let : Fact q.val.Prime := ⟨q.property⟩
  have hh := StoredPorts.compile_eq (p := p) (envelope n h) b q.val r f (prepare N).1 h
    o.vertices T [] 0 (fun _ => []) x
  rw [List.append_nil] at hh
  change (load _ D).1 = (panels n h T).map StoredPorts.view at he
  rw [← he] at hh
  exact congrArg (fun z => (StoredNet.program z.1.1,z.1.2)) hh

end DyadicRank.StoredIndex
