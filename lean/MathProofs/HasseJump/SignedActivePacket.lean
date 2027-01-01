import MathProofs.HasseJump.SignedRoutes
import MathProofs.HasseJump.SignedTransferPrefix

/-! # Checked signed queries after deleting inactive vertices

The prefix coordinates are the retained names squared. A rank request
and a successful index reply instead carry a full original matrix.
-/

namespace HasseJump.Clique.Active
open HasseTreedepth Param CountProgram SignedDecisions
open Binary (Word value pairs)
open Biclique (square)
open Targets (Source)

abbrev Packet := PosetCode × List ℕ × Biclique.Packet

def build (x : Source) : Packet := (x.1.code,retained x,Biclique.pack (reduce x))

def test (q : Packet) (z : Word) : Bool × Word :=
  let small := shrink q.1.N q.2.1 z
  bif eqB (expand q.1.N q.2.1 small) z then Biclique.rank q.2.2 small else (false,[])

def recover (q : Packet) (i : Word) : Biclique.Output :=
  let r := Biclique.seek q.2.2 i
  bif r.1 then
    let z := expand q.1.N q.2.1 r.2.1
    (true,z,Refinement.finish q.1 z)
  else (false,[],[])

def answer (q : Packet) (b : Biclique.Batch) :=
  (b.1.map (Biclique.ask q.2.2),b.2.1.map (test q),b.2.2.map (recover q))

def deliver (u : Source × Biclique.Batch) :=
  let q := build u.1
  (q,answer q u.2)

variable (x : Source)

theorem prefix_count (z : Word) (h : z.length ≤ (retained x).length * (retained x).length) :
    value (Biclique.ask (build x).2.2 z) =
      (PrefixRank.fiber bit (opt x)
        (renamePrefix (name x) (((pairs (retained x).length).zip z).reverse))).card := by
  have bij : Set.BijOn (readback (name x))
      (↑(winners (wt x) x.1.code.rel)) (↑(winners (wt (reduce x)) (reduce x).1.code.rel)) :=
    bijection x
  have eq := transfer_count bij (((pairs (reduce x).1.code.N).zip z).reverse)
  rw [SignedDecisions.count_eq,SignedDecisions.count_eq] at eq
  exact (Biclique.ask_value (reduce x).1 (reduce x).2 z h).trans eq.symm

theorem total : value (Biclique.ask (build x).2.2 []) = (opt x).card := by
  rw [prefix_count x [] (Nat.zero_le _)]
  rw [List.zip_nil_right,List.reverse_nil]
  exact congrArg Finset.card (PrefixRank.fiber_nil bit (opt x))

theorem test_eq {S : Selection (Fin x.1.code.N)} (h : S ∈ opt x) :
    test (build x) (square S) =
      Biclique.rank (Biclique.pack (reduce x)) (square (readback (name x) S)) := by
  have same := (eqB_iff _ _).mpr (expand_eq x S h)
  simp only [test,build,shrink_eq,same,Bool.cond_true]

theorem reject (z : Word) (h : ¬ ∃ S ∈ opt x, z = square S) :
    test (build x) z = (false,[]) := by
  let small := shrink x.1.code.N (retained x) z
  change (bif eqB (expand x.1.code.N (retained x) small) z then
    Biclique.rank (Biclique.pack (reduce x)) small else (false,[])) = _
  cases e : eqB (expand x.1.code.N (retained x) small) z with
  | false => rfl
  | true =>
    apply Biclique.reject_matrix (reduce x).1 (reduce x).2 small
    rintro ⟨U,hu,eq⟩
    obtain ⟨S,win,rfl⟩ := (bijection x).2.2 hu
    refine h ⟨S,win,?_⟩
    exact ((eqB_iff _ _).mp e).symm.trans
      ((congrArg (expand x.1.code.N (retained x)) eq).trans (expand_eq x S win))

theorem reject_index (i : Word) (h : (opt x).card ≤ value i) :
    recover (build x) i = (false,[],[]) := by
  rw [count_eq x] at h
  simp only [recover,build,Biclique.reject_index (reduce x).1 (reduce x).2 i h,Bool.cond_false]

end HasseJump.Clique.Active
