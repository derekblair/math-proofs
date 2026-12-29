import MathProofs.DyadicRank.StoredBuildBlockProgram

/-! Run a correction above a reserved prefix, then run an
arbitrary program on its initial file. Its instructions can
overwrite inputs. Only the parked correction must survive. -/
namespace DyadicRank.StoredBuild
open Tape (run run_append)
open Tape.Formula (File slot initial slot_ne)
open Tape.Ram (SimpleCode)
open Block (move shift emitTo)
open StoredJet (Site Program)
variable {n p : ℕ} {R I : Type} [CommRing R]

def joinTape (P : Program n p) (a : Block (Site n p)) : Program n p :=
  let k := P.k + a.cost
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k (P.k+1)
  ⟨k,emitTo k a (P.k+1) (move (shift k 0) P.code ++ [(i,.add i j)])⟩

theorem join_spec (P : Program n p) (a : Block (Site n p))
    (hp : SimpleCode P.code) (ha : a.Simple) :
    SimpleCode (joinTape P a).code ∧ (joinTape P a).code.length = a.cost+P.code.length+1 ∧
      (joinTape P a).k = P.k+a.cost := by
  let k := P.k+a.cost
  let i := slot (Site n p) k 0
  let j := slot (Site n p) k (P.k+1)
  have ht := (Block.move_simple (shift k 0) hp).append
    (SimpleCode.single i (.add i j) True.intro)
  obtain ⟨hs,he⟩ := Block.emit_spec a ha (P.k+1) _ ht
  refine ⟨hs,he.trans ?_,rfl⟩
  rw [List.length_append,move,List.length_map,List.length_singleton,Nat.add_assoc]

theorem restart {u k : ℕ} (hu : u+1 ≤ k) (v : I → R) (y : File I k → R)
    (hi : ∀ i, y (.inl i) = v i) (hz : ∀ j < u+1, y (slot I k j) = initial k v (slot I k j)) :
    y ∘ (shift k 0 : File I u → File I k) = initial u v ∧
      ∀ i : File I u, slot I k (u+1) ≠ shift k 0 i := by
  constructor
  · funext i
    cases i with
    | inl x => exact hi x
    | inr j =>
      change y (slot I k (0+j.val)) = 0
      rw [zero_add]
      exact hz j.val j.isLt
  intro i
  cases i with
  | inl x => simp [shift,slot]
  | inr j =>
    rw [shift,zero_add]
    exact (slot_ne I j.isLt hu).symm

end DyadicRank.StoredBuild
