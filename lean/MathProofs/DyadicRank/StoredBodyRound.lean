import MathProofs.DyadicRank.StoredBodyGraph
import MathProofs.DyadicRank.StoredBodyDeposit

/-! The transfer to the signed scan is independent of how a supplied
body was obtained. Only the final theorem specializes to the walk body. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredLift
open StoredBit.Stream (cursor field)
open StoredReuse.Machine (run)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {q w : ℕ} (c : Plan q) (v : Weight q) (b : Bank)

def finish (w : ℕ) :=
  let t := run (schedule c v) b w
  pack w c.p c.n (combine c v (partitions c.p) t.answers) t.bank

def position {p n : ℕ} : Request p n → ℕ
  | none => 0
  | some j => offset n (key j)+1

def result (w : ℕ) (j : Request c.p c.n) :=
  let a := (finish c v b w).1
  match j with
  | none => field q w a 0
  | some t => v (key t) * field q w a (position (some t))

def copies (p n : ℕ) := (p+2)*n+1+2*((partitions p).length*((p+2)*n))

theorem site_room : (c.p+2)*c.n+1 ≤ cursor (c.body ++ blank c) := by
  refine le_trans ?_ (StoredReuse.Machine.cursor_le _ _)
  rw [blank,(ports_spec _ _).1,address,count,Nat.mul_left_comm (c.p+2) 2]
  omega

theorem finish_spec [NeZero q] (h : supplied c) (hq : q < 2^w)
    (hc : cursor (c.body ++ blank c) < 2^w)
    (hb : cursor (c.body ++ blank c)*w ≤ b.size) :
    (finish c v b w).1.size = b.size ∧ (finish c v b w).2 = copies c.p c.n ∧
      ∀ j, result c v b w j = observe v (execute c v b w) j := by
  obtain ⟨ha,_,hs,_⟩ := StoredReuse.Machine.run_spec (schedule c v) b hq (fits c h v) hc hb
  have he : (run (schedule c v) b w).answers = (partitions c.p).map (answer c v) := by
    rw [ha]
    simp only [schedule,List.map_map]
    rfl
  have hu := combined c v (partitions c.p) (fun _ hi => hi)
  have hx : bounded c.p c.n (execute c v b w).2 ∧
      (execute c v b w).2.length = (partitions c.p).length*((c.p+2)*c.n) := by
    rw [execute,he]
    exact hu
  obtain ⟨ht,hl,h₀,hj⟩ := pack_spec hq v (execute c v b w) hx.1
    (((Nat.mul_le_mul_right w (site_room c)).trans hb).trans_eq hs.symm)
  rw [hx.2] at hl
  refine ⟨ht.trans hs,hl,fun j => ?_⟩
  cases j with
  | none => exact h₀
  | some j => exact hj j

theorem result_eq [NeZero q] {n p : ℕ} (N : Pattern.Host n) (a : Fin n)
    (z : Pattern.Weight p n) (hp : 0 < p) (hN : ∀ x, x ∉ N x)
    (hq : q < 2^w) (hc : cells p N < 2^w) (hb : cells p N*w ≤ b.size)
    (j : Request p n) :
    result (program q p N a) (weights q z) b w j = (target N z j : ZMod q) := by
  refine Eq.trans ?_ (residue N a z hp hN b hq hc hb j)
  have he := program_cursor q p N a
  exact (finish_spec (program q p N a) (weights q z) b (supplied_program q p N a) hq
    (he.trans_lt hc) ((Nat.mul_le_mul_right w he.le).trans hb)).2.2 j

end DyadicRank.StoredBody
