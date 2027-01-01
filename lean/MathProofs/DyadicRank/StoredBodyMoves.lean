import MathProofs.DyadicRank.StoredBodyRound
import MathProofs.DyadicRank.StoredBodyProducts

/-! An exact count of the moves reported by the recursive batch.
All packets have the same length and restore the links for the tail. -/
noncomputable section
namespace DyadicRank.StoredBody
open StoredBit StoredBit.Stream StoredLift StoredReuse.Machine
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {q w : ℕ} {b : Bank} (c : Plan q) (v : Weight q)

theorem ports_length (g : ℕ → ZMod q) (r : ℕ) : (ports g r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [ports,List.length_cons,ih]

theorem moves_eq [NeZero q] (hs : supplied c) (hq : q < 2^w)
    (hc : cursor (c.body ++ blank c) < 2^w)
    (hb : cursor (c.body ++ blank c)*w ≤ b.size)
    (hd : Ready w b (blank c) c.body 0) (us : List (List ℕ)) :
    (calls q w c.body.length (entry (blank c) c.body 0) c.out (requests c)
      (us.map (packet c v)) b).moves =
        us.length * (transfers c.body + 2*count c + (c.p+2)*c.n) := by
  induction us generalizing b with
  | nil => simp [calls]
  | cons u us ih =>
    obtain ⟨he,hp,h,hk,_⟩ := packet_spec c hs v u
    have hj := same_cursor he c.body
    have hl := (cursor_le (packet c v u) c.body).trans_eq hj
    obtain ⟨ha,hf,hs',hv,hd'⟩ := reload hq hp (port_legal h)
      (hl.trans_lt hc) ((Nat.mul_le_mul_right w hl).trans hb) he hs.2.1 hd
    have hz := StoredReuse.Machine.play_spec hq h hs' (hj.trans_lt hc)
      ((Nat.mul_le_mul_right w hj.le).trans (hb.trans_eq ha.symm)) hp hv hd' hk
    rw [hf] at hz
    obtain ⟨_,_,_,hr,hw,hb',_,hd'',_⟩ := hz
    have hback := (same_layout he.symm hs' hd'').2.2
    have ht := ih (hb.trans_eq (hb'.trans ha).symm) hback
    have hl' : (packet c v u).length = count c := ports_length _ _
    have hr' : (requests c).length = (c.p+2)*c.n := query_length _ _
    simp only [List.map_cons,calls,hr,hw,ht,hl',hr',List.length_cons,Nat.succ_mul,transfers]
    omega

theorem round_moves [NeZero q] (hs : supplied c) (hq : q < 2^w)
    (hc : cursor (c.body ++ blank c) < 2^w)
    (hb : cursor (c.body ++ blank c)*w ≤ b.size) :
    (run (schedule c v) b w).moves =
      (partitions c.p).length * (transfers c.body + 2*count c + (c.p+2)*c.n) := by
  obtain ⟨ha,hd,_⟩ := install_spec hq hs.1 hs.2.1 hc hb (Nat.two_pow_pos w)
  exact moves_eq c v hs hq hc (hb.trans_eq ha.symm) hd _

end DyadicRank.StoredBody
