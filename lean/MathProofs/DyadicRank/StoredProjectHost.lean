import MathProofs.DyadicRank.StoredProjectGrid
import MathProofs.DyadicRank.StoredProjectTree
import MathProofs.DyadicRank.StoredFastLoopDouble

/-! Combined bit probes for prepared selection and factor calls on
each host. This is a sum of local budgets with supplied inputs. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Batch (bits bits_mono)

def scale (s : Shape) (r : ℕ) := r*s.e+(s.n+1)*r^2

def combined (q w : ℕ) (s : Shape) (N : Rows) :=
  let h := Nat.clog 2 s.n
  gridCost s w (generate s.n N (pick q)) + treeBill q w h N h (List.range s.n)

variable {s : Shape} {N : Rows} {r n v : ℕ}

theorem allowance_le (hr : 1 ≤ r) (hv : v ≤ s.e) (w : ℕ) :
    allowance w r (bits v) s.n v ≤ w*(75*s.logSize*scale s r) := by
  have hl := s.log_min
  have hb := (bits_mono hv).trans s.data_le.2.2.1
  have hx : (49+2*bits v)*r^2*s.n ≤ 75*s.logSize*((s.n+1)*r^2) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right (r^2)
      (show 49+2*bits v ≤ 75*s.logSize by omega)) (show s.n ≤ s.n+1 by omega)).trans_eq (by ring)
  have he : (9+48*bits v)*v + 18*r*v ≤ 75*s.logSize*(r*s.e) := by
    have hr' := Nat.le_mul_of_pos_right s.logSize hr
    have hl' := Nat.le_mul_of_pos_left r (show 0 < s.logSize by omega)
    have h : 9+48*bits v+18*r ≤ 75*(s.logSize*r) := by omega
    rw [← Nat.add_mul]
    exact (Nat.mul_le_mul h hv).trans_eq (by ring)
  unfold allowance scale
  rw [Nat.add_assoc,Nat.mul_add (75*s.logSize) (r*s.e),Nat.add_comm (75*s.logSize*(r*s.e))]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hx he)

theorem combined_le (q w : ℕ) [Fact q.Prime] (hr : 1 ≤ r)
    (hn : simple N (List.range s.n)) (hb : Siblings s.n N r)
    (hv : volume N (List.range s.n) ≤ s.e) :
    combined q w s N ≤ 254*w*scale s r*s.logSize^3 := by
  have ha := Nat.le_mul_of_pos_right (s.n+1) (Nat.one_le_pow 2 r hr)
  have he := Nat.le_mul_of_pos_left s.e hr
  have hq := Nat.mul_le_mul_left (r^2) (show s.n ≤ s.n+1 by omega)
  rw [Nat.mul_comm (r^2) (s.n+1)] at hq
  have hg := grid_cost_le (s := s) (Q := scale s r) w (pick_selects q) hr
    (generated_le q hn hb) hv (ha.trans (Nat.le_add_left ..)) (he.trans (Nat.le_add_right ..))
    (Nat.le_add_right ..) (hq.trans (Nat.le_add_left ..))
  have hh : Nat.clog 2 s.n ≤ s.logSize := (Nat.le_add_right _ 2).trans s.data_le.2.2.2
  have ht := (ranked q hr hn hb w).trans (Nat.mul_le_mul hh (allowance_le hr hv w))
  have hl : s.logSize^2 ≤ s.logSize^3 :=
    Nat.pow_le_pow_right (by have := s.log_min; omega) (by decide)
  have hw : s.logSize * (w*(75*s.logSize*scale s r)) ≤ 75*w*scale s r*s.logSize^3 :=
    (show _ = 75*w*scale s r*s.logSize^2 by ring).trans_le (Nat.mul_le_mul_left _ hl)
  exact (Nat.add_le_add hg (ht.trans hw)).trans_eq (by ring)

variable (o : Order (Fin n)) (G : Route.Input n) (a : Fin n)

theorem both_hosts (M p q w : ℕ) [Fact q.Prime] (hr : 1 ≤ r)
    (hb : DyadicRank.bounded (Sparse.host G) r (depth o) o.vertices) :
    let s : Shape := ⟨n,Arena.entries G,M,p⟩
    let t := enlarged G M p
    combined q w s (ordered o G) ≤ 254*w*scale s r*s.logSize^3 ∧
    combined q w t (doubled o G a) ≤ 254*w*scale t r*t.logSize^3 := by
  intro s t
  exact ⟨combined_le (s := s) q w hr (ordered_simple o G) (ordered_bound o G hb)
    (volume_le o G),combined_le (s := t) q w hr
      (ordered_simple (StoredPad.order o) (StoredPad.hostList G a))
      (doubled_rank o G a hr hb) (doubled_volume o G a)⟩

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
