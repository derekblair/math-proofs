import MathProofs.DyadicRank.StoredOrderPlace

/-! Sum the selector allowance including the actual row scan, sort
and name copy on every supplied candidate pool in the generated grid.
The last scans stay in this sum, even when also billed with a factor. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
open Batch (bits bits_mono)

def selectorCost (w : ℕ) (u : Level) :=
  w*u.seen + (u.sizes.map fun z =>
    Sort.fee w z.1 0 z.2 + z.1*(3*w) + w*meter z.1 z.2).sum

theorem one_cost (w a : ℕ) (s : Scan) :
    selectorCost w (one a s) = Sort.fee w a s.seen s.keys.length + a*(3*w) +
      w*meter a s.keys.length := by
  simp only [selectorCost,one,List.map_singleton,List.sum_singleton,Sort.fee]
  ring

theorem selector_join (w : ℕ) (u v : Level) :
    selectorCost w (join u v) = selectorCost w u + selectorCost w v := by
  simp only [selectorCost,join,List.map_append,List.sum_append]
  ring

theorem extras (w L : ℕ) (u : Level) (h : bits (u.sizes.map Prod.snd).sum ≤ L) :
    selectorCost w u ≤ w*(localFee u + (u.sizes.map Prod.fst).sum +
      6*L*(u.sizes.map Prod.snd).sum) := by
  rcases u with ⟨xs,v⟩
  simp only [selectorCost,localFee,support] at *
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons] at h ⊢
    have hx := (bits_mono (Nat.le_add_right ..)).trans h
    have hs := ih ((bits_mono (Nat.le_add_left ..)).trans h)
    have he := Nat.mul_le_mul_right (6*w) (Nat.mul_le_mul_right x.2 hx)
    unfold Sort.fee at hs ⊢
    ring_nf at he hs ⊢
    omega

def gridCost (s : Shape) (w : ℕ) (g : Grid) :=
  ((List.range s.height).map fun i => ((List.range s.height).map fun j =>
    selectorCost w (g.data i j)).sum).sum

variable {s : Shape} {r Q : ℕ} {N : Rows} {pick : Pick}

theorem grid_cost_le (w : ℕ) (hs : selects pick) (hr : 1 ≤ r)
    (hp : (generate s.n N pick).peak ≤ r) (hv : volume N (List.range s.n) ≤ s.e)
    (hn : s.n+1 ≤ Q) (he : s.e ≤ Q) (hc : r*s.e ≤ Q) (hq : r^2*s.n ≤ Q) :
    gridCost s w (generate s.n N pick) ≤ 179*w*Q*s.logSize^3 := by
  have hl := s.data_le.2.2.2
  refine (grid_le s.height s.height (w*(179*Q*s.logSize))
    (fun i j => selectorCost w ((generate s.n N pick).data i j)) ?_).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul hl hl)).trans_eq (by ring))
  intro i _ j _
  have h := bounds hs hr hp i j
  have hm := h.hits.trans (h.scanned.trans hv)
  have ha := h.candidates.trans_eq List.length_range
  have hb := localFee_le hn he hc hq hv h
  have ht := (bits_mono hm).trans s.data_le.2.2.1
  refine (extras w _ _ ht).trans (Nat.mul_le_mul_left _ ?_)
  have hx := Nat.le_mul_of_pos_right Q (show 0 < s.logSize by have := s.log_min; omega)
  have hy := Nat.mul_le_mul_left (6*s.logSize) (hm.trans he)
  rw [show 6*s.logSize*Q = 6*(Q*s.logSize) by ring] at hy
  rw [Nat.mul_assoc 172] at hb
  rw [Nat.mul_assoc 179]
  omega

end DyadicRank.StoredBit.FastLoop.Pivot.Access.Machine.Project
