import MathProofs.DyadicRank.StoredBitMixCancel
import MathProofs.DyadicRank.StoredBitMixEmit

/-! One weighted list describes the marked terms for a site. The terms
are witnesses for the contract on each live answer. Neither enumeration
of image lists nor a compatibility test is part of the emitted code. -/
namespace DyadicRank.StoredBit.Mix
open scoped Classical

abbrev Terms := List (List ℕ × ℤ)

def distinctSum (ts : Terms) : ℤ :=
  (ts.map fun t => if t.1.Nodup then t.2 else 0).sum

noncomputable def branch (K : Type) [CommRing K] (ts : Terms) (w : List ℕ) : K :=
  (ts.map fun t => if Compatible w t.1 then (t.2 : K) else 0).sum

theorem weighted_sum (K : Type) [CommRing K] (p : ℕ) (ts : Terms)
    (ht : ∀ t ∈ ts, t.1.length = p) :
    ((partitions p).map fun w => mu K w * branch K ts w).sum = (distinctSum ts : K) := by
  induction ts with
  | nil => simp [branch, distinctSum]
  | cons t ts ih =>
    have he (w : List ℕ) :
        mu K w * branch K (t :: ts) w = mass K t.1 w * (t.2 : K) + mu K w * branch K ts w := by
      by_cases hc : Compatible w t.1 <;> simp [branch, mass, hc, mul_add]
    have hc := cancel K t.1
    rw [ht t List.mem_cons_self] at hc
    simp_rw [he]
    rw [List.sum_map_add, List.sum_map_mul_right, hc,
      ih (fun u hu => ht u (List.mem_cons_of_mem _ hu))]
    by_cases hn : t.1.Nodup <;> simp [distinctSum, hn]

variable {q : ℕ}

/-- Zero the accumulator with equal parents, then issue the grouped calls'
signed linear combination. No live zero constant is required. -/
def finish (j : Job q) (src : List ℕ → ℕ) (p : ℕ) :=
  combine (step j j.out (-1)) src (mu (ZMod q)) (partitions p)

theorem finish_cost (j : Job q) (src : List ℕ → ℕ) (p : ℕ) :
    (finish j src p).endPos = j.endPos + 6 * ((partitions p).length + 1) ∧
    (finish j src p).charge = j.charge + 17 * ((partitions p).length + 1) := by
  obtain ⟨he, hm⟩ := combine_cost (step j j.out (-1)) src (mu (ZMod q)) (partitions p)
  obtain ⟨hu, hv⟩ := step_cost j j.out (-1)
  rw [finish, he, hm, hu, hv]
  constructor <;> omega

theorem finish_spec (j : Job q) (src : List ℕ → ℕ) (p i : ℕ) (ts : Terms)
    (ht : ∀ t ∈ ts, t.1.length = p) (hj : j.legal) (hi : i ∈ j.inputs)
    (hs : ∀ w ∈ partitions p, src w ∈ held j ∧ mark j i (src w) = branch (ZMod q) ts w) :
    (finish j src p).legal ∧ i ∈ (finish j src p).inputs ∧
      (finish j src p).marked i = (distinctSum ts : ZMod q) := by
  let z := step j j.out (-1)
  have hz : z.marked i = 0 := by
    rw [show z.marked i = _ from (step_out j j.out (-1) i).2]
    change j.marked i + -1 * j.marked i = 0
    ring
  have hold (w : List ℕ) (hw : w ∈ partitions p) :=
    step_old hj (hs w hw).1 j.out (-1) i
  obtain ⟨hl, _, _, hd⟩ := combine_spec z src (mu (ZMod q)) i (partitions p)
    (step_legal hj hj.2 _) (fun w hw => (hold w hw).1)
  refine ⟨hl, ?_, hd.trans ?_⟩
  · rw [finish, combine_inputs]
    exact hi
  · rw [hz, zero_add, ← weighted_sum (ZMod q) p ts ht]
    refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    exact congrArg (mu (ZMod q) w * ·) ((hold w hw).2.2.trans (hs w hw).2)

theorem recover_distinct (s : Shape) (jobs : (q : ℕ) → Job q)
    (src : ℕ → List ℕ → ℕ) (site : ℕ → ℕ) (ts : Terms)
    (ht : ∀ t ∈ ts, t.1.length = s.p) (hz : |distinctSum ts| ≤ s.radius)
    (h : ∀ q ∈ s.screened, (jobs q).legal ∧ site q ∈ (jobs q).inputs ∧
      ∀ w ∈ partitions s.p, src q w ∈ held (jobs q) ∧
        mark (jobs q) (site q) (src q w) = branch (ZMod q) ts w) :
    s.recover (fun q => finish (jobs q) (src q) s.p) site = distinctSum ts := by
  refine s.recover_eq _ site _ hz ?_
  intro q hq
  obtain ⟨hj, hi, hs⟩ := h q hq
  exact finish_spec _ _ _ _ _ ht hj hi hs

end DyadicRank.StoredBit.Mix
