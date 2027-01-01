import MathProofs.DyadicRank.StoredBucketTape

/-! Feed the stamp routine directly from packed links. Neither loop
takes a list. The auxiliary count records the subset of stamp reads
made on the bit bank, one head per row and two words per nonzero link. -/
noncomputable section
namespace DyadicRank.StoredWalk.Bucket
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
open StoredBit.Stream (get)
open Stamp (State visit startRow)
variable {n w i t k j : ℕ} {b : Bank}

def follow (w : ℕ) (b : Bank) (x : Fin n) : ℕ → ℕ → State n → State n × ℕ
  | 0, _, s => (s,0)
  | k+1, i, s =>
    if i = 0 then (s,0) else
    let y := get w b (base n (i-1))
    if hy : y < n then
      let r := follow w b x k (get w b (base n (i-1)+1)) (visit x s ⟨y,hy⟩)
      (r.1,r.2+2)
    else (s,1)

theorem follow_spec {ys : List (Fin n)} (h : chain w b t i ys) (hk : t ≤ k)
    (x : Fin n) (s : State n) :
    let r := follow w b x (k+1) i s
    r.1 = ys.foldl (visit x) s ∧ r.2 = 2*ys.length ∧
      r.1.reads = s.reads + 3*ys.length := by
  induction ys generalizing i t k s with
  | nil =>
    change i = 0 at h
    simp [follow,h]
  | cons y ys ih =>
    obtain ⟨hi,ht,hy,hl⟩ := h
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨hr,hc,hm⟩ := ih hl (show i-1 ≤ k by omega) (visit x s y)
      have hv : (visit x s y).reads = s.reads+3 := by unfold visit; split <;> rfl
      rw [hv] at hm
      rw [follow, ite_eq_right hi.ne']
      simp only [hy, dite_eq_left y.isLt, Fin.eta,
        List.foldl_cons, List.length_cons]
      exact ⟨hr,by omega,by omega⟩

def drain (w : ℕ) (a : Port) : ℕ → ℕ → State n → State n × ℕ
  | 0, _, s =>
    ({ s with starts := s.starts.push s.data.size, writes := s.writes+1 },0)
  | k+1, j, s =>
    if hj : j < n then
      let u := follow w a.heap ⟨j,hj⟩ (a.used+1) (get w a.heap j) (startRow s)
      let r := drain w a k (j+1) u.1
      (r.1,r.2+u.2+1)
    else (s,0)

theorem drain_spec {a : Port} {v : File.Heads n} (h : models w a.heap a.used v)
    (xs : List (Fin n)) (hxs : ∀ i (hi : i < xs.length), xs[i].val = j+i) (s : State n) :
    let r := drain w a xs.length j s
    r.1 = File.consume v xs s ∧ 3*r.2 + 2*s.reads = 2*r.1.reads + xs.length := by
  induction xs generalizing j s with
  | nil => simp [drain,File.consume]
  | cons x xs ih =>
    have hx : x.val = j := hxs 0 (by simp)
    subst j
    have ht : ∀ i (hi : i < xs.length), xs[i].val = x.val+1+i := by
      intro i hi
      have hp := hxs (i+1) (by simpa using hi)
      simp only [List.getElem_cons_succ] at hp
      omega
    let u := follow w a.heap x (a.used+1) (get w a.heap x.val) (startRow s)
    obtain ⟨hu,hc,hm⟩ := follow_spec (h x) le_rfl x (startRow s)
    obtain ⟨hr,hl⟩ := ih ht u.1
    simp only [List.length_cons, drain, dite_eq_left x.isLt, Fin.eta, File.consume]
    refine ⟨hr.trans (congrArg (File.consume v xs) hu), ?_⟩
    dsimp only [u, startRow] at hl hm hc ⊢
    omega

def compact (n w : ℕ) (a : Port) :=
  drain w a n 0 (⟨Vector.replicate n 0, #[], #[], 0, n⟩ : State n)

theorem compact_spec {a : Port} {v : File.Heads n} (h : models w a.heap a.used v) :
    let r := compact n w a
    r.1 = File.squeeze v ∧ 3*r.2 = 2*r.1.reads + n := by
  have hp := drain_spec h (List.finRange n) (j := 0) (by intro i hi; simp)
    ⟨Vector.replicate n 0, #[], #[], 0, n⟩
  simpa only [compact, File.squeeze, List.length_finRange, Nat.mul_zero, Nat.add_zero] using hp

end DyadicRank.StoredWalk.Bucket
