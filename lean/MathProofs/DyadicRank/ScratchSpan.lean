import MathProofs.DyadicRank.GrowthRead

/-! Count a source's two-step walks without visiting the second-hop
keys. Subtract the two ends of each middle vertex's interval and
add the result to a word of the same width. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word narrow narrow_ok)
open Cache.Slots.Deferred (advance advance_spec)
open Packed (headWidth)
open Neighbor (Index bounds read)
open Route (Input)
variable {n p D : ℕ}

def distance (lo hi : Word D) : Word D :=
  narrow D (Bits.adc D hi.val (2^D-1-lo.val) 1).1

theorem distance_spec (lo hi : Word D) (k : ℕ) (he : hi.val = lo.val+k) :
    (distance lo hi).val = k := by
  have hl := lo.isLt
  have hh := hi.isLt
  have ha : hi.val+(2^D-1-lo.val)+1 = k+2^D := by omega
  have hw : narrow D (k+2^D) = narrow D k := Fin.ext (Nat.add_mod_right _ _)
  simp only [distance,Bits.adc_spec D hi.val (2^D-1-lo.val) 1 hh (by omega) (by decide),ha,hw]
  exact narrow_ok _ _ (by omega)

def addSpan (a : Index n) (y : Fin n) (u : Word (headWidth n)) :=
  let v := bounds a.dir y
  (advance (headWidth n) u.val (distance v.1 v.2).val).1

def volume (a : Index n) (x : Fin n) :=
  read a x (addSpan a) (narrow (headWidth n) 0)

/-- The list order here is the specification of the padded reader. -/
def neighbors (N : Input n) := keys (prepare (Forward.mirror N)).1

def padded (N : Input n) (p : ℕ) := Growth.view (Growth.source N p)

theorem read_spec (N : Input n) (hp : p ≠ 0) (x : Fin n) {S : Type}
    (f : Fin n → S → S) (s : S) :
    read (padded N p) x f s = (neighbors N x).foldr f s :=
  (Growth.read_eq N hp x f s).trans
    (Neighbor.read_spec (Forward.source_spec N hp).1 x f s)

theorem span_spec (N : Input n) (hp : p ≠ 0) (y : Fin n) :
    let v := bounds (padded N p).dir y
    (distance v.1 v.2).val = (neighbors N y).length := by
  have hd : (padded N p).dir = (Forward.source N p).1.dir := (Growth.source_spec N p).dir
  have hs := (Forward.source_spec N hp).1.rows y
  unfold Neighbor.Ready at hs
  apply distance_spec
  rw [hd,hs.stop,neighbors,Neighbor.keys_keep,List.length_reverse]

private theorem sum_spans (N : Input n) (hp : p ≠ 0) (xs : List (Fin n))
    (hf : (expand (neighbors N) xs).length < 2^headWidth n) :
    (xs.foldr (addSpan (padded N p)) (narrow _ 0)).val = (expand (neighbors N) xs).length := by
  induction xs with
  | nil => exact narrow_ok _ 0 (by positivity)
  | cons y ys ih =>
    have he : (expand (neighbors N) (y::ys)).length =
        (neighbors N y).length + (expand (neighbors N) ys).length := by
      simp only [expand,List.flatMap_cons,List.length_append,List.length_map]
    rw [he] at hf ⊢
    have ht := ih ((Nat.le_add_left _ _).trans_lt hf)
    rw [List.foldr_cons,addSpan]
    have hu := span_spec N hp y
    simp only [ht,hu]
    rw [add_comm (neighbors N y).length] at hf ⊢
    exact (advance_spec hf).2

def demand (N : Input n) (x : Fin n) := (events (prepare (Forward.mirror N)).1 x).length

theorem volume_spec (N : Input n) (hp : p ≠ 0) (x : Fin n) :
    (volume (padded N p) x).val = demand N x := by
  rw [volume,read_spec N hp]
  exact sum_spans N hp _ (Linked.pairs_fit (events_spec (Forward.mirror N) x).1)

end DyadicRank.Sieve.Pinned.Discovery.Scratch
