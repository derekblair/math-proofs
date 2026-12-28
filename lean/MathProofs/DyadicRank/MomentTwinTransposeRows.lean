import MathProofs.DyadicRank.MomentTwinTransposeKey

/-! Process the tail before the head, building every incoming list
in the supplied source order. Deduplication is local to one source. -/
namespace DyadicRank.MomentTwin
open Finset Route Sieve.Pinned
variable {n : ℕ}

def scatterRows (b : Panel n) : List (Fin n) → Columns n × ℕ
  | [] => (.nil,0)
  | x::xs =>
    let a := scatterRows b xs
    let u := scatter x a.1 (Discovery.keys b x)
    (u.1,a.2+u.2+((fetch b x).2+height n+2))

theorem scatterRows_read (B : Input n) (xs : List (Fin n)) (y : Fin n) :
    column (scatterRows (Discovery.prepare B).1 xs).1 y =
      xs.filter (fun x => decide (y ∈ B x)) := by
  induction xs with
  | nil => simp [scatterRows,column]
  | cons x xs ih =>
    have hs := scatter_read x (scatterRows (Discovery.prepare B).1 xs).1
      (Discovery.keys_spec B x).1 y
    simp only [scatterRows,hs,Discovery.mem_keys,ih,List.filter_cons,decide_eq_true_eq]

def scatterRowRate (h : ℕ) := (h+1)+h+2

theorem scatterRows_cost (B : Input n) {xs : List (Fin n)} (hx : xs.Nodup) :
    (scatterRows (Discovery.prepare B).1 xs).2 =
      (∑ x ∈ xs.toFinset, (B x).toFinset.card)*scatterRate (height n) +
        xs.length*scatterRowRate (height n) := by
  induction xs with
  | nil => simp [scatterRows]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hx
    have hne : x ∉ xs.toFinset := fun h => hn (List.mem_toFinset.mp h)
    simp only [scatterRows,ih ht,scatter_cost,Discovery.keys_length,fetch_cost,
      List.toFinset_cons,sum_insert hne,List.length_cons,scatterRowRate]
    ring

end DyadicRank.MomentTwin
