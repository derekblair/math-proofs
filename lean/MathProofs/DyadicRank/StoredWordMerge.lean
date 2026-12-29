import MathProofs.DyadicRank.StoredWordPeel

/-! Repeatedly choose a minimum and consume an entire column.
Fuel is supplied by the row lengths. An empty final head list
uses no column-ID comparisons. -/
noncomputable section
namespace DyadicRank.StoredStream
open Finset
open StoredPivot (active hits)
variable {I : Type} [LinearOrder I] [Fintype I] {n : ℕ}

def merge : ℕ → (I → List (Fin n)) → List (Fin n × Finset I) × ℕ
  | 0, _ => ([],0)
  | k+1, L =>
    let a := pick (heads L)
    match a.1 with
    | none => ([],a.2)
    | some j =>
      let u := peel j L
      let t := merge k u.2.1
      ((j,u.1)::t.1,a.2+u.2.2+t.2)

def packet (R : I → Finset (Fin n)) (j : Fin n) := (j,hits R j)

theorem merge_spec (R : I → Finset (Fin n)) (js : List (Fin n))
    (ho : js.Pairwise (· ≤ ·)) (hd : js.Nodup) (ha : ∀ j ∈ js, j ∈ active R)
    (k : ℕ) (hk : js.length ≤ k) :
    let z := merge k (pending R js)
    z.1 = js.map (packet R) ∧ z.2 ≤ js.length * (2*Fintype.card I*width n) := by
  induction js generalizing k with
  | nil =>
    have he : heads (pending R []) = [] := List.filterMap_eq_nil_iff.mpr (fun _ _ => rfl)
    cases k with
    | zero => exact ⟨rfl,Nat.zero_le _⟩
    | succ k => simp [merge,he,pick]
  | cons j js ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      obtain ⟨hl,ht⟩ := List.pairwise_cons.mp ho
      obtain ⟨hn,hu⟩ := List.nodup_cons.mp hd
      have he := pick_heads R j js (ha j List.mem_cons_self) hl
      obtain ⟨hv,hs,hc⟩ := peel_spec R j js hl hn
      obtain ⟨hx,hy⟩ := ih ht hu (fun i hi => ha i (List.mem_cons_of_mem _ hi))
        k (Nat.le_of_succ_le_succ hk)
      simp only [merge,he,hv,hs,List.map_cons,List.length_cons,Nat.succ_mul]
      refine ⟨congrArg (List.cons (packet R j)) hx,?_⟩
      exact (Nat.add_le_add (Nat.add_le_add (pick_cost (pending R (j::js))) hc) hy).trans_eq (by ring)

end DyadicRank.StoredStream
