import MathProofs.DyadicRank.LinkedRow

/-! The largest source cannot use more nodes than there are distinct
arcs in the entire input. This bound applies to the temporary links,
including images whose endpoints will fail the selection test. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Linked
open Packed Finset
open Cache.Slots.Deferred (cursorWidth)
open Route (Input)
variable {n : ℕ}

def arcs (N : Input n) := ∑ x, (keys (prepare N).1 x).length

theorem arcs_le (N : Input n) : arcs N ≤ rawCount N := keys_bound N

theorem row_bound (N : Input n) (x : Fin n) :
    (events (prepare N).1 x).length ≤ min (arcs N) (walks N) := by
  apply le_min
  · rw [events,expand_length _ _ (keys_spec N x).1,arcs]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  · rw [← events_total]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x)

def scratchBits (n m t : ℕ) :=
  n*(3*cursorWidth n) + m*(3*cursorWidth n) + t*cursorWidth n

def scratchLimit (N : Input n) :=
  4*cursorWidth n*n + 3*cursorWidth n*min (rawCount N) (walks N)

structure Fits (r : Bin n) : Prop where
  heads : r.heads.size = n
  endpoints : r.live.size ≤ n
  cells : r.nodes.size < 2^headWidth n
  fields : ∀ y : Fin n, (lookup r.heads y).1 < 2^cursorWidth n ∧
    (lookup r.heads y).2 < 2^headWidth n
  pointers : ∀ i < r.nodes.size, ∀ v, r.nodes[i]? = some v → v.2 < 2^headWidth n

/-- Any suffix already processed by the right fold is duplicate-free.
The same width proof works before the last push. -/
theorem fold_fits (x : Fin n) (ts : List (Key n)) (hd : ts.Nodup)
    {h : Heads} (hh : Blank n h) : Fits (ts.foldr (visit x) (start n h)) := by
  let r := ts.foldr (visit x) (start n h)
  obtain ⟨hr,_,he⟩ := fold_spec x ts hh
  have hs : ts.length ≤ n*n := by
    rw [← List.toFinset_card_of_nodup hd]
    simpa only [Key,Fintype.card_prod,Fintype.card_fin] using card_le_univ ts.toFinset
  have hm : r.nodes.size < 2^headWidth n := by
    refine he.trans_lt (((accepted_le x ts).trans hs).trans_lt ?_)
    rw [headWidth,mul_comm 2,pow_mul]
    simpa only [pow_two] using Nat.pow_lt_pow_left (vertex_fit n) (by decide : 2 ≠ 0)
  refine ⟨hr.width,hr.live_size.trans_le (ids_le (group_indexed x ts).1.1),hm,?_,?_⟩
  · intro y
    rw [hr.count]
    exact ⟨(ids_le (group_nodup x ts hd y)).trans_lt (vertex_fit n),
      (hr.links y).bound.trans_lt hm⟩
  · intro i hi v hv
    exact (hr.back i v hv).trans_lt (hi.trans hm)

theorem gather_space (N : Input n) (x : Fin n) {h : Heads} (hh : Blank n h) :
    let r := gather (prepare N).1 x h
    Fits r ∧ r.nodes.size ≤ min (arcs N) (walks N) ∧
      scratchBits n r.nodes.size r.live.size ≤ scratchLimit N := by
  let r := gather (prepare N).1 x h
  have hf : Fits r := by
    rw [show r = (events (prepare N).1 x).foldr (visit x) (start n h) from
      fold_sources x (keys (prepare N).1) (keys (prepare N).1 x) (start n h)]
    exact fold_fits x _ (events_spec N x).1 hh
  have he := (gather_spec (prepare N).1 x hh).2.2
  have hm : r.nodes.size ≤ min (arcs N) (walks N) :=
    he.trans_le ((accepted_le x _).trans (row_bound N x))
  refine ⟨hf,hm,?_⟩
  calc
    scratchBits n r.nodes.size r.live.size ≤
        scratchBits n (min (rawCount N) (walks N)) n :=
      Nat.add_le_add (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (hm.trans (min_le_min (arcs_le N) le_rfl))) _)
        (Nat.mul_le_mul_right _ hf.endpoints)
    _ = scratchLimit N := by unfold scratchBits scratchLimit; ring

end DyadicRank.Sieve.Pinned.Discovery.Linked
