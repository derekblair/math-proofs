import MathProofs.DyadicRank.StoredWalkStamp
import MathProofs.DyadicRank.StoredWalkTraffic

/-! Use one vector of stamps for the entire graph. Charge one head
read per source and one write per boundary, including the terminal
boundary when the host is empty. -/
namespace DyadicRank.StoredWalk.Stamp
variable {n : Nat}

def startRow (s : State n) : State n :=
  { s with starts := s.starts.push s.data.size, reads := s.reads + 1, writes := s.writes + 1 }

def pack (N : Graph n) : List (Fin n) → State n → State n
  | [], s => { s with starts := s.starts.push s.data.size, writes := s.writes + 1 }
  | x :: xs, s => pack N xs (sweep x (startRow s) (N x))

def offsets (N : Graph n) : List (Fin n) → Nat → List Nat
  | [], d => [d]
  | x :: xs, d => d :: offsets N xs (d + (row N x).length)

theorem pack_spec (N : Graph n) (xs : List (Fin n)) (s : State n)
    (hn : xs.Nodup) (hf : ∀ x ∈ xs, fresh s x) :
    let t := pack N xs s
    t.data.toList = s.data.toList ++ xs.flatMap (fun x => (row N x).reverse) ∧
      t.starts.toList = s.starts.toList ++ offsets N xs s.data.size ∧
      t.reads = s.reads + xs.length + 3 * totalOn xs (fun x => (N x).length) ∧
      t.writes = s.writes + xs.length + 1 + 2 * totalOn xs (fun x => (row N x).length) := by
  induction xs generalizing s with
  | nil => simp [pack, offsets, totalOn]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    let u := sweep x (startRow s) (N x)
    have hu : ∀ z ∈ xs, fresh u z := by
      intro z hz
      exact preserve x z (startRow s) (N x) (fun e => hx (e.symm ▸ hz))
        (hf z (List.mem_cons_of_mem x hz))
    obtain ⟨hd, hb, hr, hw⟩ := sweep_spec x (startRow s) (N x) (hf x List.mem_cons_self)
    have hs : u.data.size = s.data.size + (row N x).length := by
      simpa [startRow, row, u] using congrArg List.length hd
    obtain ⟨hd', hb', hr', hw'⟩ := ih u ht hu
    change (pack N xs u).data.toList = _ ∧ (pack N xs u).starts.toList = _ ∧
      (pack N xs u).reads = _ ∧ (pack N xs u).writes = _
    rw [hd', hb', hr', hw', hs]
    dsimp only [u]
    rw [hd, hb, hr, hw]
    simp [offsets, startRow, row, totalOn] <;> omega

def compact (N : Graph n) :=
  pack N (List.finRange n) ⟨Vector.replicate n 0, #[], #[], 0, n⟩

theorem compact_spec (N : Graph n) :
    (compact N).data.toList = (List.finRange n).flatMap (fun x => (row N x).reverse) ∧
    (compact N).starts.toList = offsets N (List.finRange n) 0 ∧
    (compact N).reads = n + 3 * raw N ∧
    (compact N).writes = 2 * n + 1 + 2 * arcs N := by
  have h := pack_spec N (List.finRange n) ⟨Vector.replicate n 0, #[], #[], 0, n⟩
    (List.nodup_finRange n) (by intro x _ y; simp)
  simpa [compact, raw, arcs, Nat.two_mul] using h

theorem fits (N : Graph n) : (compact N).data.size = arcs N ∧ (compact N).data.size ≤ raw N := by
  have h : (compact N).data.size = arcs N := by
    simpa [List.length_flatMap, arcs, totalOn] using congrArg List.length (compact_spec N).1
  exact ⟨h, Nat.le_trans (Nat.le_of_eq h) (arcs_le N)⟩

/-- Prefix costs for reading the permutation and installing the linked
occurrences, actual compaction counts, then the three reads per arc. -/
theorem setup_eq (N : Graph n) :
    (n + raw N + (compact N).reads) + (3*n + 3*raw N + (compact N).writes) +
      3*(compact N).data.size = setup N := by
  obtain ⟨_, _, hr, hw⟩ := compact_spec N
  rw [hr, hw, (fits N).1, setup]
  omega

end DyadicRank.StoredWalk.Stamp
