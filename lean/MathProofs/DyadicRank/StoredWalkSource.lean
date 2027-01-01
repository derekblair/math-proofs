import MathProofs.DyadicRank.StoredWalkBlocks

/-! Pick a source without examining any field values. The directory can
have repeated keys, even when its input words are distinct. Any hit
on the decoded blocks has the required value. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

def source (t : Table p) (a : List Nat) :=
  (t.entries.lookup (decode p a)).getD 1

theorem lookup_hit (k : Blocks p) (xs : List (Blocks p × Nat))
    (hk : k ∈ xs.map Prod.fst) : (k, (xs.lookup k).getD 1) ∈ xs := by
  induction xs with
  | nil => cases hk
  | cons x xs ih =>
    obtain ⟨b, j⟩ := x
    by_cases h : k = b
    · subst b
      simp
    · have ht := ih (by simpa [h] using hk)
      exact List.mem_cons_of_mem _ (by simpa [List.lookup_cons, show (k == b) = false by simp [h]] using ht)

/-- One address for all moduli, weights and marks, including the zero
input slot when the walk sum is empty. -/
theorem source_spec (q : Int) (N : Graph n) (ws : List (List Nat)) {a : List Nat}
    (ha : a ∈ ws) (w : Site p n → Int) (i : Site p n) :
    let t := compile p N ws
    live (base p n) t.code (source t a) ∧
      (read (modular q) (fun x => reduce q (load (Jet.mark w i) x))
        (base p n) t.code (source t a)).2 =
          Jet.pinned w i (words N (decode p a)) % q := by
  have hk : decode p a ∈ (compile p N ws).entries.map Prod.fst := by
    rw [compile, directory]
    exact List.mem_map_of_mem ha
  exact marked_source q N (ws.map (decode p)) w i _ (lookup_hit _ _ hk) (decode_nodup p a)

end DyadicRank.StoredWalk
