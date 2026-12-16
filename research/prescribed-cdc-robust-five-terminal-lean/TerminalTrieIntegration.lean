import TerminalTrie
import TerminalPermutation

namespace TripodTerminal
theorem trie_all_perms_sound {lines : Array String} {rows : Array Row}
    (read : readRows lines = some rows) (pass : trieShard lines 0 120 = true)
    (p : Fin 5 → Fin 5) (pinj : ∀ ⦃i j⦄, p i = p j → i = j)
    {x y : Row} (hx : x ∈ rows) (hy : y ∈ rows)
    (hh : let move := mkMove (injectiveTuple p)
          robust x.s (permSig move.pm y.s) = true)
    (hd : disj x.f ((mkMove (injectiveTuple p)).flux y.f) = true) :
    good x.f ((mkMove (injectiveTuple p)).flux y.f) = true := by
  obtain ⟨k,kl,hk⟩ := all_perms_covered p pinj
  have hkp : perms[k]! = injectiveTuple p := hk
  have ha := trie_shard_sound read pass (Nat.zero_le k)
    (by change k < 120; exact kl) hx hy
  rw [hkp] at ha
  exact ha hh hd

theorem trie_join_ten_shards (lines : Array String)
    (pass : ∀ i < 12, trieShard lines (10*i) (10*(i+1)) = true) :
    trieShard lines 0 120 = true := by
  cases rd : readRows lines with
  | none =>
    have h := pass 0 (by decide)
    simp [trieShard, rd] at h
  | some rows =>
    simp only [trieShard, rd]
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro k hk
    have klt : k < 120 := by simpa using hk
    let i := k/10
    have ilt : i < 12 := by dsimp [i]; omega
    have h := pass i ilt
    simp only [trieShard, rd] at h
    have hm : k - 10*i ∈ Array.range (min 120 (10*(i+1)) - 10*i) := by
      rw [Array.mem_range]
      dsimp [i] at *
      omega
    have good := Array.all_eq_true_iff_forall_mem.mp h (k-10*i) hm
    rw [show 10*i + (k-10*i) = k by dsimp [i]; omega] at good
    simpa using good

#print axioms join_ten_shards


theorem trie_exists_rows {lines : Array String} {start stop : Nat}
    (pass : trieShard lines start stop = true) :
    ∃ r, readRows lines = some r := by
  cases h : readRows lines with
  | none => simp [trieShard, h] at pass
  | some r => exact ⟨r,rfl⟩

#print axioms trie_exists_rows
#print axioms trie_all_perms_sound
#print axioms trie_join_ten_shards
end TripodTerminal
