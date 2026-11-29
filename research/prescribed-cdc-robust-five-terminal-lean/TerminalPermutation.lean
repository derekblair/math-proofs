import TerminalMain

namespace TripodTerminal

def sep (a b c d e : Nat) : Bool :=
  a != b && a != c && a != d && a != e && b != c && b != d &&
    b != e && c != d && c != e && d != e

def permSpec : List (Array Nat) :=
  (List.range 5).flatMap fun a =>
    (List.range 5).flatMap fun b =>
      (List.range 5).flatMap fun c =>
        (List.range 5).flatMap fun d =>
          (List.range 5).filterMap fun e =>
            if sep a b c d e then some #[a,b,c,d,e] else none

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem linearization : perms.toList = permSpec := by decide +kernel

theorem permTuple_covered {a b c d e : Nat}
    (ha : a<5) (hb : b<5) (hc : c<5) (hd : d<5) (he : e<5)
    (hs : sep a b c d e = true) : #[a,b,c,d,e] ∈ perms := by
  have h : #[a,b,c,d,e] ∈ permSpec := by
    simp only [permSpec, List.mem_flatMap, List.mem_range]
    exact ⟨a,ha,b,hb,c,hc,d,hd,List.mem_filterMap.mpr ⟨e,List.mem_range.mpr he,by simp [hs]⟩⟩
  have h' : #[a,b,c,d,e] ∈ perms.toList := linearization ▸ h
  simpa using h'

set_option maxRecDepth 16000 in
theorem permCount : perms.size = 120 := by decide +kernel

theorem all_perms_covered (p : Fin 5 → Fin 5)
    (injective : ∀ ⦃i j⦄, p i = p j → i = j) :
    ∃ k < 120, perms[k]! = #[ (p 0).val,(p 1).val,(p 2).val,(p 3).val,(p 4).val] := by
  have neq (i j : Fin 5) (h : i ≠ j) : (p i).val ≠ (p j).val :=
    fun e => h (injective (Fin.eq_of_val_eq e))
  have h := permTuple_covered (p 0).isLt (p 1).isLt (p 2).isLt (p 3).isLt (p 4).isLt
    (by simp [sep, neq 0 1 (by decide), neq 0 2 (by decide), neq 0 3 (by decide),
      neq 0 4 (by decide), neq 1 2 (by decide), neq 1 3 (by decide),
      neq 1 4 (by decide), neq 2 3 (by decide), neq 2 4 (by decide), neq 3 4 (by decide)])
  rcases Array.mem_iff_getElem.mp h with ⟨k,hk,eq⟩
  exact ⟨k, by simpa only [permCount] using hk, by simpa only [getElem!_pos perms k hk] using eq⟩

def injectiveTuple (p : Fin 5 → Fin 5) : Array Nat :=
  #[ (p 0).val,(p 1).val,(p 2).val,(p 3).val,(p 4).val]

theorem all_perms_sound {lines : Array String} {rows : Array Row}
    (read : readRows lines = some rows) (pass : shard lines 0 120 = true)
    (p : Fin 5 → Fin 5) (pinj : ∀ ⦃i j⦄, p i = p j → i = j)
    {x y : Row} (hx : x ∈ rows) (hy : y ∈ rows)
    (hh : let move := mkMove (injectiveTuple p)
          robust x.s (permSig move.pm y.s) = true)
    (hd : disj x.f ((mkMove (injectiveTuple p)).flux y.f) = true) :
    good x.f ((mkMove (injectiveTuple p)).flux y.f) = true := by
  obtain ⟨k,kl,hk⟩ := all_perms_covered p pinj
  have hkp : perms[k]! = injectiveTuple p := hk
  have ha := shard_sound read pass (Nat.zero_le k)
    (by change k < 120; exact kl) hx hy
  rw [hkp] at ha
  exact ha hh hd

theorem join_ten_shards (lines : Array String)
    (pass : ∀ i < 12, shard lines (10*i) (10*(i+1)) = true) :
    shard lines 0 120 = true := by
  cases rd : readRows lines with
  | none =>
    have h := pass 0 (by decide)
    simp [shard, rd] at h
  | some rows =>
    simp only [shard, rd]
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro k hk
    have klt : k < 120 := by simpa using hk
    let i := k/10
    have ilt : i < 12 := by dsimp [i]; omega
    have h := pass i ilt
    simp only [shard, rd] at h
    have hm : k - 10*i ∈ Array.range (min 120 (10*(i+1)) - 10*i) := by
      rw [Array.mem_range]
      dsimp [i] at *
      omega
    have good := Array.all_eq_true_iff_forall_mem.mp h (k-10*i) hm
    rw [show 10*i + (k-10*i) = k by dsimp [i]; omega] at good
    simpa using good

#print axioms join_ten_shards

#print axioms all_perms_sound

#print axioms all_perms_covered

#print axioms linearization
#print axioms permTuple_covered
#print axioms permCount

end TripodTerminal
