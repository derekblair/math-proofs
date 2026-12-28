import MathProofs.DyadicRank.StoredCoverDirect
import MathProofs.DyadicRank.StoredCoverIndirect

/-! One representative probe selects the role count. Both
branches use exactly the list already present in the bucket. -/
namespace DyadicRank.StoredCover
open Tape.Formula Tape.Ram
open Route (Input Panel)
open MomentTwin (Maps probe probe_iff)
open StoredJet (Site)
open StoredQuot (Expr extend piece piece_spec)
open Sieve.Pinned (coefficient)
open Sieve.Pinned.Discovery (prepare)
variable {n p : ℕ} {N : Input n} {C : Maps n} {R : Type} [CommRing R]

def choose (b : Panel n) (C : Maps n) (p : ℕ) (i j : Fin n) (l : List (Fin n)) : Expr n p :=
  if Route.member (Route.row b i) j then direct C p i j l
  else piece (.inr (false,i)) (.inr (true,j)) l

theorem choice_value (h : C.Valid (loops N)) (v : Site n p → R) (i j : Fin n)
    {l : List (Fin n)} (hl : l.Nodup) (he : l.toFinset = common (loops N) i j) :
    value (extend C v) (choose (prepare (loops N)).1 C p i j l) = cell N C v i j := by
  have ht : Route.member (Route.row (prepare (loops N)).1 i) j = true ↔ j ∈ loops N i :=
    probe_iff _ _ _
  rw [choose]
  split
  next hd =>
    let P := C.plan (loops N)
    have hs : P.Sound N := MomentTwin.Maps.sound (N := N) (D := fun _ => true) h
    obtain ⟨hx,hy⟩ := inside h (ht.mp hd)
    have ha (a : Fin n) : a ∈ common (loops N) i j ↔ P.arc i a = true ∧ P.arc a j = true := by
      rw [mem_common]
      exact and_congr (probe_iff _ _ _).symm (probe_iff _ _ _).symm
    exact (direct_value P C v i j hl he rfl rfl hx hy ha).trans (dense hs C v i j rfl rfl)
  next hd => exact indirect_value h (fun e => hd (ht.mpr e)) v hl he

def factor (p : ℕ) := coefficient p + coefficient (p+2)

theorem choice_spec (b : Panel n) (C : Maps n) (p : ℕ) (i j : Fin n) (l : List (Fin n))
    (hd : l.Nodup) :
    SimpleFormula (choose b C p i j l) ∧ (choose b C p i j l).size+1 ≤ (l.length+1)*factor p := by
  rw [choose]
  split
  · obtain ⟨hs,he⟩ := direct_spec C p i j l hd
    exact ⟨hs,he.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩
  · obtain ⟨hs,he⟩ := piece_spec (p := p) (.inr (false,i)) (.inr (true,j)) l hd
    exact ⟨hs,he.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))⟩

end DyadicRank.StoredCover
