import MathProofs.DyadicRank.StoredArenaZeroFill
import MathProofs.DyadicRank.StoredArenaReady

/-! Supply each bank with its own zero writer. Joining the results
is only a specification of their contents. It is absent from the
initializer, which needs no arena-sized source. -/
noncomputable section
namespace DyadicRank.StoredArena
open Batch (bits lt_two_pow)
open StoredOrder (off)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank)
variable {A : ℕ} {ws : List ℕ}

def zeroBanks (A : ℕ) : List ℕ → List Bank × ℕ
  | [] => ([],0)
  | w::ws =>
    let z := zeroFill A w
    let t := zeroBanks A ws
    (z.bank::t.1,z.cost+t.2)

def blanks (ws : List ℕ) : List Bank := ws.map fun w => Array.replicate w off

theorem zeroBanks_eq (h : ws.sum < 2^A) :
    zeroBanks A ws = (blanks ws,ws.sum*zeroFee A+ws.length*(A+1)) := by
  induction ws with
  | nil => simp [zeroBanks,blanks]
  | cons w ws ih =>
    rw [List.sum_cons] at h
    simp only [zeroBanks,zeroFill_eq (by omega : w < 2^A),ih (by omega),blanks,
      List.map_cons,List.length_cons,List.sum_cons,Nat.add_mul,Nat.succ_mul]
    congr 1
    omega

theorem blanks_sizes (ws : List ℕ) : (blanks ws).map Array.size = ws := by
  simp [blanks,Function.comp_def]

theorem join_blanks (ws : List ℕ) : join (blanks ws) = Array.replicate ws.sum off := by
  induction ws with
  | nil => simp [blanks,join]
  | cons w ws ih =>
    change Array.replicate w off ++ join (blanks ws) = _
    rw [ih,Array.replicate_append_replicate,List.sum_cons]

def freshPrice (n e p b r L B : ℕ) :=
  let H := capacity n e p b r L B
  H*zeroFee (bits H)+8*(bits H+1)

def fresh (n e p b r L B : ℕ) : Banks :=
  let H := capacity n e p b r L B
  let z := zeroBanks (bits H) (lengths n e p b r L B)
  bundle z.1 z.2

theorem fresh_layout (n e p b r L B : ℕ) :
    let z := fresh n e p b r L B
    let ws := lengths n e p b r L B
    z.list = blanks ws ∧ z.list.map Array.size = ws ∧
      join z.list = Array.replicate ws.sum off ∧ z.cost = freshPrice n e p b r L B := by
  let ws := lengths n e p b r L B
  have hs := blanks_sizes ws
  obtain ⟨hl,hc⟩ := bundle_spec (ws.sum*zeroFee (bits ws.sum)+ws.length*(bits ws.sum+1)) hs
  dsimp only [fresh,capacity]
  rw [zeroBanks_eq (ws := ws) (lt_two_pow ws.sum)]
  exact ⟨hl,hl ▸ hs,(congrArg join hl).trans (join_blanks ws),hc⟩

end DyadicRank.StoredArena
