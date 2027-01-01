import MathProofs.DyadicRank.StoredPathRoute
import MathProofs.DyadicRank.StoredRootsVector

/-! Thread the root bank through the construction. The reference
list in build_spec is used only to verify this streaming writer. -/
noncomputable section
namespace DyadicRank.StoredPath
open Route (Input)
open StoredTrie (push)
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
variable {n A : ℕ}

structure Cursor where
  bank : Bank
  pos : ℕ
  fee : ℕ

def send (A p : ℕ) (c : Cursor) : Cursor :=
  let z := push A A p c.pos c.bank
  ⟨z.1,z.2.1,c.fee+z.2.2⟩

def dump (A : ℕ) : List ℕ → Cursor → Cursor
  | [], c => c
  | p::ps, c => dump A ps (send A p c)

theorem dump_append (A : ℕ) (ps qs : List ℕ) (c : Cursor) :
    dump A (ps ++ qs) c = dump A qs (dump A ps c) := by
  induction ps generalizing c with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem dump_spec (A : ℕ) (ps : List ℕ) (c : Cursor) :
    let z := dump A ps c
    let u := StoredRoots.emit A ps c.pos c.bank
    z.bank = u.1 ∧ z.fee = c.fee+u.2 := by
  induction ps generalizing c with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨he,hc⟩ := ih (send A p c)
    exact ⟨he,hc.trans (Nat.add_assoc _ _ _)⟩

def stream (A : ℕ) (N : Input n) : ℕ → List (Fin n) → Heap → Cursor → Heap × Cursor
  | 0, _, s, c => (s,c)
  | d+1, vs, s, c =>
    let a := panel A N (left vs) (right vs) s
    let b := panel A N (right vs) (left vs) a.2
    let l := stream A N d (left vs) b.2 (send A b.1 (send A a.1 c))
    stream A N d (right vs) l.1 l.2

theorem stream_eq (A : ℕ) (N : Input n) (d : ℕ) (vs : List (Fin n)) (s : Heap) (c : Cursor) :
    stream A N d vs s c = ((build A N d vs s).2,dump A (build A N d vs s).1 c) := by
  induction d generalizing vs s c with
  | zero => rfl
  | succ d ih => simp only [stream,ih,build,dump,dump_append]

end DyadicRank.StoredPath
