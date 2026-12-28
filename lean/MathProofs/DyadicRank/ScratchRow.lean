import MathProofs.DyadicRank.ScratchBuffer
import MathProofs.DyadicRank.ScratchSurvey

/-! One node slot per accepted walk and one endpoint slot on first
touch. Head pointers always use the live cursor, including at zero. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Scratch
open Arena (Word)
open Cache.Slots.Deferred (cursorWidth advance)
open Linked (Heads Node Nodes Bin lookup cell node)
open Packed (headWidth)
variable {n : ℕ}

structure Store (n : ℕ) where
  nodes : Nodes n
  live : Array (Fin n)

def Sized (s : Store n) (b : Word (headWidth n)) : Prop :=
  s.nodes.size = b.val ∧ s.live.size = (clip n b).val

structure Row (n : ℕ) where
  heads : Heads n
  nodes : Buffer (Node n) (headWidth n)
  live : Buffer (Fin n) (cursorWidth n)
  visits : ℕ

def beginRow (s : Store n) (h : Heads n) : Row n :=
  ⟨h,reset _ s.nodes,reset _ s.live,0⟩

def retain (r : Row n) : Store n := ⟨r.nodes.data,r.live.data⟩

def link (a y : Fin n) (r : Row n) : Row n :=
  let v := lookup r.heads y
  let d := advance (cursorWidth n) v.1 1
  ⟨r.heads.setIfInBounds y.val (cell n d.1.val r.nodes.pos.val),
    put r.nodes (node a v.2),if v.1 = 0 then put r.live y else r.live,r.visits⟩

def visit (x : Fin n) (t : Key n) (r : Row n) : Row n :=
  let s := {r with visits := r.visits+1}
  if t.1 ≠ x ∧ t.1 ≠ t.2 then link t.1 t.2 s else s

structure Models (r : Row n) (u : Bin n) (b : Word (headWidth n)) : Prop where
  heads : r.heads = u.heads
  nodes : Tracks r.nodes u.nodes b
  live : Tracks r.live u.live (clip n b)
  visits : r.visits = u.visits

variable {r : Row n} {u : Bin n} {b : Word (headWidth n)}

theorem begin_models {s : Store n} (hs : Sized s b) (h : Heads n) :
    Models (beginRow s h) (Linked.start n h) b :=
  ⟨rfl,reset_tracks hs.1,reset_tracks hs.2,rfl⟩

theorem Models.sized (h : Models r u b) : Sized (retain r) b :=
  ⟨h.nodes.size,h.live.size⟩

theorem Models.link (h : Models r u b) (a y : Fin n)
    (hn : (Linked.insertNode a y u).nodes.size ≤ b.val)
    (ht : (Linked.insertNode a y u).live.size ≤ (clip n b).val) :
    Models (Scratch.link a y r) (Linked.insertNode a y u) b := by
  refine ⟨?_,?_,?_,h.visits⟩
  · simp only [Scratch.link,Linked.insertNode,h.heads,h.nodes.cursor]
  · simp only [Scratch.link,Linked.insertNode,h.heads]
    exact h.nodes.put _ hn
  · by_cases he : (lookup u.heads y).1 = 0
    · simp only [Scratch.link,Linked.insertNode,h.heads,ite_eq_left he] at ht ⊢
      exact h.live.put _ ht
    · simp only [Scratch.link,Linked.insertNode,h.heads,ite_eq_right he]
      exact h.live

theorem Models.visit (h : Models r u b) (x : Fin n) (t : Key n)
    (hn : (Linked.visit x t u).nodes.size ≤ b.val)
    (ht : (Linked.visit x t u).live.size ≤ (clip n b).val) :
    Models (Scratch.visit x t r) (Linked.visit x t u) b := by
  have hs : Models {r with visits := r.visits+1} {u with visits := u.visits+1} b :=
    ⟨h.heads,h.nodes,h.live,congrArg Nat.succ h.visits⟩
  by_cases he : t.1 ≠ x ∧ t.1 ≠ t.2
  · simp only [Scratch.visit,Linked.visit,ite_eq_left he] at hn ht ⊢
    exact hs.link _ _ hn ht
  · simp only [Scratch.visit,Linked.visit,ite_eq_right he]
    exact hs

end DyadicRank.Sieve.Pinned.Discovery.Scratch
