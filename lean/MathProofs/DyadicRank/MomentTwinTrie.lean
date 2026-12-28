import MathProofs.DyadicRank.MomentTwinCode

/-! Variable-length keys. Both the empty key and all internal
nodes have a label slot. Count each node visited or constructed. -/
namespace DyadicRank.MomentTwin

inductive Dict (n : ℕ) where
  | empty
  | fork (tag : Option (Fin n)) (low high : Dict n)

namespace Dict
variable {n : ℕ}

def tag : Dict n → Option (Fin n)
  | empty => none
  | fork v _ _ => v

def low : Dict n → Dict n
  | empty => empty
  | fork _ l _ => l

def high : Dict n → Dict n
  | empty => empty
  | fork _ _ r => r

def lookup : List Bool → Dict n → Option (Fin n) × ℕ
  | [], t => (t.tag,1)
  | b::s, t =>
    let r := lookup s (if b then t.high else t.low)
    (r.1,r.2+1)

def label (x : Fin n) : List Bool → Dict n → Dict n × ℕ
  | [], t => (fork (some x) t.low t.high,1)
  | b::s, t =>
    let r := label x s (if b then t.high else t.low)
    (if b then fork t.tag t.low r.1 else fork t.tag r.1 t.high,r.2+1)

theorem costs (x : Fin n) (s : List Bool) (t : Dict n) :
    (lookup s t).2 = s.length+1 ∧ (label x s t).2 = s.length+1 := by
  induction s generalizing t with
  | nil => exact ⟨rfl,rfl⟩
  | cons b s ih =>
    obtain ⟨hl,hr⟩ := ih (if b then t.high else t.low)
    exact ⟨congrArg Nat.succ hl,congrArg Nat.succ hr⟩

theorem lookup_label (x : Fin n) (s u : List Bool) (t : Dict n) :
    (lookup u (label x s t).1).1 = if u = s then some x else (lookup u t).1 := by
  induction s generalizing t u with
  | nil =>
    cases u with
    | nil => simp [label,lookup,tag]
    | cons b u => cases b <;> simp [label,lookup,low,high]
  | cons b s ih =>
    cases u with
    | nil => cases b <;> simp [label,lookup,tag]
    | cons c u =>
      cases b <;> cases c <;> simp [label,lookup,low,high,ih]

end Dict
end DyadicRank.MomentTwin
