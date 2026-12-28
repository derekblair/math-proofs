import MathProofs.DyadicRank.MomentWireCode

/-! Fixed counts are supplied by the layout. Even an arbitrary
initial bit pattern decodes to exactly the requested number of records. -/
noncomputable section
namespace DyadicRank.MomentWire
variable {α : Type} (c : Code α)

def stream : List α → Cells
  | [] => []
  | x :: xs => c.emit x ++ stream xs

def pull : ℕ → Cells → List α × Cells
  | 0, s => ([],s)
  | m+1, s =>
    let t := c.read s
    let u := pull m t.2
    (t.1 :: u.1,u.2)

theorem stream_size (xs : List α) : (stream c xs).length = xs.length*c.width := by
  induction xs with
  | nil => simp [stream]
  | cons x xs ih =>
    rw [stream,List.length_append,c.size,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem pull_count (m : ℕ) (s : Cells) : (pull c m s).1.length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => exact congrArg Nat.succ (ih (c.read s).2)

theorem pull_stream (xs : List α) (s : Cells) :
    pull c xs.length (stream c xs ++ s) = (xs,s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons,stream,List.append_assoc,pull,c.round,ih]

def dump (a : Array α) := stream c a.toList
def load (m : ℕ) (s : Cells) := ((pull c m s).1.toArray,(pull c m s).2)

theorem dump_size (a : Array α) : (dump c a).length = a.size*c.width := by
  rw [dump,stream_size,Array.length_toList]

theorem load_count (m : ℕ) (s : Cells) : (load c m s).1.size = m := by
  simp [load,pull_count]

theorem load_dump (a : Array α) (s : Cells) : load c a.size (dump c a ++ s) = (a,s) := by
  have h := pull_stream c a.toList s
  rw [Array.length_toList] at h
  simp [load,dump,h]

end DyadicRank.MomentWire
