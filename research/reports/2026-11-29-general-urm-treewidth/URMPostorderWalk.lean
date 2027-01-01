import URMPostorderCarry

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

open URMTreewidth Finset
variable {p t : ℕ}

/-- The choice of join order does not need slot assignments or a graph. -/
def height {V : Type} : NiceTD V → ℕ
  | .leaf => 0
  | .introV _ c | .forgetV _ c | .introE _ _ c => height c
  | .join l r =>
    let i := height l
    let j := height r
    if i = j then i + 1 else max i j

theorem plan_height {V : Type} [DecidableEq V] (td : NiceTD V) (f : V → Fin (t+1)) :
    (plan td f).rank = height td := by
  induction td generalizing f <;> simp only [plan,height, *]

theorem height_log {V : Type} (td : NiceTD V) : height td ≤ Nat.log 2 td.nodeCount := by
  apply Nat.le_log_of_pow_le (by decide)
  induction td with
  | leaf => exact le_rfl
  | introV v c ih | forgetV v c ih | introE u v c ih =>
    exact ih.trans (Nat.le_succ _)
  | join l r hl hr =>
    simp only [height,NiceTD.nodeCount]
    split
    next eq => rw [pow_succ,eq]; rw [eq] at hl; omega
    next =>
      rcases le_total (height l) (height r) with h|h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega

/-- Walk down the tree in reverse execution order. For a join,
start with the smaller rank and save the same slot file for its sibling.
Ties start on the right, so the left result is generated first in postorder. -/
def walk : NiceTD (BitVec p) → Slots p t → Tape p t → Tape p t
  | .leaf,_,xs => .fixed (.inl 0) :: xs
  | .introV v c,r,xs =>
    walk c (clear r v) (.fixed (.inr (.inl (index r v))) :: xs)
  | .forgetV v c,r,xs =>
    walk c (place r v) (.fixed (.inr (.inr (.inl (gap r)))) :: xs)
  | .introE u v c,r,xs =>
    walk c r (.edge (index r u) (index r v) s(u,v) :: xs)
  | .join l r,s,xs =>
    if height r ≤ height l then
      walk l s (walk r s (.fixed (.inr (.inr (.inr (.inr false)))) :: xs))
    else walk r s (walk l s (.fixed (.inr (.inr (.inr (.inr true)))) :: xs))

theorem walk_eq {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    {f : BitVec p → Fin (t+1)} {r : Slots p t}
    (h : td.SubtreeValid G t) (inv : Holds r td.bag f)
    (xs : Tape p t) : walk td r xs = (plan td f).emit xs := by
  induction td generalizing r f xs with
  | leaf => rfl
  | introV v c ih =>
    have fresh : v ∉ c.bag := fun m => h.1 (NiceTD.bag_subset_allVerts c m)
    rw [walk,inv.index_eq (mem_insert_self _ _),ih h.2.2 (inv.clear fresh)]
    rfl
  | forgetV v c ih =>
    have child := inv.place h.1 (NiceTD.bag_card_le h.2)
    rw [walk,ih h.2 child,plan,inv.gap_eq]
    simp only [NiceTD.bag,restore,ite_true]
  | introE u v c ih =>
    rw [walk,inv.index_eq h.2.1,inv.index_eq h.2.2.1,ih h.2.2.2.2 inv]
    rfl
  | join l q hl hq =>
    have left : Holds r l.bag f := inv
    have right : Holds r q.bag f := h.1 ▸ left
    simp only [walk,plan,plan_height,hl h.2.2.2.1 left,hq h.2.2.2.2 right]

theorem walk_start {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) : walk td (blank p t) [] = sockets t td := by
  apply walk_eq h.1
  simp [Holds,h.2.1,blank]

namespace Pending

abbrev Jobs (p t : ℕ) := List (NiceTD (BitVec p) × Slots p t)
abbrev State (p t : ℕ) := Jobs p t × Tape p t

/-- One node per transition. Only a fork can increase the number of jobs. -/
def step : State p t → State p t
  | ([],xs) => ([],xs)
  | ((.leaf,_)::js,xs) => (js,.fixed (.inl 0) :: xs)
  | ((.introV v c,r)::js,xs) =>
    ((c,clear r v)::js,.fixed (.inr (.inl (index r v))) :: xs)
  | ((.forgetV v c,r)::js,xs) =>
    ((c,place r v)::js,.fixed (.inr (.inr (.inl (gap r)))) :: xs)
  | ((.introE u v c,r)::js,xs) =>
    ((c,r)::js,.edge (index r u) (index r v) s(u,v) :: xs)
  | ((.join l r,s)::js,xs) =>
    if height r ≤ height l then
      ((r,s)::(l,s)::js,.fixed (.inr (.inr (.inr (.inr false)))) :: xs)
    else ((l,s)::(r,s)::js,.fixed (.inr (.inr (.inr (.inr true)))) :: xs)

def pump : ℕ → State p t → State p t
  | 0,u => u
  | n+1,u => pump n (step u)

theorem pump_add (n m : ℕ) (u : State p t) :
    pump (n+m) u = pump m (pump n u) := by
  induction n generalizing u with
  | zero => simp only [Nat.zero_add,pump]
  | succ n ih => rw [Nat.succ_add,pump,ih,pump]

theorem pump_walk (td : NiceTD (BitVec p)) (s : Slots p t) (js : Jobs p t) (xs : Tape p t) :
    pump td.nodeCount ((td,s)::js,xs) = (js,walk td s xs) := by
  induction td generalizing s js xs with
  | leaf => rfl
  | introV v c ih | forgetV v c ih | introE u v c ih =>
    rw [NiceTD.nodeCount,pump,step,ih,walk]
  | join l r hl hr =>
    rw [NiceTD.nodeCount,pump,step,walk]
    split
    · rw [Nat.add_comm l.nodeCount,pump_add,hr,hl]
    · rw [pump_add,hl,hr]

def beginWith (td : NiceTD (BitVec p)) (t : ℕ) : State p t := ([(td,blank p t)],[])

theorem finish {td : NiceTD (BitVec p)} {G : SimpleGraph (BitVec p)}
    (h : td.RootValid G t) :
    pump td.nodeCount (beginWith td t) = ([],sockets t td) := by
  rw [beginWith,pump_walk,walk_start h]

end Pending
end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.plan_height
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.height_log
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.walk_eq
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.walk_start
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.pump_add
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.pump_walk
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.Pins.Pending.finish
