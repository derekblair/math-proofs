import MathProofs.HasseJump.ExpressionForestGraft
import MathProofs.HasseJump.ExpressionForestPeelRows

/-! # Rebuilding in reverse deletion order

The state is the list of vertices already restored and the tape for
their induced subgraph. Recover the unique parent from that list.
-/

namespace HasseJump.Clique.Search.Woods
open HasseTreedepth Param Term
open Slots.Syntax (Tape OpCode named encode)

def expand (u v : ℕ) (b : Bool) (op : OpCode) : Tape :=
  bif decide (op.1 = 1) && decide (op.2.2 = u) then
    [(1,1,u),(1,1,v),(3,1,2),(2,0,0),(bif b then (4,1,2) else (4,2,1)),(3,2,0)]
  else [op]

theorem expand_eq {n : ℕ} (u v : Fin n) (b : Bool) (t : Tree (Fin n)) :
    (named t).flatMap (expand u.val v.val b) = named (graft u v b t) := by
  unfold named
  induction t with
  | empty => rfl
  | leaf x i =>
    by_cases e : x = u
    · subst x
      rw [graft,if_pos rfl,encode,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      cases b <;> simp [expand,twig,encode]
    · simp [graft,e,encode,expand,Fin.val_inj]
  | fork l r il ir =>
    rw [graft,encode,encode,List.flatMap_append,List.flatMap_append,il,ir] <;> rfl
  | paint _ _ _ ih => rw [graft,encode,encode,List.flatMap_append,ih] <;> rfl
  | link _ _ _ ih => rw [graft,encode,encode,List.flatMap_append,ih] <;> rfl

abbrev State := List ℕ × Tape

def seed : State := ([],[(0,0,0)])

variable (p : Poset)

def near (v : ℕ) (xs : List ℕ) := xs.filter (Frontier.Exact.Pairs.edge p v)

def put (v : ℕ) (s : State) : State :=
  let ns := near p v s.1
  let u := ns.getD 0 0
  (v :: s.1,bif decide (ns.length = 0) then s.2 ++ [(1,1,v),(2,0,0)]
    else s.2.flatMap (expand u v (entry (coverRows p.code) u v)))

def build (xs : List ℕ) := xs.foldr (put p) seed

variable {p} {xs : List (Fin p.code.N)} {u v : Fin p.code.N}

theorem near_iff (i : ℕ) : i ∈ near p v.val (xs.map Fin.val) ↔
    ∃ y ∈ xs, y.val = i ∧ HasseAdj p.code.rel v y := by
  rw [near,List.mem_filter]
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact ⟨y,hy,rfl,(Frontier.Exact.Pairs.edge_iff p v y).mp a⟩
  · rintro ⟨y,hy,rfl,a⟩
    exact ⟨List.mem_map.mpr ⟨y,hy,rfl⟩,(Frontier.Exact.Pairs.edge_iff p v y).mpr a⟩

theorem near_one (parent : u ∈ xs) (adj : HasseAdj p.code.rel v u)
    (unique : ∀ y ∈ xs, HasseAdj p.code.rel v y → y = u) :
    0 < (near p v.val (xs.map Fin.val)).length ∧
    (near p v.val (xs.map Fin.val)).getD 0 0 = u.val := by
  have hit := (near_iff (p := p) (v := v) (xs := xs) u.val).mpr ⟨u,parent,rfl,adj⟩
  have all (i) (h : i ∈ near p v.val (xs.map Fin.val)) : i = u.val := by
    obtain ⟨y,m,rfl,e⟩ := (near_iff (p := p) (v := v) (xs := xs) i).mp h
    exact congrArg Fin.val (unique y m e)
  generalize near p v.val (xs.map Fin.val) = l at hit all ⊢
  cases l with
  | nil => simp at hit
  | cons i is => exact ⟨Nat.succ_pos _,all i List.mem_cons_self⟩

end HasseJump.Clique.Search.Woods
