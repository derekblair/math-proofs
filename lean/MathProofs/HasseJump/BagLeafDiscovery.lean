import MathProofs.HasseJump.BagLeafPortCost

/-! # First discovery in a finite directory with zero, one or two predecessors

A scan reads only the previous layer. The reader retains the first
successful rule and never replaces a previously obtained derivation.
Every read result includes the state at each node of the derivation.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery
open Finset

inductive Kids (α : Type) where
  | stop
  | one (x : α)
  | two (x y : α)

inductive Tree (α : Type) where
  | tip (v : α)
  | one (v : α) (l : Tree α)
  | two (v : α) (l r : Tree α)

variable {α : Type} [DecidableEq α]

def Kids.enabled (S : Finset α) : Kids α → Bool
  | .stop => true
  | .one x => decide (x ∈ S)
  | .two x y => decide (x ∈ S ∧ y ∈ S)

def Kids.assemble (read : α → Tree α) (v : α) : Kids α → Tree α
  | .stop => .tip v
  | .one x => .one v (read x)
  | .two x y => .two v (read x) (read y)

structure System (α : Type) where
  pool : Finset α
  rules : α → List (Kids α)

structure Index (α : Type) where
  keys : Finset α
  read : α → Tree α

variable (R : System α)

def pick (S : Finset α) (v : α) := (R.rules v).find? (Kids.enabled S)

def add (S : Finset α) := R.pool.filter fun v => (pick R S v).isSome = true

def run : ℕ → Index α
  | 0 => ⟨∅,Tree.tip⟩
  | d+1 =>
    let prev := run d
    ⟨prev.keys ∪ add R prev.keys, fun v =>
      if v ∈ prev.keys then prev.read v
      else ((pick R prev.keys v).getD .stop).assemble prev.read v⟩

inductive Builds (R : System α) : ℕ → α → Tree α → Prop where
  | old {d v t} : Builds R d v t → Builds R (d+1) v t
  | tip {d v} : v ∈ R.pool → Kids.stop ∈ R.rules v → Builds R (d+1) v (.tip v)
  | one {d v x l} : v ∈ R.pool → Kids.one x ∈ R.rules v → Builds R d x l →
      Builds R (d+1) v (.one v l)
  | two {d v x y l r} : v ∈ R.pool → Kids.two x y ∈ R.rules v →
      Builds R d x l → Builds R d y r → Builds R (d+1) v (.two v l r)

variable {R} {d : ℕ} {v : α} {S : Finset α} {t : Tree α}

theorem fired {k : Kids α} (inPool : v ∈ R.pool) (rule : k ∈ R.rules v)
    (ok : k.enabled S = true) : v ∈ add R S := by
  refine mem_filter.mpr ⟨inPool,?_⟩
  unfold pick
  cases e : (R.rules v).find? (Kids.enabled S) with
  | none => exact (List.find?_eq_none.mp e k rule ok).elim
  | some => rfl

theorem read_builds (hit : v ∈ (run R d).keys) :
    Builds R d v ((run R d).read v) := by
  induction d generalizing v with
  | zero => exact (notMem_empty _ hit).elim
  | succ d ih =>
    let I := run R d
    change v ∈ I.keys ∪ add R I.keys at hit
    change Builds R (d+1) v (if v ∈ I.keys then I.read v
      else ((pick R I.keys v).getD .stop).assemble I.read v)
    split
    · exact .old (ih ‹v ∈ I.keys›)
    rename_i miss
    obtain ⟨pool,m⟩ := mem_filter.mp ((mem_union.mp hit).resolve_left miss)
    cases e : pick R I.keys v with
    | none => simp [e] at m
    | some k =>
      have rule : k ∈ R.rules v := List.mem_of_find?_eq_some e
      have ok : k.enabled I.keys = true := List.find?_some e
      cases k with
      | stop => exact .tip pool rule
      | one x =>
        have a : x ∈ I.keys := of_decide_eq_true ok
        exact .one pool rule (ih a)
      | two x y =>
        obtain ⟨a,b⟩ : x ∈ I.keys ∧ y ∈ I.keys := of_decide_eq_true ok
        exact .two pool rule (ih a) (ih b)

theorem contained (R : System α) (d : ℕ) : (run R d).keys ⊆ R.pool := by
  induction d with
  | zero => exact empty_subset _
  | succ d ih => exact union_subset ih (filter_subset _ _)

theorem closed (R : System α) :
    add R (run R R.pool.card).keys ⊆ (run R R.pool.card).keys := by
  have grows (j) (miss : ¬ add R (run R j).keys ⊆ (run R j).keys) :
      j < (run R (j+1)).keys.card := by
    induction j with
    | zero =>
      exact (Nat.zero_le _).trans_lt (card_lt_card
        (show (run R 0).keys ⊂ (run R 1).keys from
          ⟨subset_union_left,fun h => miss (subset_union_right.trans h)⟩))
    | succ j ih =>
      have prev : ¬ add R (run R j).keys ⊆ (run R j).keys := by
        intro sub
        have eq : (run R (j+1)).keys = (run R j).keys := union_eq_left.mpr sub
        rw [eq] at miss
        exact miss sub
      exact (Nat.succ_le_of_lt (ih prev)).trans_lt
        (card_lt_card ⟨subset_union_left,fun h => miss (subset_union_right.trans h)⟩)
  by_contra miss
  exact (Nat.not_le.mpr (grows R.pool.card miss)) (card_le_card (contained R _))

theorem Builds.complete (b : Builds R d v t) : v ∈ (run R R.pool.card).keys := by
  induction b with
  | old _ ih => exact ih
  | tip m p => exact closed R (fired m p rfl)
  | one m p _ ih => exact closed R (fired m p (decide_eq_true ih))
  | two m p _ _ il ir => exact closed R (fired m p (decide_eq_true ⟨il,ir⟩))

theorem mem_run : v ∈ (run R R.pool.card).keys ↔ ∃ j w, Builds R j v w :=
  ⟨fun m => ⟨_,_,read_builds m⟩,fun ⟨_,_,b⟩ => b.complete⟩

end HasseJump.Frontier.Detour.Leaf.Port.Discovery
