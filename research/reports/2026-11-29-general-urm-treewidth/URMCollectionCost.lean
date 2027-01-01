import URMBitBounds

namespace URMChoice
variable {K R : Type} [CommRing R] [DecidableEq K]

/-- Input of the final collect at a single node, with its children
already tabulated. This list still contains duplicate keys. -/
def incoming : Plan K R → Rows K R
  | .leaf xs => xs
  | .unary g t => bindRows (table t) g
  | .join g l r => bindRows (table l) fun k => bindRows (table r) (g k)

theorem table_incoming (t : Plan K R) : table t = collect (incoming t) := by
  cases t <;> rfl

/-- One test per visited cons cell. Stop at the first equal key. -/
def probes (k : K) : Rows K R → ℕ
  | [] => 0
  | (j,_) :: ys => if k = j then 1 else probes k ys + 1

def comparisons : Rows K R → ℕ
  | [] => 0
  | (k,_) :: xs => comparisons xs + probes k (collect xs)

theorem probes_le (k : K) (xs : Rows K R) : probes k xs ≤ xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    rw [probes,List.length_cons]
    split <;> omega

theorem collect_mono (xs ys : Rows K R) (sub : ∀ x ∈ xs, x ∈ ys) :
    (collect xs).length ≤ (collect ys).length := by
  classical
  have inc : ((collect xs).map Prod.fst).toFinset ⊆ ((collect ys).map Prod.fst).toFinset := by
    intro k hk
    rw [List.mem_toFinset,keys_collect] at hk ⊢
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    exact List.mem_map.mpr ⟨x,sub x hx,rfl⟩
  have le := Finset.card_le_card inc
  rwa [List.toFinset_card_of_nodup (distinct_collect xs),
    List.toFinset_card_of_nodup (distinct_collect ys),List.length_map,List.length_map] at le

theorem comparisons_le (xs : Rows K R) :
    comparisons xs ≤ xs.length * (collect xs).length := by
  induction xs with
  | nil => simp [comparisons]
  | cons x xs ih =>
    obtain ⟨k,v⟩ := x
    have le := collect_mono xs ((k,v)::xs) (fun _ h => List.mem_cons_of_mem _ h)
    rw [comparisons,List.length_cons,add_mul,one_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ le)) ((probes_le _ _).trans le)

end URMChoice

namespace URMForestLift.Reduction.Summary.Bits.Program
open URMChoice URMTreewidth
variable {b : ℕ} {R : Type} [CommRing R]

def attempts (b : ℕ) := states b * (states b * branches b)

theorem incoming_length (X : R) (t : Tree b) :
    (incoming (compile X t)).length ≤ attempts b := by
  have pos : 1 ≤ states b := by
    unfold states
    exact Nat.succ_le_of_lt (by positivity)
  have le : branches b ≤ states b * branches b := le_mul_of_one_le_left (Nat.zero_le _) pos
  have cap : states b * branches b ≤ attempts b := Nat.mul_le_mul_left _ le
  cases t with
  | empty =>
    exact (le_trans (by decide : 1 ≤ 2) (two_branches b)).trans (le.trans cap)
  | add x t =>
    rw [compile,incoming]
    exact (bind_length _ _ _ (table_good X t) (intro_length x)).trans
      ((Nat.mul_le_mul_right _ (table_length X t)).trans cap)
  | drop x t =>
    rw [compile,incoming]
    exact (bind_length _ _ _ (table_good X t) (fun u _ => drop_length x u)).trans
      ((Nat.mul_le_mul_right _ (table_length X t)).trans cap)
  | edge x y req allow w t =>
    rw [compile,incoming]
    exact (bind_length _ _ _ (table_good X t)
      (fun u _ => edge_length X x y req allow w u)).trans
      ((Nat.mul_le_mul_right _ (table_length X t)).trans cap)
  | join l r =>
    rw [compile,incoming]
    refine (bind_length _ _ (states b * branches b) (table_good X l) ?_).trans
      (Nat.mul_le_mul_right _ (table_length X l))
    intro u hu
    exact (bind_length _ _ _ (table_good X r) (fun v hv => join_length u v hu hv)).trans
      (Nat.mul_le_mul_right _ (table_length X r))

def collectionTests (X : R) (t : Tree b) := comparisons (incoming (compile X t))

theorem collection_bound (X : R) (t : Tree b) :
    collectionTests X t ≤ attempts b * states b := by
  apply (comparisons_le _).trans
  rw [← table_incoming]
  exact Nat.mul_le_mul (incoming_length X t) (table_length X t)

theorem scheduled_collection {V : Type} [DecidableEq V] (X : R) (a : Input V)
    (t : ℕ) (td : NiceTD V) :
    total (collectionTests X) (instructions a t td) ≤
      td.nodeCount * (attempts (t+1) * states (t+1)) := by
  simpa only [instructions,schedule_nodes] using
    total_bound _ _ (collection_bound X) (instructions a t td)

end URMForestLift.Reduction.Summary.Bits.Program
#print axioms URMChoice.table_incoming
#print axioms URMChoice.probes_le
#print axioms URMChoice.collect_mono
#print axioms URMChoice.comparisons_le
#print axioms URMForestLift.Reduction.Summary.Bits.Program.incoming_length
#print axioms URMForestLift.Reduction.Summary.Bits.Program.collection_bound
#print axioms URMForestLift.Reduction.Summary.Bits.Program.scheduled_collection
