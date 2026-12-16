import MathProofs.CubicGraceful.Normalize

/-! Generate adjacency rows left to right. Completeness needs no assumption
about the number of isomorphism classes or uniqueness of this ordering. -/
namespace CubicGraceful
open SimpleGraph

abbrev Table (n : ℕ) := List (List (Fin n))

variable {n : ℕ}

def past (p : Table n) (i : Fin n) : List (Fin n) :=
  ((List.finRange n).take i.val).filter fun j => (p[j.val]?.getD []).contains i

def future (i : Fin n) := (List.finRange n).drop (i.val + 1)

def allowed (p : Table n) (i : Fin n) (s : List (Fin n)) : Bool :=
  s.all fun k => (future i).all fun j =>
    decide (k ≤ j) || s.contains j ||
      p.any fun row => row.contains j != row.contains k

def extend (p : Table n) (i : Fin n) : List (Table n) :=
  let a := past p i
  if a.length > 3 || !(i.val == 0 || p.any fun row => row.any fun v => decide (i ≤ v))
  then []
  else
    (((future i).sublistsLen (3 - a.length)).filter (allowed p i)).map fun s =>
      p ++ [a ++ s]

def enumerate (n : ℕ) : ℕ → List (Table n)
  | 0 => [[]]
  | k+1 => if h : k < n then (enumerate n k).flatMap (fun p => extend p ⟨k,h⟩) else []

variable (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def neighbors (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (G.Adj i v)

def table : Table n := (List.finRange n).map (neighbors G)

@[simp] theorem mem_neighbors (i j : Fin n) : j ∈ neighbors G i ↔ G.Adj i j := by
  simp [neighbors]

@[simp] theorem length_table : (table G).length = n := by simp [table]

@[simp] theorem table_row (j : Fin n) : (table G)[j.val]? = some (neighbors G j) := by
  unfold table
  rw [List.getElem?_eq_getElem (by simp),List.getElem_map,List.getElem_finRange]
  rfl

theorem neighbors_length (hc : Cubic G) (i : Fin n) : (neighbors G i).length = 3 := by
  have he : (neighbors G i).toFinset = G.neighborFinset i := by ext; simp
  have nd : (neighbors G i).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup nd,he]
  simpa only [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, card_neighborFinset_eq_degree]
    using hc i

theorem earlier {i j : Fin n} (h : j < i) :
    neighbors G j ∈ (table G).take i.val := by
  rw [List.mem_iff_getElem?]
  exact ⟨j.val,by rw [List.getElem?_take, ite_eq_left (show j.val < i.val from h), table_row]⟩

theorem past_eq (i : Fin n) :
    past ((table G).take i.val) i =
      ((List.finRange n).take i.val).filter (fun j => decide (G.Adj i j)) := by
  apply List.filter_congr
  intro j hj
  obtain ⟨k,hk,rfl⟩ := List.mem_take_iff_getElem.mp hj
  rw [List.getElem_finRange]
  have lt := (lt_min_iff.mp hk).1
  simp only [Fin.val_cast, List.getElem?_take, ite_eq_left lt]
  apply Bool.eq_iff_iff.mpr
  rw [show (table G)[k]? = some (neighbors G ⟨k,by omega⟩) from table_row G ⟨k,by omega⟩]
  simp [adj_comm]

theorem mem_future {i j : Fin n} : j ∈ future i ↔ i < j := by
  rw [future,List.mem_drop_iff_getElem]
  constructor
  · rintro ⟨k,h,rfl⟩
    rw [List.getElem_finRange]
    simp only [Fin.lt_def, Fin.val_cast]
    omega
  · intro h
    exact ⟨j.val - (i.val+1),by simp; omega,by rw [List.getElem_finRange]; apply Fin.ext; simp; omega⟩

variable {G} in
theorem extend_complete (hc : Cubic G) (conn : G.Connected) (ho : Ordered G) (i : Fin n) :
    (table G).take (i.val + 1) ∈ extend ((table G).take i.val) i := by
  let p := (table G).take i.val
  let s := (future i).filter fun v => decide (G.Adj i v)
  have mem (v) : v ∈ s ↔ i < v ∧ G.Adj i v := by simp [s,mem_future]
  have split : neighbors G i = past p i ++ s := by
    unfold neighbors
    rw [← List.take_append_drop (i.val+1) (List.finRange n), List.filter_append,
      List.take_succ_eq_append_getElem (by simp),List.getElem_finRange,List.filter_append]
    have e : (Fin.cast (List.length_finRange (n := n)) ⟨i.val, by simp⟩) = i := rfl
    simp [e,p,past_eq,s,future]
  have len := neighbors_length G hc i
  rw [split,List.length_append] at len
  have cross : (i.val == 0 || p.any fun row => row.any fun v => decide (i ≤ v)) = true := by
    by_cases eq : i.val = 0
    · simp [eq]
    obtain ⟨u,v,hu,hv,adj⟩ := crosses conn i (by omega)
    rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨neighbors G u,earlier G hu,
      List.any_eq_true.mpr ⟨v,(mem_neighbors G u v).mpr adj,decide_eq_true hv⟩⟩)
  have valid : allowed p i s = true := by
    apply List.all_eq_true.mpr
    intro k hk
    apply List.all_eq_true.mpr
    intro j hj
    have ij := mem_future.mp hj
    by_cases jk : j < k
    · by_cases edge : G.Adj i j
      · simp [(mem j).mpr ⟨ij,edge⟩]
      obtain ⟨t,ht,he⟩ := ho i j k ij jk ((mem k).mp hk).2 edge
      rw [Bool.or_eq_true]
      right
      apply List.any_eq_true.mpr
      refine ⟨neighbors G t,earlier G ht,?_⟩
      simp [he]
    · simp [le_of_not_gt jk]
  change _ ∈ extend p i
  rw [extend]
  have short : ¬ (past p i).length > 3 := by omega
  simp only [cross, Bool.not_true, Bool.or_false, decide_eq_true_eq, ite_eq_right short]
  apply List.mem_map.mpr
  refine ⟨s,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨List.filter_sublist,by omega⟩,valid⟩,?_⟩
  rw [← split, List.take_succ_eq_append_getElem (by simp)]
  have row := table_row G i
  rw [List.getElem?_eq_getElem (by simp), Option.some.injEq] at row
  rw [row]

variable {G} in
theorem enumerate_complete (hc : Cubic G) (conn : G.Connected) (ho : Ordered G) :
    table G ∈ enumerate n n := by
  suffices h : ∀ k ≤ n, (table G).take k ∈ enumerate n k by
    simpa only [List.take_of_length_le (show (table G).length ≤ n by simp)] using h n le_rfl
  intro k hk
  induction k with
  | zero => simp [enumerate]
  | succ k ih =>
    rw [enumerate,dite_eq_left (show k < n from hk)]
    exact List.mem_flatMap.mpr ⟨_,ih (by omega),extend_complete hc conn ho ⟨k,hk⟩⟩

end CubicGraceful
