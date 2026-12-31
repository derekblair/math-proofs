import MathProofs.Erdos151.RamseyCutFamily

/-! An upper budget for the edges across a cut. The optional enlargement
pass charges zero for maximal rows. Both passes retain multiplicities
and impose the bound on misses for every independent set. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch

def within : ℕ → ℕ → List Pick → List (List ℕ)
  | 0, _, _ => [[]]
  | d+1, t, pool => pool.flatMap fun x =>
      if (d+1)*x.size ≤ t then
        (within d (t-x.size) (pool.filter (follows x))).map (x.bits :: ·)
      else []

def choices (g : List ℕ) (grow : Bool) := if grow then rows g else allRows g

def charged (g : List ℕ) (k : ℕ) (grow : Bool) (z : ℕ × ℕ) : Pick :=
  ⟨z.1,if grow then 0 else z.2,signatureAt k z.1 (largest g k)⟩

def survivors (g : List ℕ) (k d t : ℕ) (grow : Bool) :=
  (within d t ((choices g grow).map (charged g k grow))).filter (respects g k)

def Blocked (gs : Family) (k d t : ℕ) : Prop :=
  ∀ g ∈ gs, ∃ grow, survivors g k d t grow = []

variable {k d t b : ℕ} {g xs : List ℕ} {gs : Family} {grow : Bool}

/-- Restrict only the outermost iteration of within. Both charging
conventions use the same full test of every surviving tuple. -/
def budgetChunk (g : List ℕ) (k d t : ℕ) (grow : Bool) (lo hi : ℕ) :=
  let pool := (choices g grow).map (charged g k grow)
  let first := pool.filter fun x => decide (lo ≤ x.bits ∧ (hi = 0 ∨ x.bits < hi))
  (first.flatMap fun x =>
    if (d+1)*x.size ≤ t then
      (within d (t-x.size) (pool.filter (follows x))).map (x.bits :: ·)
    else []).filter (respects g k)

theorem empty_budget_chunk {lo hi : ℕ} (ok : budgetChunk g k d t grow lo hi = []) :
    Between (survivors g k (d+1) t grow) (fun _ => False) lo hi := by
  intro ys m left right
  unfold survivors at m
  obtain ⟨mem,pass⟩ := List.mem_filter.mp m
  rw [within,List.mem_flatMap] at mem
  obtain ⟨a,i,tail⟩ := mem
  suffices hit : ys ∈ budgetChunk g k d t grow lo hi by
    rw [ok] at hit
    exact List.not_mem_nil hit
  unfold budgetChunk
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨a,?_,tail⟩,pass⟩
  split at tail
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
    exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨left,right⟩⟩
  exact (List.not_mem_nil tail).elim

theorem Blocked.cons (empty : survivors g k d t grow = [])
    (rest : Blocked gs k d t) : Blocked (g :: gs) k d t := by
  intro a u
  rcases List.mem_cons.mp u with rfl|i
  · exact ⟨grow,empty⟩
  exact rest a i

theorem Blocked.nil : Blocked [] k d t := fun _ u => (List.not_mem_nil u).elim

theorem Blocked.append {hs : Family} (a : Blocked gs k d t) (b : Blocked hs k d t) :
    Blocked (gs ++ hs) k d t := by
  intro g i
  exact (List.mem_append.mp i).elim (a g) (b g)

theorem within_of_exact {pool : List Pick} (m : xs ∈ chooseRows k d b pool) (le : b ≤ t) :
    xs ∈ within d t pool := by
  induction d generalizing pool xs b t with
  | zero => simpa only [chooseRows,within] using m
  | succ d ih =>
    rw [chooseRows,List.mem_flatMap] at m
    obtain ⟨x,i,u⟩ := m
    split at u
    next bounds =>
      obtain ⟨ys,j,rfl⟩ := List.mem_map.mp u
      rw [within,List.mem_flatMap]
      refine ⟨x,i,?_⟩
      rw [ite_eq_left (bounds.1.trans le)]
      exact List.mem_map.mpr ⟨ys,ih j (Nat.sub_le_sub_right le _),rfl⟩
    exact (List.not_mem_nil u).elim

noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V} {f : ℕ → V}

theorem row_choice (h : Thin G S (k+1)) (m : v ∈ S) (r : Layout G (dual G S v) g f)
    (grow : Bool) (w) (i : w ∈ neighborsIn G S v) :
    ∃ z ∈ choices g grow, (∃ J, neighborsIn G (dual G S v) w ⊆ J ∧ Codes f g.length z.1 J) ∧
      (charged g k grow z).size + 1 ≤ (neighborsIn G S w).card := by
  have ind : Independent G (neighborsIn G (dual G S v) w) :=
    (neighbors_independent h.tf (mem_neighbors.mp i).1).subset (filter_subset_filter _ sdiff_subset)
  have eq := h.row_size m i
  cases grow with
  | false =>
    obtain ⟨z,u,c,sz⟩ := r.all_complete (J := neighborsIn G (dual G S v) w)
      (filter_subset _ _) ind
    refine ⟨z,u,⟨_,Subset.rfl,c⟩,?_⟩
    change z.2 + 1 ≤ _
    exact ((congrArg (fun n : ℕ => n + 1) sz.symm).trans eq).le
  | true =>
    obtain ⟨J,s,mx⟩ := exists_maximal_ge_of_wellFoundedGT
      (fun I : Finset V => I ⊆ dual G S v ∧ Independent G I)
      (neighborsIn G (dual G S v) w) ⟨filter_subset _ _,ind⟩
    obtain ⟨z,u,c⟩ := r.complete (J := J) mx
    refine ⟨z,u,⟨J,s,c⟩,?_⟩
    change 0 + 1 ≤ _
    omega

theorem budget_survivor (h : Thin G S (k+1)) (m : v ∈ S)
    (r : Layout G (dual G S v) g f) (num : (neighborsIn G S v).card = d)
    (budget : mass G S ≤ mass G (dual G S v) + 2*(d+t)) (grow : Bool) :
    ∃ xs, xs ∈ survivors g k d t grow := by
  choose! z mem cover cost using row_choice h m r grow
  let p := fun w => charged g k grow (z w)
  let bits := fun w => (p w).bits
  have enc : CoversRows G S v g f bits := cover
  have sum : (∑ w ∈ neighborsIn G S v, (p w).size) ≤ t := by
    have le := sum_le_sum cost
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,num,← rowsum] at le
    have := h.mass_split m
    unfold p
    omega
  have bound (w) (i : w ∈ neighborsIn G S v) : (p w).size ≤ k := by
    have := h.deg (mem_neighbors.mp i).1
    have := cost w i
    unfold p
    omega
  obtain ⟨ws,nd,allW,ok⟩ := chooseRows_complete p num rfl
    (pool := (choices g grow).map (charged g k grow))
    (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩) bound (disjoint_hits h m r enc)
  exact ⟨ws.map bits,List.mem_filter.mpr ⟨within_of_exact ok sum,respects_rows h m r enc nd allW⟩⟩

theorem Blocked.exclude {q c : ℕ} (ok : Blocked gs k d t) (known : Known V k q c gs)
    (h : Thin G S (k+1)) (m : v ∈ S) (num : (neighborsIn G S v).card = d)
    (size : (dual G S v).card = q) (massQ : mass G (dual G S v) = 2*c)
    (budget : mass G S ≤ 2*(c+d+t)) : False := by
  obtain ⟨a,i,F,r⟩ := known (h.away m) size massQ
  obtain ⟨grow,empty⟩ := ok a i
  obtain ⟨ys,mem⟩ := budget_survivor h m r num (t := t) (by omega) grow
  rw [empty] at mem
  exact List.not_mem_nil mem

end
end Erdos151.ActiveCuts.RowMasks.CutSearch
