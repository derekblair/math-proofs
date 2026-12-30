import MathProofs.Erdos151.RamseyTwo97

/-! For 18/34 and 19/39 reserve a largest spoke until the last step.
A test on 24 vertices gives the exact priority condition. Each vertex
limits how many of its neighbors can occur in the last row, even before
that row has been chosen. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.Window96.Branch98

variable {V : Type} {G : SimpleGraph V} {S T R : Finset V} {w x : V} {D c b k : ℕ}

def limit (D b a : ℕ) := b + a*a + (if 5 ≤ a ∧ a ≤ D then 1 else 0)

def allowed (G : SimpleGraph V) (T : Finset V) (D b k : ℕ) (x : V) : Prop :=
  let a := (neighborsIn G T x).card
  rowsum G T x + k + 5*(a+1) ≤ limit D b (a+1)

def required (G : SimpleGraph V) (T : Finset V) (D b : ℕ) (x : V) : Prop :=
  let a := (neighborsIn G T x).card
  limit D b a < rowsum G T x + 5*a

def room (G : SimpleGraph V) (T : Finset V) (D b : ℕ) (x : V) :=
  let a := (neighborsIn G T x).card
  limit D b a - (rowsum G T x + 5*a)

/-- R includes the original root. All vertex statistics use T alone. -/
structure Last (G : SimpleGraph V) (T R : Finset V) (D b : ℕ) : Prop where
  weight : (∑ y ∈ R, (neighborsIn G T y).card) + 6*R.card ≤ limit D b R.card
  include_all : ∀ x ∈ T, required G T D b x → x ∈ R
  eligible : ∀ x ∈ R, allowed G T D b R.card x
  contacts : ∀ x ∈ T, (neighborsIn G R x).card ≤ room G T D b x

private theorem row_erase (G : SimpleGraph V) (S : Finset V) (w x : V) :
    neighborsIn G (S.erase w) x = (neighborsIn G S x).erase w := by
  ext y
  simp only [mem_neighbors,mem_erase,and_assoc]

private theorem degree_step (i : w ∈ S) (j : x ∈ S) :
    (neighborsIn G S x).card = (neighborsIn G (S.erase w) x).card +
      (if x ∈ neighborsIn G S w then 1 else 0) := by
  rw [row_erase]
  split
  next hit =>
    have m : w ∈ neighborsIn G S x := mem_neighbors.mpr ⟨i,(mem_neighbors.mp hit).2.symm⟩
    have := card_pos.mpr ⟨w,m⟩
    rw [card_erase_of_mem m]
    omega
  next miss =>
    have no : w ∉ neighborsIn G S x := fun m => miss (mem_neighbors.mpr ⟨j,(mem_neighbors.mp m).2.symm⟩)
    rw [erase_eq_of_notMem no,add_zero]

private theorem base_sum (i : w ∈ S) (sub : T ⊆ S) :
    (∑ y ∈ T, (neighborsIn G S y).card) =
      (∑ y ∈ T, (neighborsIn G (S.erase w) y).card) + (T ∩ neighborsIn G S w).card := by
  rw [sum_congr rfl (fun _ j => degree_step (G := G) i (sub j)),
    sum_add_distrib,← card_filter,filter_mem_eq_inter]

private theorem own (i : w ∈ S) :
    rowsum G S w = (∑ y ∈ neighborsIn G S w, (neighborsIn G (S.erase w) y).card) +
      (neighborsIn G S w).card := by
  simpa only [rowsum,inter_self] using base_sum (G := G) i (show neighborsIn G S w ⊆ S from filter_subset _ _)

private theorem hit (h : Thin G S 7) (i : w ∈ S) (m : x ∈ neighborsIn G S w) :
    rowsum G S x = rowsum G (S.erase w) x + (neighborsIn G S w).card ∧
      (neighborsIn G (neighborsIn G S w) x).card = 0 := by
  have ind := neighbors_independent h.tf i
  have zero : neighborsIn G (neighborsIn G S w) x = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ p => ind m (mem_neighbors.mp p).1 (mem_neighbors.mp p).2
  have dis : Disjoint (neighborsIn G (S.erase w) x) (neighborsIn G S w) :=
    disjoint_left.mpr fun _ p q => ind m q (mem_neighbors.mp p).2
  have t := base_sum (G := G) i (show neighborsIn G (S.erase w) x ⊆ S from
    (filter_subset _ _).trans (erase_subset _ _))
  rw [disjoint_iff_inter_eq_empty.mp dis,card_empty,add_zero] at t
  have j := mem_neighbors.mpr ⟨i,(mem_neighbors.mp m).2.symm⟩
  refine ⟨?_,by rw [zero,card_empty]⟩
  unfold rowsum
  rw [← add_sum_erase _ _ j,add_comm,← row_erase,t]

private theorem miss (i : w ∈ S) (j : x ∈ S) (off : x ∉ neighborsIn G S w) :
    rowsum G S x = rowsum G (S.erase w) x + (neighborsIn G (neighborsIn G S w) x).card := by
  have no : w ∉ neighborsIn G S x := fun m => off (mem_neighbors.mpr ⟨j,(mem_neighbors.mp m).2.symm⟩)
  have eq : neighborsIn G S x ∩ neighborsIn G S w = neighborsIn G (neighborsIn G S w) x := by
    ext y
    simp only [mem_inter,mem_neighbors]
    tauto
  unfold rowsum
  rw [row_erase,erase_eq_of_notMem no,← eq]
  exact base_sum i (filter_subset _ _)

/-- The score tests on all 25 vertices can be run on the last row using
the data of the other 24 vertices. -/
theorem last_iff (h : Thin G S 7) (i : w ∈ S) :
    (∀ x ∈ S, rowsum G S x + 5*(neighborsIn G S x).card ≤
      limit D b (neighborsIn G S x).card) ↔
    Last G (S.erase w) (neighborsIn G S w) D b := by
  constructor
  · intro p
    have after (x : V) (j : x ∈ S.erase w) (e : x ∉ neighborsIn G S w) :
        let a := (neighborsIn G (S.erase w) x).card
        rowsum G (S.erase w) x + (neighborsIn G (neighborsIn G S w) x).card + 5*a ≤
          limit D b a := by
      have u := (mem_erase.mp j).2
      have t := p x u
      rwa [miss i u e,degree_step (G := G) i u,ite_eq_right e,add_zero] at t
    constructor
    · have t := p w i
      rw [own i] at t
      omega
    · intro x j bad
      by_contra e
      have t := after x j e
      unfold required at bad
      dsimp only at t bad
      omega
    · intro x j
      have u := (mem_neighbors.mp j).1
      have t := p x u
      rwa [(hit h i j).1,degree_step (G := G) i u,ite_eq_left j] at t
    intro x j
    by_cases e : x ∈ neighborsIn G S w
    · rw [(hit h i e).2]
      exact Nat.zero_le _
    have t := after x j e
    unfold room
    dsimp only at t ⊢
    omega
  intro p x j
  by_cases eq : x = w
  · subst x
    rw [own i]
    have := p.weight
    omega
  have f := mem_erase.mpr ⟨eq,j⟩
  rw [degree_step (G := G) i j]
  by_cases e : x ∈ neighborsIn G S w
  · rw [(hit h i e).1,ite_eq_left e]
    exact p.eligible _ e
  rw [miss i j e,ite_eq_right e,add_zero]
  have t := p.contacts x f
  have a : ¬ required G (S.erase w) D b x := fun q => e (p.include_all _ f q)
  unfold room at t
  unfold required at a
  dsimp only at t a
  omega

/-- For a partial row the weight and all contact bounds are monotone.
The threshold uses the prescribed final cardinality. -/
theorem Last.partial_row (p : Last G T R D b) {U : Finset V} (sub : U ⊆ R) :
    (∑ y ∈ U, (neighborsIn G T y).card) + 6*R.card ≤ limit D b R.card ∧
    (∀ y ∈ U, allowed G T D b R.card y) ∧
    ∀ x ∈ T, (neighborsIn G U x).card ≤ room G T D b x := by
  refine ⟨le_trans ?_ p.weight,fun y j => p.eligible y (sub j),?_⟩
  · exact Nat.add_le_add_right (sum_le_sum_of_subset sub) _
  intro x j
  exact (card_le_card (filter_subset_filter _ sub)).trans (p.contacts x j)

/-- With zero room at x the whole neighborhood of x can be crossed off. -/
theorem Last.zero (p : Last G T R D b) (i : x ∈ T) (q : room G T D b x = 0) :
    Disjoint (neighborsIn G T x) R := by
  have t := p.contacts x i
  rw [q] at t
  refine disjoint_left.mpr fun y j k => ?_
  have := card_pos.mpr (show (neighborsIn G R x).Nonempty from
    ⟨y,mem_neighbors.mpr ⟨k,(mem_neighbors.mp j).2⟩⟩)
  omega

def Remaining (D c b : ℕ) : Prop :=
  (D = 6 ∧ c = 34 ∧ b = 27) ∨ (D = 5 ∧ c = 39 ∧ b = 28)

/-- A violation of the 25-vertex quota before inserting the last spoke
can occur only at a six. The allowance vanishes on 18/34 with k = 7. -/
theorem forced_six (r : Remaining D c b) (h : Thin G S 7) (i : w ∈ S)
    (large : 6 ≤ (neighborsIn G S w).card)
    (p : Last G (S.erase w) (neighborsIn G S w) D b) (j : x ∈ S.erase w)
    (bad : required G (S.erase w) D b x) :
    (neighborsIn G (S.erase w) x).card = 6 ∧
    rowsum G (S.erase w) x + 30 + D + (neighborsIn G S w).card ≤ limit D b 6 + 13 := by
  have u := p.include_all _ j bad
  have can := p.eligible _ u
  have a := (mem_erase.mp j).2
  have le := h.deg a
  rw [degree_step (G := G) i a,ite_eq_left u] at le
  unfold allowed at can
  unfold required at bad
  dsimp only at can bad
  have six : (neighborsIn G (S.erase w) x).card = 6 := by
    unfold limit at bad can
    simp only [Nat.add_mul,Nat.mul_add,one_mul,mul_one] at can
    rcases r with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> split_ifs at bad can <;> omega
  refine ⟨six,?_⟩
  rw [six] at can
  rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [limit] at can ⊢ <;> omega

/-- Given the designated root, the local score condition is equivalent
to the last-row test. -/
theorem priority_iff (r : Remaining D c b) (h : Thin G S 7) (m : mass G S = 136)
    (root : ∃ v ∈ S, (neighborsIn G S v).card = D ∧ mass G (dual G S v) = 2*c)
    (i : w ∈ S) : Priority G S D c ↔ Last G (S.erase w) (neighborsIn G S w) D b := by
  have cost : 2*c + 2*(D*D) + 2*b = 10*D + 134 := by
    rcases r with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide
  rw [local_iff h m cost,← last_iff h i]
  exact ⟨fun p => p.2,fun p => ⟨root,p⟩⟩

/-- Both branches admit a largest spoke of degree six or seven. -/
theorem reserve (r : Remaining D c b) (h : Thin G S 7) (m : mass G S = 136)
    (p : LocalTest G S D c b) :
    ∃ v ∈ S, (neighborsIn G S v).card = D ∧ mass G (dual G S v) = 2*c ∧
      ∃ w ∈ neighborsIn G S v, (∀ y ∈ neighborsIn G S v,
        (neighborsIn G S y).card ≤ (neighborsIn G S w).card) ∧
      6 ≤ (neighborsIn G S w).card ∧ (neighborsIn G S w).card ≤ 7 ∧
      Last G (S.erase w) (neighborsIn G S w) D b := by
  obtain ⟨v,i,d,e⟩ := p.1
  have pos : 0 < (neighborsIn G S v).card := by unfold Remaining at r; omega
  obtain ⟨w,j,top⟩ := exists_max_image (neighborsIn G S v)
    (fun x => (neighborsIn G S x).card) (card_pos.mp pos)
  have u := (mem_neighbors.mp j).1
  refine ⟨v,i,d,e,w,j,top,?_,h.deg u,(last_iff h u).mp p.2⟩
  by_contra! small
  have t := sum_le_sum (s := neighborsIn G S v) fun y l =>
    show (neighborsIn G S y).card ≤ 5 by have := top y l; omega
  rw [sum_const,smul_eq_mul,← rowsum] at t
  have := h.mass_split i
  unfold Remaining at r
  omega

/-- As soon as the known part of the row uses the whole allowance at x,
none of the remaining neighbors of x can be chosen. -/
theorem Last.saturated (p : Last G T R D b) {U : Finset V} (sub : U ⊆ R)
    (i : x ∈ T) (full : (neighborsIn G U x).card = room G T D b x) :
    neighborsIn G R x ⊆ U := by
  have eq : neighborsIn G U x = neighborsIn G R x :=
    eq_of_subset_of_card_le (filter_subset_filter _ sub) ((p.contacts x i).trans full.ge)
  rw [← eq]
  exact filter_subset _ _

/-- Every independent seven in the partial graph requires a contact.
Use the current set B of possible entries after any previous exclusions. -/
theorem force_seven (h : Thin G S 7) (i : w ∈ S) {I B : Finset V}
    (sub : I ⊆ S.erase w) (ind : Independent G I) (size : I.card = 7)
    (possible : neighborsIn G S w ⊆ B) :
    (I ∩ B).Nonempty ∧ ((I ∩ B).card ≤ 1 → I ∩ B ⊆ neighborsIn G S w) := by
  have hit : ∃ y ∈ I, y ∈ neighborsIn G S w := by
    by_contra! no
    have inside : I ⊆ S := sub.trans (erase_subset _ _)
    have can := ind.insert_of (b := w) fun y j e => no y j (mem_neighbors.mpr ⟨inside j,e⟩)
    have t := h.cap _ (insert_subset i inside) can
    have off : w ∉ I := fun j => (mem_erase.mp (sub j)).1 rfl
    rw [card_insert_of_notMem off,size] at t
    omega
  obtain ⟨y,j,u⟩ := hit
  have mem : y ∈ I ∩ B := mem_inter.mpr ⟨j,possible u⟩
  exact ⟨⟨y,mem⟩,fun one _ k => (card_le_one_iff.mp one mem k) ▸ u⟩

end Erdos151.Window96.Branch98
