import MathProofs.HasseJump.StackStep

/-! # Simulation and representation invariants for the two stacks -/
namespace HasseJump.Frontier.Transfer.Traversal
open Binary HasseTreedepth Param Transport

def Shape (n : ℕ) (g : Graph) :=
  g.length ≤ n ∧ ∀ row ∈ g, row.length ≤ n

theorem shape_cover (p : PosetCode) : Shape p.N (coverRows p) := by
  refine ⟨by simp [coverRows],?_⟩
  intro row hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem Shape.route {n : ℕ} {g : Graph} (h : Shape n g) (l : List ℕ) (side : Bool) :
    Shape n (routeMatrix g l side) := by
  refine ⟨by simpa [routeMatrix] using h.1,?_⟩
  intro row hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  rw [List.length_map,List.length_range,getD_of_lt [] (List.mem_range.mp hi)]
  exact h.2 _ (List.getElem_mem _)

def Named (xs b : List ℕ) := ∃ D, b = listing xs D

def ReadyJob (xs : List ℕ) (g : Graph) (k : ℕ) : Job → Prop
  | .join b => Named xs b ∧ b.length ≤ 5*k+1
  | .visit h D B H =>
    h ≤ xs.length ∧ D ⊆ xs.toFinset ∧ B ⊆ D ∧ Shape xs.length H ∧
      ∃ f, (indexed xs g k h D B).Fits (5*k+1) f

def Ready (xs : List ℕ) (g : Graph) (k : ℕ) (s : Stacks) :=
  (∀ j ∈ s.1, ReadyJob xs g k j) ∧ ∀ r ∈ s.2, Named xs r.1

private theorem restore_set {xs : List ℕ} {D : Finset ℕ} (hd : D ⊆ xs.toFinset) :
    (listing xs D).toFinset = D := by
  ext x
  simp only [listing,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨List.mem_toFinset.mp (hd h),h⟩⟩

private theorem listed_length {xs : List ℕ} {D : Finset ℕ} (nd : xs.Nodup)
    (hd : D ⊆ xs.toFinset) : (listing xs D).length = D.card := by
  rw [← List.toFinset_card_of_nodup (show (listing xs D).Nodup from nd.filter _),
    restore_set hd]

private theorem first_side (l : List (Pattern ℕ)) (d : List ℕ)
    (h : ∀ q ∈ l, q.2.toFinset ⊆ d.toFinset) :
    (l.getD 0 ([],[])).2.toFinset ⊆ d.toFinset := by
  cases l with
  | nil => simp
  | cons q t => exact h q List.mem_cons_self

/-- Even the default returned when all trials fail stays in the region. -/
private theorem side_subset (xs : List ℕ) (g : Graph) (k : ℕ) (d b : List ℕ) :
    (decodePair (forkSplit xs g k d b)).2 ⊆ d.toFinset := by
  unfold decodePair forkSplit chooseSplit
  apply first_side
  intro q hq
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  intro x hx
  exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1

variable (xs : List ℕ) (g : Graph) (k : ℕ) (w : Matrix)

private theorem tick_visit (h : ℕ) (d a : List ℕ) (H : Graph) (t : List Record)
    (z : List Result) :
    tick xs g k w (visitCode h d a H :: t,z) =
      let leaf := (t,answer w (.tip (d.take (5*k+1))) H :: z)
      if h = 0 then leaf else if d.length ≤ 5*k+1 then leaf else
        (children xs g k h d a H t,z) := by
  simp [tick,visitCode]

private theorem visit_step (nd : xs.Nodup) (h : ℕ) (D B : Finset ℕ) (H : Graph)
    (t : List Job) (z : List Result) (head : ReadyJob xs g k (.visit h D B H))
    (tail : ∀ j ∈ t, ReadyJob xs g k j) (saved : ∀ r ∈ z, Named xs r.1) :
    let s : Stacks := (.visit h D B H :: t,z)
    tick xs g k w (encodeStacks xs s) = encodeStacks xs (step xs g k w s) ∧
      Ready xs g k (step xs g k w s) := by
  obtain ⟨fuel,hd,hb,shape,f,fit⟩ := head
  have len := listed_length nd hd
  have leaf : Ready xs g k (t,answer w (.tip (listing xs D)) H :: z) :=
    ⟨tail,List.forall_mem_cons.mpr ⟨⟨D,rfl⟩,saved⟩⟩
  dsimp only
  change tick xs g k w (visitCode h (listing xs D) (listing xs B) H ::
    t.map (encodeJob xs),z) = _ ∧ _
  rw [tick_visit]
  cases h with
  | zero =>
    rw [indexed,Schedule.Fits] at fit
    rw [step]
    simp only [List.take_of_length_le fit.1]
    exact ⟨rfl,leaf⟩
  | succ h =>
    rw [indexed] at fit
    rw [step]
    simp only [Nat.succ_ne_zero,ite_false,len]
    by_cases small : D.card ≤ 5*k+1
    · rw [ite_eq_left small,Schedule.Fits] at fit
      simp only [ite_eq_left small,List.take_of_length_le fit.1]
      exact ⟨rfl,leaf⟩
    rw [ite_eq_right small] at fit
    simp only [ite_eq_right small]
    let q := decodePair (forkSplit xs g k (listing xs D) (listing xs B))
    let T := D ∩ q.1
    let X := marks xs k D B ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    let l := listing xs L
    change (Schedule.fork (listing xs X) l (indexed xs g k h L (L ∩ X))
      (indexed xs g k h R (R ∩ X))).Fits (5*k+1) f at fit
    rw [Schedule.Fits] at fit
    obtain ⟨bag,i,j,_,left,right⟩ := fit
    have covered : B ⊆ xs.toFinset := hb.trans hd
    have bound : (listing xs B).length ≤ 5*k+1 := by
      rw [listed_length nd covered]
      have sub : B ⊆ (listing xs X).toFinset := by
        intro x hx
        apply List.mem_toFinset.mpr
        exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (covered hx),
          decide_eq_true (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hx))))⟩
      exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans bag)
    have unchanged : capBoundary xs k (listing xs B) = listing xs B := by
      rw [capBoundary,restore_set covered,List.take_of_length_le bound]
    have side : q.2 ⊆ D := by
      have hs := side_subset xs g k (listing xs D) (listing xs B)
      rw [restore_set hd] at hs
      exact hs
    have inL : L ⊆ D := Finset.union_subset side Finset.inter_subset_left
    have inR : R ⊆ D := Finset.union_subset
      (Finset.sdiff_subset.trans Finset.sdiff_subset) Finset.inter_subset_left
    constructor
    · simp only [children,unchanged,restore_set hd,restore_set covered]
      rfl
    · refine ⟨List.forall_mem_cons.mpr ⟨?_,List.forall_mem_cons.mpr
        ⟨?_,List.forall_mem_cons.mpr ⟨⟨⟨X,rfl⟩,bag⟩,tail⟩⟩⟩,saved⟩
      · exact ⟨by omega,inL.trans hd,Finset.inter_subset_left,shape.route l true,i,left⟩
      · exact ⟨by omega,inR.trans hd,Finset.inter_subset_left,shape.route l false,j,right⟩

theorem tick_spec (nd : xs.Nodup) (s : Stacks) (ok : Ready xs g k s) :
    tick xs g k w (encodeStacks xs s) = encodeStacks xs (step xs g k w s) ∧
      Ready xs g k (step xs g k w s) := by
  obtain ⟨a,z⟩ := s
  cases a with
  | nil => exact ⟨rfl,ok⟩
  | cons job t =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok.1
    cases job with
    | visit h D B H => exact visit_step xs g k w nd h D B H t z head tail ok.2
    | join b =>
      obtain ⟨named,small⟩ := head
      rcases z with _ | ⟨r,_ | ⟨l,z⟩⟩
      · exact ⟨rfl,ok⟩
      · exact ⟨rfl,ok⟩
      have rest := (List.forall_mem_cons.mp (List.forall_mem_cons.mp ok.2).2).2
      refine ⟨?_,tail,List.forall_mem_cons.mpr ⟨named,rest⟩⟩
      simp [tick,step,encodeStacks,encodeJob,joinCode,List.take_of_length_le small]

theorem simulate (nd : xs.Nodup) (s : Stacks) (ok : Ready xs g k s) (n : ℕ) :
    (tick xs g k w)^[n] (encodeStacks xs s) =
      encodeStacks xs ((step xs g k w)^[n] s) ∧ Ready xs g k ((step xs g k w)^[n] s) := by
  induction n with
  | zero => exact ⟨rfl,ok⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1]
    exact tick_spec xs g k w nd _ ih.2

end HasseJump.Frontier.Transfer.Traversal
