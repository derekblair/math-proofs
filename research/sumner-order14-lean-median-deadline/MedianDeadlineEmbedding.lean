import MedianSplitEmbedding

namespace SumnerMedian

variable {P I V : Type*} [DecidableEq V]

theorem embedFromMedianDeadlines
    (C : I → Type*) [∀ i, Fintype (C i)]
    (pArc : P → P → Prop) (cArc : ∀ i, C i → C i → Prop)
    (atSpine : I → P) (root : ∀ i, C i) (dir : I → Direction)
    (arc : V → V → Bool) (spine : P → V)
    (left middle right : List V) (pre post : P → List V)
    (position : ∀ p, middle = pre p ++ spine p :: post p)
    (nd : (left ++ middle ++ right).Nodup)
    (opt : ∀ u, (left ++ middle ++ right).Perm u →
      score arc u ≤ score arc (left ++ middle ++ right))
    (orient : ∀ {x y}, x ≠ y → arc x y = !(arc y x))
    (need : I → ℕ) (L R : List I) (ndL : L.Nodup) (ndR : R.Nodup)
    (coverL : ∀ i, dir i = .inward → i ∈ L)
    (coverR : ∀ i, dir i = .outward → i ∈ R)
    (spineInj : Function.Injective spine)
    (spineArcs : ∀ x y, pArc x y → arc (spine x) (spine y) = true)
    (deadlineL : Deadline (fun i => Fintype.card (C i)) need
      (fun i => (pre (atSpine i)).length) left.length 0 L)
    (deadlineR : Deadline (fun i => Fintype.card (C i)) need
      (fun i => (post (atSpine i)).length) right.length 0 R)
    (localFit : ∀ i (q : Finset V), need i ≤ q.card →
      ∃ f : C i → V, Function.Injective f ∧ (∀ x, f x ∈ q) ∧
        ∀ x y, cArc i x y → arc (f x) (f y) = true) :
    ∃ f : PatternVertex C (P := P) → V, Function.Injective f ∧
      (∀ x y, PatternArc C pArc cArc atSpine root dir x y → arc (f x) (f y) = true) ∧
      ∀ x, f (.inl x) = spine x := by
  have leftMid := nd.of_append_left
  have ld : left.Nodup := leftMid.of_append_left
  have rd : right.Nodup := nd.of_append_right
  have apart : Disjoint left.toFinset right.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact List.disjoint_left.mp nd.disjoint (List.mem_append_left _ (List.mem_toFinset.mp hx))
      (List.mem_toFinset.mp hy)
  have sm (p : P) : spine p ∈ middle := by rw [position p]; simp
  have sl (p : P) : spine p ∉ left.toFinset := fun e =>
    List.disjoint_left.mp leftMid.disjoint (List.mem_toFinset.mp e) (sm p)
  have sr (p : P) : spine p ∉ right.toFinset := fun e =>
    List.disjoint_left.mp nd.disjoint (List.mem_append_right _ (sm p)) (List.mem_toFinset.mp e)
  have bl := deadlineToBudget (fun i => StemPool arc left.toFinset .inward (spine (atSpine i)))
    (fun i => Fintype.card (C i)) need (fun i => (pre (atSpine i)).length)
    left.length 0 L deadlineL (by
      intro i _ u h
      let p := atSpine i
      have split : left ++ middle ++ right = [] ++ ((left ++ pre p) ++ [spine p]) ++ (post p ++ right) := by
        rw [position p]
        simp [List.append_assoc]
      have nn : ((left ++ pre p) ++ [spine p]).Nodup := by
        have hnd := nd
        rw [split] at hnd
        exact hnd.of_append_left
      apply leftStemCapacity arc (left ++ middle ++ right) [] left (pre p) (post p ++ right)
        (spine p) split opt ld _ u (need i) h
      intro x hx
      apply orient
      intro e
      subst x
      exact List.disjoint_left.mp nn.disjoint hx (by simp))
  have br := deadlineToBudget (fun i => StemPool arc right.toFinset .outward (spine (atSpine i)))
    (fun i => Fintype.card (C i)) need (fun i => (post (atSpine i)).length)
    right.length 0 R deadlineR (by
      intro i _ u h
      let p := atSpine i
      have split : left ++ middle ++ right = (left ++ pre p) ++ (spine p :: (post p ++ right)) ++ [] := by
        rw [position p]
        simp [List.append_assoc]
      have nn : (spine p :: (post p ++ right)).Nodup := by
        have hnd := nd
        rw [split] at hnd
        exact hnd.of_append_left.of_append_right
      apply rightStemCapacity arc (left ++ middle ++ right) (left ++ pre p) (post p) right []
        (spine p) split opt rd _ u (need i) h
      intro x hx
      apply orient
      intro e
      subst x
      exact (List.nodup_cons.mp nn).1 hx)
  exact embedSplitBranchBudgets C pArc cArc atSpine root dir arc spine left.toFinset right.toFinset
    need L R ndL ndR coverL coverR apart sl sr spineInj spineArcs bl br localFit

theorem exactHostSplit {X : Type*} (l : List X) (a b c : ℕ)
    (h : l.length = a+b+c) :
    ∃ left mid right, l = left ++ mid ++ right ∧
      left.length = a ∧ mid.length = b ∧ right.length = c := by
  let left := l.take a
  let rem := l.drop a
  let mid := rem.take b
  let right := rem.drop b
  have hleft : left.length = a := by
    simp only [left, List.length_take]
    omega
  have hrem : rem.length = b+c := by
    simp only [rem, List.length_drop]
    omega
  have hmid : mid.length = b := by
    simp only [mid, List.length_take]
    omega
  have hright : right.length = c := by
    simp only [right, List.length_drop]
    omega
  refine ⟨left,mid,right,?_,hleft,hmid,hright⟩
  rw [List.append_assoc]
  have h₁ : left ++ rem = l := List.take_append_drop a l
  have h₂ : mid ++ right = rem := List.take_append_drop b rem
  rw [h₂,h₁]

#print axioms exactHostSplit
#print axioms embedFromMedianDeadlines
end SumnerMedian
