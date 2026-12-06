import Core

namespace NineDag

theorem checkedNode {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n) : checkNode D i n = true := by
  obtain ⟨hi,_⟩ := Array.getElem?_eq_some_iff.mp hn
  have H := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 i (List.mem_range.mpr hi)
  rw [hn] at H
  exact H

theorem edgesSound {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n) {j : Nat} (hj : j ∈ n.kids) :
    ∃ target, D[j]? = some target ∧ n.rank < target.rank := by
  have H := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp (checkedNode h hn)).1).1 j hj
  cases hz : D[j]? with
  | none => simp [hz] at H
  | some z =>
    exact ⟨z,rfl,of_decide_eq_true (by simpa [hz] using H)⟩

theorem parentsSound {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n) (hi : i ≠ 0) :
    ∃ p k q, n.parent = some (p,k) ∧ D[p]? = some q ∧
       q.kids[k]? = some i ∧ q.rank < n.rank := by
  have H := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (checkedNode h hn)).1).2
  cases i with
  | zero => contradiction
  | succ i =>
    cases hz : n.parent with
    | none => simp [hz] at H
    | some pk =>
      obtain ⟨p,k⟩ := pk
      cases hp : D[p]? with
      | none => simp [hz,hp] at H
      | some q =>
        simp [hz,hp, Bool.and_eq_true,beq_iff_eq] at H
        exact ⟨p,k,q,rfl,hp,H.2,H.1⟩

inductive Reach (D : Dag) : Nat → Prop where
  | root : D[0]?.isSome = true → Reach D 0
  | step {i j n} : Reach D i → D[i]? = some n → j ∈ n.kids → Reach D j

theorem allReachable {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n) : Reach D i := by
  suffices claim : ∀ r i n, n.rank = r → D[i]? = some n → Reach D i from
    claim n.rank i n rfl hn
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i n nr hni
    by_cases hi : i = 0
    · subst i
      exact Reach.root (by simp [hni])
    · obtain ⟨p,k,q,_,hq,hkid,hqLt⟩ := parentsSound h hni hi
      obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp hkid
      have hp := ih q.rank (by rwa [nr] at hqLt) p q rfl hq
      exact Reach.step hp hq (List.mem_of_getElem he)

theorem onlyInBounds {D : Dag} (h : checkDag D = true)
    {i : Nat} (hi : Reach D i) : i < D.size := by
  induction hi with
  | root h0 =>
    exact of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
  | step _ hn hj _ =>
    obtain ⟨_,ht,_⟩ := edgesSound h hn hj
    exact (Array.getElem?_eq_some_iff.mp ht).choose

theorem reach_iff {D : Dag} (h : checkDag D = true) (i : Nat) :
    Reach D i ↔ i < D.size := by
  exact ⟨onlyInBounds h, fun hi => allReachable h (Array.getElem?_eq_getElem hi)⟩

theorem profilesSound {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n) :
    (∀ P, n.profile = some P → checkProfile P n.kids = true) ∧
    (n.profile = none → n.kids = []) := by
  have H := ((Bool.and_eq_true _ _).mp (checkedNode h hn)).2
  constructor
  · intro P hp
    simpa only [hp] using H
  · intro hp
    simpa [hp] using H

private theorem orderedPairs_get {α : Type} (xs : List α) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    (xs[i], xs[j]) ∈ orderedPairs xs := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x ys ih =>
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j < ys.length := by simpa using hj
        apply List.mem_append_left
        apply List.mem_map.mpr
        exact ⟨ys[j],List.getElem_mem hj',rfl⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hi' : i < ys.length := by simpa using hi
        have hj' : j < ys.length := by simpa using hj
        apply List.mem_append_right
        exact ih i j hi' hj' (by omega)

theorem mem_insertKey (x r : Row) (rs : List Row) :
    x ∈ insertKey r rs ↔ x = r ∨ x ∈ rs := by
  induction rs with
  | nil => simp [insertKey]
  | cons k ks ih =>
    simp only [insertKey,beq_iff_eq]
    split
    · rename_i h
      subst k
      simp
    · split
      · simp
      · simp only [List.mem_cons,ih]
        exact or_left_comm

theorem mem_computedKeys (P : Profile) (r : Row) :
    r ∈ computedKeys P ↔ r ∈ sameSiteRows P := by
  unfold computedKeys
  induction sameSiteRows P with
  | nil => rfl
  | cons x xs ih =>
    simp [mem_insertKey,ih]

theorem checked_keys {P : Profile} {kids : List Nat}
    (h : checkProfile P kids = true) :
    P.keys = computedKeys P ∧ P.keys.length = kids.length := by
  simp only [checkProfile,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.2,h.1.1.2⟩

theorem every_collision_key {P : Profile} {kids : List Nat}
    (h : checkProfile P kids = true) (i j : Nat)
    (hi : i < (prefixes P).length) (hj : j < (prefixes P).length) (hij : i < j)
    (hs : ((prefixes P)[i]).1 = ((prefixes P)[j]).1) :
    canon (rowDiff ((prefixes P)[i]).2 ((prefixes P)[j]).2) ∈ P.keys := by
  rw [(checked_keys h).1,mem_computedKeys]
  apply List.mem_filterMap.mpr
  exact ⟨_,orderedPairs_get _ i j hi hj hij,by simp [hs]⟩

/-- Every key in the exact local clash set has a raw child at its canonical slot;
    every raw child points to a present, higher-ranked node designated in the DAG. -/
theorem branchSound {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n)
    {P : Profile} (hp : n.profile = some P) (r : Row) :
    r ∈ sameSiteRows P ↔
    ∃ (k j : Nat) (target : Node), P.keys[k]? = some r ∧ n.kids[k]? = some j ∧
      D[j]? = some target ∧ n.rank < target.rank := by
  have HC := checked_keys ((profilesSound h hn).1 P hp)
  constructor
  · intro hr
    obtain ⟨k,hk,hev⟩ := List.mem_iff_getElem.mp (by
      rw [HC.1,mem_computedKeys]
      exact hr : r ∈ P.keys)
    have hk' : k < n.kids.length := HC.2 ▸ hk
    obtain ⟨target,ht,hrank⟩ := edgesSound h hn (List.getElem_mem hk')
    exact ⟨k,n.kids[k],target,List.getElem?_eq_some_iff.mpr ⟨hk,hev⟩,
      List.getElem?_eq_some_iff.mpr ⟨hk',rfl⟩,ht,hrank⟩
  · rintro ⟨k,_,_,hk,_,_,_⟩
    obtain ⟨_,he⟩ := List.getElem?_eq_some_iff.mp hk
    have hm := List.mem_of_getElem he
    rwa [HC.1,mem_computedKeys] at hm

/-- Every raw fork slot has a key from the recomputed same-site pair set. -/
theorem every_raw_slot {D : Dag} (h : checkDag D = true)
    {i : Nat} {n : Node} (hn : D[i]? = some n)
    {P : Profile} (hp : n.profile = some P)
    {k j : Nat} (hk : n.kids[k]? = some j) :
    ∃ r, P.keys[k]? = some r ∧ r ∈ sameSiteRows P := by
  have hpack := checked_keys ((profilesSound h hn).1 P hp)
  obtain ⟨hk',_⟩ := List.getElem?_eq_some_iff.mp hk
  have hl : k < P.keys.length := by rw [hpack.2]; exact hk'
  refine ⟨P.keys[k],List.getElem?_eq_some_iff.mpr ⟨hl,rfl⟩,?_⟩
  let r : Row := P.keys[k]
  have H : r ∈ P.keys := List.getElem_mem hl
  apply (mem_computedKeys P r).mp
  exact Eq.mp (congrArg (fun L : List Row => r ∈ L) hpack.1) H

private theorem member_le_maxRank (n : Node) (l : List Node) (hn : n ∈ l) :
    n.rank ≤ l.foldr (fun z r => max z.rank r) 0 := by
  induction l with
  | nil => simp at hn
  | cons z zs ih =>
    rcases List.mem_cons.mp hn with q | q
    · subst z
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih q) (Nat.le_max_right _ _)

def rankBound (D : Dag) : Nat :=
  D.toList.foldr (fun z r => max z.rank r) 0 + 1

theorem rankLtBound {D : Dag} {i : Nat} {n : Node} (hn : D[i]? = some n) :
    n.rank < rankBound D := by
  obtain ⟨hi,he⟩ := Array.getElem?_eq_some_iff.mp hn
  have he' : D.toList[i]'(by simpa using hi) = n := by
    rw [Array.getElem_toList, he]
  have H := member_le_maxRank n D.toList (List.mem_of_getElem he')
  unfold rankBound
  omega

/-- Generic bottom-up induction on an actual checked chart. The client
supplies only the local rule; it cannot omit a raw reachable child. -/
theorem bottomUp {D : Dag} (h : checkDag D = true) (Good : Nat → Prop)
    (rule : ∀ i n, D[i]? = some n → (∀ j, j ∈ n.kids → Good j) → Good i)
    {i : Nat} {n : Node} (hn : D[i]? = some n) : Good i := by
  suffices goal : ∀ m i n, rankBound D - n.rank = m → D[i]? = some n → Good i from
    goal _ i n rfl hn
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro i n hm hn
    apply rule i n hn
    intro j hj
    obtain ⟨q,hq,hlt⟩ := edgesSound h hn hj
    apply ih (rankBound D - q.rank) _ j q rfl hq
    rw [← hm]
    exact Nat.sub_lt_sub_left (rankLtBound hn) hlt

theorem canon_sign (r : Row) : canon r = r ∨ canon r = rowNeg r := by
  unfold canon
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem computed_key_nonzero {P : Profile} {kids : List Nat} {r : Row}
    (h : checkProfile P kids = true) (hr : r ∈ sameSiteRows P) :
    ∃ x ∈ r, x ≠ 0 := by
  have hr' : r ∈ P.keys := by
    rw [(checked_keys h).1, mem_computedKeys]
    exact hr
  simp only [checkProfile,Bool.and_eq_true,beq_iff_eq] at h
  have H := List.all_eq_true.mp h.1.2 r hr'
  obtain ⟨x,hx,hx0⟩ := List.any_eq_true.mp H
  exact ⟨x,hx,by simpa using hx0⟩

#print axioms reach_iff
#print axioms every_collision_key
#print axioms branchSound
#print axioms every_raw_slot
#print axioms bottomUp
#print axioms computed_key_nonzero

end NineDag
