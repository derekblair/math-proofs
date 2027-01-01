import MathProofs.Erdos151.RamseyLeafRows
import MathProofs.Erdos151.RamseyRowCheck

/-! Enlarge each row independently while preserving membership of
the distinguished vertex. Bit zero of its tag marks this vertex.
All other bits record the independent sixes missed by the row. -/
open Finset
namespace Erdos151.MarkSums.TripleBlocks
open ActiveCuts ActiveCuts.RowMasks

def leafPool (q : ℕ) (g : List ℕ) : List ℕ :=
  (rows g).flatMap fun t => t.1 :: (if t.1.testBit q then [t.1 ^^^ 2^q] else [])

def leafTag (q a : ℕ) (ts : List (ℕ × ℕ)) : ℕ :=
  (signature a ts <<< 1) ||| (if a.testBit q then 1 else 0)

def leafTags (q : ℕ) (g : List ℕ) : List ℕ :=
  (leafPool q g).map fun a => leafTag q a (rows g)

def leafCheckAt (q : ℕ) (g : List ℕ) : Bool :=
  let xs := leafTags q g
  (xs.all fun a => a != 0) && excludes 4 xs

def leafDegree (q : ℕ) (g : List ℕ) : ℕ :=
  ((range g.length).filter fun j => (g.getD q 0).testBit j = true).card

def leafCheck (g : List ℕ) : Bool :=
  (List.range g.length).all fun q => if leafDegree q g = 4 then leafCheckAt q g else true

private theorem leaf_hit {q a b : ℕ} {ts : List (ℕ × ℕ)}
    (hit : leafTag q a ts &&& leafTag q b ts ≠ 0) :
    (a.testBit q = true ∧ b.testBit q = true) ∨ signature a ts &&& signature b ts ≠ 0 := by
  obtain ⟨l,p⟩ := Nat.exists_testBit_of_ne_zero hit
  rw [Nat.testBit_and,Bool.and_eq_true] at p
  cases l with
  | zero =>
    have head (x) (h : (leafTag q x ts).testBit 0 = true) : x.testBit q = true := by
      by_contra no
      rw [leafTag,if_neg no,Nat.testBit_or,Nat.testBit_shiftLeft] at h
      simp at h
    exact .inl ⟨head a p.1,head b p.2⟩
  | succ i =>
    have one (j : ℕ) : (1 : ℕ).testBit j = decide (0 = j) := Nat.testBit_two_pow (n := 0) (m := j)
    have tail (x) (h : (leafTag q x ts).testBit (i+1) = true) :
        (signature x ts).testBit i = true := by
      by_cases mark : x.testBit q = true
      · rw [leafTag,if_pos mark,Nat.testBit_or,Nat.testBit_shiftLeft,one] at h
        simpa using h
      rw [leafTag,if_neg mark,Nat.testBit_or,Nat.testBit_shiftLeft] at h
      simpa using h
    right
    intro eq
    have bit : (signature a ts &&& signature b ts).testBit i = true := by
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨tail a p.1,tail b p.2⟩
    simp [eq] at bit

noncomputable section
open scoped Classical
variable {A : SimpleGraph Point} {H R : Finset Point} {x : Point} {g : List ℕ} {f : ℕ → Point}

private theorem leaf_degree (r : Layout A H g f) {q : ℕ} (hq : q < g.length) :
    leafDegree q g = (neighborsIn A H (f q)).card := by
  have inj : Set.InjOn f ↑(range g.length) :=
    fun i a j b => r.inj i (mem_range.mp a) j (mem_range.mp b)
  have full : (range g.length).image f = H := by
    refine Subset.antisymm (image_subset_iff.mpr (fun i u => r.point i (mem_range.mp u))) ?_
    intro y u
    obtain ⟨i,a,e⟩ := r.onto y u
    exact mem_image.mpr ⟨i,mem_range.mpr a,e⟩
  rw [leafDegree,neighborsIn,← full,filter_image,card_image_of_injOn (inj.mono (filter_subset _ _))]
  exact congrArg card (filter_congr (fun j v => r.edge q hq j (mem_range.mp v)))

private theorem leaf_enlarge (r : Layout A H g f) {q : ℕ} (hq : q < g.length)
    (row : R ⊆ H ∧ Independent A R) :
    ∃ (a : ℕ) (J : Finset Point), a ∈ leafPool q g ∧ R ⊆ J ∧ Codes f g.length a J ∧
      (a.testBit q = true → f q ∈ R) := by
  obtain ⟨J,bigger,mx⟩ := exists_maximal_ge_of_wellFoundedGT
    (fun I : Finset Point => I ⊆ H ∧ Independent A I) R row
  have sub : R ⊆ J := bigger
  obtain ⟨t,m,c⟩ := r.complete (J := J) mx
  by_cases keep : t.1.testBit q = true → f q ∈ R
  · exact ⟨t.1,J,List.mem_flatMap.mpr ⟨t,m,List.mem_cons_self ..⟩,sub,c,keep⟩
  have bit : t.1.testBit q = true := by
    by_contra no
    exact keep (fun h => (no h).elim)
  have out : f q ∉ R := fun h => keep (fun _ => h)
  refine ⟨t.1 ^^^ 2^q,J.erase (f q),List.mem_flatMap.mpr ⟨t,m,?_⟩,?_,?_,?_⟩
  · simp [bit]
  · intro u i
    exact mem_erase.mpr ⟨by rintro rfl; exact out i,sub i⟩
  · intro i hi
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases eq : q = i
    · subst i
      simp [bit]
    have ne : f i ≠ f q := fun h => eq (r.inj q hq i hi h.symm)
    simp [eq,ne,c i hi]
  simp [Nat.testBit_xor,Nat.testBit_two_pow,bit]

theorem LeafRows.reject (p : LeafRows A H x) (r : Layout A H g f)
    (ok : leafCheck g = true) : False := by
  obtain ⟨q,hq,root⟩ := r.onto x p.center
  subst x
  obtain ⟨D,R,size,well,few,miss⟩ := p.rows
  unfold leafCheck at ok
  have rest : leafCheckAt q g = true := by
    simpa only [if_pos ((leaf_degree r hq).trans p.degree)] using
      List.all_eq_true.mp ok q (List.mem_range.mpr hq)
  change (((leafTags q g).all fun a => a != 0) && excludes 4 (leafTags q g)) = true at rest
  obtain ⟨nz,safe⟩ := Bool.and_eq_true_iff.mp rest
  have encode (d) (i : d ∈ D) := leaf_enlarge r hq (well d i)
  choose! a J good using encode
  let w := fun d => leafTag q (a d) (rows g)
  have present (d) (i : d ∈ D) : w d ∈ leafTags q g :=
    List.mem_map.mpr ⟨a d,(good d i).1,rfl⟩
  have apart (d) (i : d ∈ D) (e) (j : e ∈ D) (ne : d ≠ e) : w d &&& w e = 0 := by
    by_contra hit
    obtain ⟨_,sd,cd,xd⟩ := good d i
    obtain ⟨_,se,ce,xe⟩ := good e j
    rcases leaf_hit (q := q) (a := a d) (b := a e) (ts := rows g) hit with both|meet
    · exact ne (card_le_one_iff.mp few (mem_filter.mpr ⟨i,xd both.1⟩)
        (mem_filter.mpr ⟨j,xe both.2⟩))
    obtain ⟨I,sub,num,ind,disj⟩ := r.common cd ce meet
    obtain ⟨u,v⟩ := disjoint_union_right.mp disj
    exact ne (card_le_one_iff.mp (miss I sub ind num)
      (mem_filter.mpr ⟨i,Disjoint.mono_right sd u⟩)
      (mem_filter.mpr ⟨j,Disjoint.mono_right se v⟩))
  have inj : Set.InjOn w ↑D := by
    intro d i e j eq
    by_contra ne
    have zero := apart d i e j ne
    rw [eq,Nat.and_self] at zero
    have nonzero : w e ≠ 0 := by simpa using List.all_eq_true.mp nz _ (present e j)
    exact nonzero zero
  apply excludes_sound (D := D.image w) safe ((card_image_of_injOn inj).trans size)
  · intro y i
    obtain ⟨d,u,rfl⟩ := mem_image.mp i
    exact present d u
  intro y i z j ne
  obtain ⟨d,u,rfl⟩ := mem_image.mp i
  obtain ⟨e,v,rfl⟩ := mem_image.mp j
  exact apart d u e v (fun eq => ne (congrArg w eq))

end
end Erdos151.MarkSums.TripleBlocks
