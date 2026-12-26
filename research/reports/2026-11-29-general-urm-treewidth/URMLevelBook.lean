import URMLevelSame

namespace URMForestLift.Reduction.Cut.Census
open Finset URMSignedRank.Fiber
open Summary.Bits.Program
variable {V X Y I : Type} [LinearOrder V]

/-- Label each occurrence, allowing a permutation of the enumeration.
Different occurrences must have different weak orders on U. The
mandatory ranks may be a strict subset of the represented orders. -/
def Book (U : Finset V) (need : Ranks V → Prop) (ok : X → Ranks V → Prop) (xs : List X) :=
  ∃ ds : List (X × Ranks V), (ds.map Prod.fst).Perm xs ∧
    ds.Pairwise (fun i j => ¬ Same U i.2 j.2) ∧
    (∀ i ∈ ds, ok i.1 i.2) ∧
    ∀ r, need r → ∃ i ∈ ds, Same U i.2 r

variable {U A : Finset V} {need ask : Ranks V → Prop}
    {ok : X → Ranks V → Prop} {out : Y → Ranks V → Prop} {xs ys : List X}

theorem Book.change (b : Book U need ok xs) (e : xs.Perm ys)
    {good : X → Ranks V → Prop} (lo : ∀ r, ask r → need r)
    (hi : ∀ x r, ok x r → good x r) : Book U ask good ys := by
  obtain ⟨ds,p,nd,h,c⟩ := b
  exact ⟨ds,p.trans e,nd,fun i hi' => hi _ _ (h i hi'),fun r hr => c r (lo r hr)⟩

theorem Book.perm (b : Book U need ok xs) (e : xs.Perm ys) : Book U need ok ys :=
  b.change e (fun _ h => h) (fun _ _ h => h)

theorem Book.empty (no : ∀ r, ¬ need r) : Book U need ok [] :=
  ⟨[],List.Perm.refl _,List.Pairwise.nil,by simp,fun r hr => (no r hr).elim⟩

theorem Book.one {x : X} {p : Ranks V} (h : ok x p)
    (only : ∀ r, need r → Same U p r) : Book U need ok [x] := by
  refine ⟨[(x,p)],List.Perm.refl _,by simp,?_,fun r hr => ⟨(x,p),by simp,only r hr⟩⟩
  intro i hi
  rw [List.mem_singleton] at hi
  subst i
  exact h

/-- Compose disjoint blocks. The separator only needs to distinguish
labels of different blocks, not outputs having the same bitmap. -/
theorem Book.blocks (ixs : List I) (f : I → List X) {rel : I → I → Prop}
    (nd : ixs.Pairwise rel) (tag : I → Ranks V → Prop)
    (sep : ∀ i ∈ ixs, ∀ j ∈ ixs, rel i j → ∀ p q, tag i p → tag j q → ¬ Same U p q)
    (cover : ∀ r, need r → ∃ i ∈ ixs, tag i r)
    (step : ∀ i ∈ ixs, Book U (fun r => need r ∧ tag i r)
      (fun x r => ok x r ∧ tag i r) (f i)) : Book U need ok (ixs.flatMap f) := by
  induction ixs generalizing need ok with
  | nil => exact Book.empty (fun r hr => by simpa using cover r hr)
  | cons i ixs ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp nd
    have tailMem (j) (hj : j ∈ ixs) := List.mem_cons_of_mem i hj
    obtain ⟨l,pl,nl,hl,cl⟩ := step i (by simp)
    have tail : Book U (fun r => need r ∧ ∃ j ∈ ixs, tag j r)
        (fun x r => ok x r ∧ ∃ j ∈ ixs, tag j r) (ixs.flatMap f) := by
      apply ih (need := fun r => need r ∧ ∃ j ∈ ixs, tag j r)
        (ok := fun x r => ok x r ∧ ∃ j ∈ ixs, tag j r) rest
        (fun j hj k hk => sep j (tailMem j hj) k (tailMem k hk))
        (fun _ h => h.2)
      intro j hj
      exact (step j (tailMem j hj)).change (List.Perm.refl _)
        (fun _ h => ⟨h.1.1,h.2⟩) (fun _ _ h => ⟨⟨h.1,j,hj,h.2⟩,h.2⟩)
    obtain ⟨r,pr,nr,hr,cr⟩ := tail
    rw [List.flatMap_cons]
    refine ⟨l ++ r,by rw [List.map_append]; exact pl.append pr,
      List.pairwise_append.mpr ⟨nl,nr,?_⟩,?_,?_⟩
    · intro x hx y hy
      obtain ⟨j,hj,t⟩ := (hr y hy).2
      exact sep i (by simp) j (tailMem j hj) (before j hj) _ _ (hl x hx).2 t
    · intro x hx
      exact (List.mem_append.mp hx).elim (fun h => (hl x h).1) (fun h => (hr x h).1)
    · intro p hp
      obtain ⟨j,hj,t⟩ := cover p hp
      rcases List.mem_cons.mp hj with rfl|h
      · obtain ⟨x,hx,s⟩ := cl p ⟨hp,t⟩
        exact ⟨x,List.mem_append.mpr (.inl hx),s⟩
      · obtain ⟨x,hx,s⟩ := cr p ⟨hp,j,h,t⟩
        exact ⟨x,List.mem_append.mpr (.inr hx),s⟩

theorem Book.bind (b : Book A ask ok xs) (sub : A ⊆ U) (lo : ∀ r, need r → ask r)
    (f : X → List Y)
    (step : ∀ x ∈ xs, ∀ p, ok x p → Book U (fun r => need r ∧ Same A p r)
      (fun y r => out y r ∧ Same A p r) (f x)) :
    Book U need out (xs.flatMap f) := by
  obtain ⟨ds,perm,nd,h,c⟩ := b
  refine Book.perm ?_ (Blocks.transport perm f)
  rw [Bundle.after_map]
  refine Book.blocks ds (fun i => f i.1) nd (fun i r => Same A i.2 r) ?_
    (fun r hr => c r (lo r hr)) ?_
  · exact fun _ _ _ _ ne _ _ a d e => ne ((a.trans (e.sub sub)).trans d.symm)
  · exact fun i hi => step i.1 (perm.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)) i.2 (h i hi)

end URMForestLift.Reduction.Cut.Census
#print axioms URMForestLift.Reduction.Cut.Census.Book.change
#print axioms URMForestLift.Reduction.Cut.Census.Book.perm
#print axioms URMForestLift.Reduction.Cut.Census.Book.empty
#print axioms URMForestLift.Reduction.Cut.Census.Book.one
#print axioms URMForestLift.Reduction.Cut.Census.Book.blocks
#print axioms URMForestLift.Reduction.Cut.Census.Book.bind
