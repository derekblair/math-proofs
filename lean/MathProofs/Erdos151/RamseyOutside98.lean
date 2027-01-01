import MathProofs.Erdos151.RamseyCover98

/-! A 25/67 cut at 129 edges or more has at least 54 entries in its
eight rows. Enlarging preserves all miss bounds and leaves total
deficit from seven at most two. Search the maximal rows once, placing
the full sevens first. An empty search proves exclusion at all three
budgets, with optional pruning by the six-witness certificates. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Outside98
open Peel98

def deficit (tag : ℕ → ℕ) (z : ℕ × ℕ) : Pick := ⟨z.1,7-z.2,tag z.1⟩

def signature7 (g : List ℕ) (x : ℕ) : ℕ := signatureAt 7 x (largest g 7)

def full (g : List ℕ) := (rows g).map (deficit (signature7 g))

def reduced (g : List ℕ) (tag : ℕ → ℕ) (keep : List ℕ) :=
  ((rows g).filter fun z => keep.contains z.1).map (deficit tag)

def EmptyOn (g : List ℕ) (pool : List Pick) : Prop :=
  ∀ xs ∈ within 8 2 pool, respects g 7 xs ≠ true

def Negative (g : List ℕ) : Prop :=
  ∀ xs ∈ within 8 2 (full g), xs.Pairwise (Apart (signature7 g)) → respects g 7 xs ≠ true

variable {g keep : List ℕ} {tag : ℕ → ℕ} {ps : Peel98.Steps} {pool : List Pick}
    {tests : List (ℕ × ℕ)} {lo hi : ℕ}

theorem of_full (ok : EmptyOn g (full g)) : Negative g := fun xs m _ => ok xs m

theorem of_sweep
    (sig : ∀ x ∈ (rows g).map Prod.fst, signatureAt 7 x (largest g 7) = tag x)
    (order : arrange 25 (ps.map Prod.fst ++ keep) = (rows g).map Prod.fst)
    (ok : sweep tag keep ps = true)
    (small : EmptyOn g (reduced g tag keep)) : Negative g := by
  intro xs m sep
  obtain ⟨len,mem⟩ := within_members m
  have sub : xs ⊆ (rows g).map Prod.fst := by
    intro x i
    obtain ⟨p,j,rfl⟩ := mem x i
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp j
    exact List.mem_map.mpr ⟨z,u,rfl⟩
  have eq (x) (i : x ∈ xs) : signature7 g x = tag x := sig x (sub i)
  have pairs : xs.Pairwise (Apart tag) := by
    refine sep.imp_of_mem ?_
    intro a b i j h
    unfold Apart at h ⊢
    rwa [eq a i,eq b j] at h
  have live := Peel98.restrict len pairs (fun _ i => Peel98.subset 25 _ (order.symm ▸ sub i)) ok
  apply small xs
  apply within_shrink m
  intro p j i
  obtain ⟨z,u,rfl⟩ := List.mem_map.mp j
  refine List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨u,List.contains_iff_mem.mpr (live i)⟩,?_⟩
  simp only [deficit,eq z.1 i]

/-- Test just a chosen set of misses on one interval of first masks.
All suffixes retain the entire compatible pool, including repetitions. -/
def segment (pool : List Pick) (lo hi : ℕ) (tests : List (ℕ × ℕ)) :=
  let first := pool.filter fun x => decide (lo ≤ x.bits ∧ (hi = 0 ∨ x.bits < hi))
  (first.flatMap fun x =>
    if 8*x.size ≤ 2 then
      (within 7 (2-x.size) (pool.filter (follows x))).map (x.bits :: ·)
    else []).filter (passes tests 7)

theorem interval (valid : validTests g tests = true) (ok : segment pool lo hi tests = []) :
    Between (within 8 2 pool) (fun xs => respects g 7 xs ≠ true) lo hi := by
  intro xs m left right pass
  rw [within,List.mem_flatMap] at m
  obtain ⟨x,i,tail⟩ := m
  suffices xs ∈ segment pool lo hi tests by rw [ok] at this; exact List.not_mem_nil this
  apply List.mem_filter.mpr
  refine ⟨List.mem_flatMap.mpr ⟨x,?_,tail⟩,?_⟩
  · split at tail
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
      exact List.mem_filter.mpr ⟨i,decide_eq_true ⟨left,right⟩⟩
    exact (List.not_mem_nil tail).elim
  apply List.all_eq_true.mpr
  intro z j
  exact List.all_eq_true.mp pass z (of_decide_eq_true (List.all_eq_true.mp valid z j))

theorem of_intervals
    (ok : Between (within 8 2 pool) (fun xs => respects g 7 xs ≠ true) 0 0) :
    EmptyOn g pool := fun xs i => ok xs i (Nat.zero_le _) (.inl rfl)

noncomputable section
open scoped Classical

theorem Negative.absent {V : Type*} [Fintype V] {A : SimpleGraph V} {S : Finset V}
    {v : V} {f : ℕ → V} (no : Negative g) (h : Thin A S 8) (m : v ∈ S)
    (r : Layout A (dual A S v) g f) (deg : (neighborsIn A S v).card = 8)
    (many : mass A (dual A S v) + 124 ≤ mass A S) : False := by
  choose! z mem cover _ using row_choice h m r true
  let p := fun w => deficit (signature7 g) (z w)
  let mask := fun w => (p w).bits
  have enc : CoversRows A S v g f mask := cover
  have one (w) (i : w ∈ neighborsIn A S v) :
      (p w).size + (neighborsIn A S w).card ≤ 8 := by
    obtain ⟨T,_,_,sz,code⟩ := r.sound (mem w i)
    obtain ⟨J,sub,c⟩ := cover w i
    have inc : neighborsIn A (dual A S v) w ⊆ T := by
      intro x j
      obtain ⟨a,t,rfl⟩ := r.onto x (mem_neighbors.mp j).1
      exact (code a t).mp ((c a t).mpr (sub j))
    have := card_le_card inc
    have := h.row_size m i
    have := h.deg (mem_neighbors.mp i).1
    change 7-(z w).2 + _ ≤ _
    omega
  have sum : (∑ w ∈ neighborsIn A S v, (p w).size) ≤ 2 := by
    have le := sum_le_sum one
    rw [sum_add_distrib,← rowsum,sum_const,smul_eq_mul,deg] at le
    have := h.mass_split m
    omega
  obtain ⟨ws,nd,allW,hit⟩ := chooseRows_complete p deg rfl
    (k := 7) (pool := full g) (fun w i => List.mem_map.mpr ⟨z w,mem w i,rfl⟩)
    (fun w _ => Nat.sub_le 7 (z w).2) (disjoint_hits h m r enc)
  have inside (x) (i : x ∈ ws) : x ∈ neighborsIn A S v := by
    rw [← allW]
    exact List.mem_toFinset.mpr i
  refine no (ws.map mask) (within_of_exact hit sum) ?_ (respects_rows h m r enc nd allW)
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem
    (fun {a b} i j => disjoint_hits h m r enc a (inside a i) b (inside b j)) nd

theorem cover {outside : Family}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : ∀ g ∈ outside, Negative g) : Cover67 := by
  intro lo hi X r v deg cut
  have h := r.thin34
  have size := dual_size (G := r.graph) (mem_univ v)
  rw [card_univ,Fintype.card_fin] at size
  obtain ⟨g,i,f,layout⟩ := known (h.away (mem_univ v)) (by omega) cut
  rcases List.mem_append.mp i with before|after
  · have := floor h (by simp)
    exact ((negative g before).absent h (mem_univ v) layout deg (by omega)).elim
  obtain ⟨c,m,rfl⟩ := List.mem_map.mp after
  exact ⟨_,_,layout,covered_of_listed m (List.all_eq_true.mp positive _ m)⟩

theorem copy {outside : Family}
    (floor : Floor (Fin 34) 8 34 129)
    (known : Known (Fin 34) 7 25 67 (outside ++ catalogue.map Prod.fst))
    (negative : ∀ g ∈ outside, Negative g)
    {lo hi : ℕ} {X : Fin 34 → Finset (Fin 34)} (r : ResidualGraph lo hi X) (v : Fin 34)
    (cut : (neighborsIn r.graph univ v).card = 8 ∧ mass r.graph (dual r.graph univ v) = 134) :
    Contains34 X :=
  from_cover (cover floor known negative) r v cut

end
end Erdos151.ActiveCuts.RowMasks.CutSearch.Positive97.Outside98
