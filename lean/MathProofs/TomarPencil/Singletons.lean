import MathProofs.TomarPencil.PlacementOrder

/-! Complete the layout by filling the still vacant positions, counting
both copies if the two zeros of a cell are singletons. -/
namespace TomarPencil
open Tiles Finset
namespace Tiles

def vacancies (t : List ℕ) := nine.flatMap fun i => List.replicate (2 - uses t i) i
def fill (t : List ℕ) := t ++ (vacancies t).map fun i => 2^i.val

theorem vacancies_count (t) (i : Cell) : (vacancies t).count i = 2 - uses t i := by
  fin_cases i <;> simp [vacancies,nine,List.count_replicate]

end Tiles

namespace Board.Numbered
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
  {B : Board P L} {s : Columns.TypeCode} (N : B.Numbered (profile s)) {p : Fin 3} {x : Cell}

omit [DecidableEq L] in
theorem nine_perm : (nine.map N.zero).Perm B.Z.toList := by
  apply (List.perm_ext_iff_of_nodup (nine_nd.map N.inj) (nodup_toList _)).mpr
  intro z
  simp only [List.mem_map,nine_mem,true_and,mem_toList,N.range]

theorem singletons (h : B.Sieved) (V : B.View (N.packet p) (N.zero x)) :
    ∃ g : Cell → Cell, ∀ z ∈ pile (profile s) p 2, ∀ i, g z = i ↔ N.zero z ∈ B.ends (V.cell i) := by
  have single (z) : ∃ j : Cell, z ∈ pile (profile s) p 2 →
      ∀ i, j = i ↔ N.zero z ∈ B.ends (V.cell i) := by
    by_cases e : z ∈ pile (profile s) p 2
    · have t := h.degree_eq (N.packet p) _ (N.mem z)
      rw [N.col,in_pile.mp e] at t
      obtain ⟨l,r⟩ := card_eq_one.mp
        (show (B.incident (N.zero z) (N.packet p)).card = 1 from Nat.add_right_cancel t)
      have k : l ∈ B.incident (N.zero z) (N.packet p) := by rw [r]; simp
      obtain ⟨j,_,rfl⟩ := mem_image.mp (V.grid ▸ (mem_filter.mp k).1 : l ∈ univ.image V.cell)
      refine ⟨j,fun _ i => ?_⟩
      have v : V.cell i ∈ B.incident (N.zero z) (N.packet p) ↔ N.zero z ∈ B.ends (V.cell i) :=
        ⟨fun w => (mem_filter.mp w).2,fun w => mem_filter.mpr ⟨V.mem _,w⟩⟩
      rw [← v,r,mem_singleton,V.inj.eq_iff,eq_comm]
    exact ⟨0,fun k => (e k).elim⟩
  choose g hg using single
  exact ⟨g,hg⟩

theorem filled (h : B.Sieved) (a : s ∈ remaining) (hx : N.zero x ∈ B.low (N.packet p))
    (V : B.View (N.packet p) (N.zero x)) :
    ∃ (l m n : List Cell) (f : Cell → ℕ) (t : List ℕ),
      (x :: l).Perm (pile (profile s) p 0) ∧ m.Perm (pile (profile s) p 1) ∧
      n.Perm (pile (profile s) p 2) ∧ t ∈ layouts (pile (profile s) p 0).length ∧
      ((x :: l) ++ m ++ n).map f = fill t ∧
      ∀ z, V.Prints (N.zero z) (f z) ∧ f z < 512 := by
  obtain ⟨l,m,b,r,d,v,paint,small⟩ := N.ordered h hx V
  obtain ⟨g,one⟩ := N.singletons h V
  let low := (x :: l) ++ m
  let high := pile (profile s) p 2
  let t := low.map (b ∘ N.zero)
  have per : (low ++ high).Perm nine :=
    ((r.append d).append_right _).trans (partitioned _ a _)
  have cnt (i) :
      uses t i + (high.map g).count i = 2 := by
    let C (z : P) := decide (z ∈ B.ends (V.cell i))
    have eq : (B.Z.toList.filter C).length = 2 := by
      rw [← List.toFinset_card_of_nodup ((nodup_toList _).filter C),List.toFinset_filter,
        toList_toFinset]
      have sub := (h.valid.edge _ _ (V.mem i)).2.1
      have y : (B.Z.filter fun z => C z) = B.ends (V.cell i) := by
        ext z
        simp only [C,mem_filter,decide_eq_true_eq,and_iff_right_of_imp (fun k => sub k)]
      rw [y,(h.valid.edge _ _ (V.mem _)).1]
    have mass := (((per.map N.zero).trans N.nine_perm).filter C).length_eq.trans eq
    rw [List.map_append,List.filter_append,List.length_append] at mass
    rw [← mass,List.count_eq_length_filter]
    congr 1
    · simp only [uses,t,List.filter_map,List.length_map]
      congr 1
      apply List.filter_congr
      intro z k
      apply Bool.eq_iff_iff.mpr
      exact (paint z k i).trans (iff_of_eq decide_eq_true_eq).symm
    simp only [List.filter_map,List.length_map]
    congr 1
    apply List.filter_congr
    intro z k
    apply Bool.eq_iff_iff.mpr
    exact (beq_iff_eq.trans (one z k i)).trans (iff_of_eq decide_eq_true_eq).symm
  have vacancy : (high.map g).Perm (vacancies t) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [vacancies_count]
    have e := cnt i
    omega
  obtain ⟨n,k,w⟩ := lift_perm _ vacancy
  let f (z) := if z ∈ high then 2^(g z).val else b (N.zero z)
  have first (z) (hz : z ∈ low) : f z = b (N.zero z) :=
    ite_eq_right (fun t => (List.nodup_append.mp (per.symm.nodup nine_nd)).2.2 _ hz _ t rfl)
  have last (z) (hz : z ∈ high) : f z = 2^(g z).val := ite_eq_left hz
  refine ⟨l,m,n,f,t,r,d,k,v,?_,?_⟩
  · change (low ++ n).map f = _
    rw [List.map_append,fill,← w,List.map_map]
    exact congrArg₂ List.append (List.map_congr_left first)
      (List.map_congr_left (fun z hz => last z (k.mem_iff.mp hz)))
  intro z
  rcases List.mem_append.mp (per.mem_iff.mpr (nine_mem z)) with j|j
  · rw [first z j]
    exact ⟨paint z j,small z j⟩
  rw [last z j]
  refine ⟨fun i => ?_,(show ∀ v : Cell, 2^v.val < 512 by decide) _⟩
  rw [Nat.testBit_two_pow,decide_eq_true_eq,Fin.val_inj,one z j]

end Board.Numbered
end TomarPencil
