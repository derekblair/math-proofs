import MathProofs.HasseJump.BagIncidenceFillTime

/-! # Numerical sets for the completion pivot

Use increasing lists for every set. Component labels and contacts use
the original order. Only the clique test sees the successful insertions.
-/

namespace HasseJump.Frontier.Exact.Incidence.Coded.Writer
open HasseTreedepth Param Finset Completion
open Slices (names names_mem label tag part mem_part)

def least (xs : List ℕ) :=
  maxList (xs.filter fun x => xs.all fun y => decide (x ≤ y))

def clean (n : ℕ) (b : List ℕ) := (List.range n).filter fun x => decide (x ∈ b)

def difference (n : ℕ) (s d : List ℕ) :=
  (List.range n).filter fun x => decide (x ∈ s) && !decide (x ∈ d)

def extend (n z : ℕ) (e : List ℕ) :=
  (List.range n).filter fun x => decide (x = z) || decide (x ∈ e)

def region (P : Poset) (s b : List ℕ) :=
  (List.range P.code.N).filter fun x =>
    !decide (x ∈ b) && decide (label P b x = label P b (least s))

def boundary (P : Poset) (d b : List ℕ) :=
  (List.range P.code.N).filter fun y =>
    decide (y ∈ b) && d.any fun x => Pairs.edge P x y

def clique (P : Poset) (m : Saved) (c : List ℕ) := c.all fun x => c.all (edge P m x)

def pivots (P : Poset) (m : Saved) (d e : List ℕ) :=
  (List.range P.code.N).filter fun z =>
    decide (z ∈ d) && clique P m (extend P.code.N z e)

variable (P : Poset) (m : Saved) (S B D E : Finset (Fin P.code.N))

theorem names_eq (f : ℕ → Bool) (h : ∀ x : Fin P.code.N, f x.val = true ↔ x ∈ S) :
    (List.range P.code.N).filter f = names P S := by
  rw [← List.map_coe_finRange_eq_range,List.filter_map,names,row,listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  exact (h x).trans decide_eq_true_iff.symm

theorem all_names (f : ℕ → Bool) :
    (names P S).all f = true ↔ ∀ x ∈ S, f x.val = true := by
  rw [List.all_eq_true]
  refine ⟨fun h x hx => h _ ((names_mem P S x).mpr hx),?_⟩
  intro h i hi
  unfold names at hi
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hi
  exact h x (by rw [← row_set S]; exact List.mem_toFinset.mpr mx)

theorem any_names (f : ℕ → Bool) :
    (names P S).any f = true ↔ ∃ x ∈ S, f x.val = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,hi,h⟩
    unfold names at hi
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp hi
    exact ⟨x,by rw [← row_set S]; exact List.mem_toFinset.mpr mx,h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨_,(names_mem P S x).mpr hx,h⟩

theorem least_eq (ne : S.Nonempty) : least (names P S) = (S.min' ne).val := by
  let f := fun x => (names P S).all fun y => decide (x ≤ y)
  have m : (S.min' ne).val ∈ (names P S).filter f := by
    refine List.mem_filter.mpr ⟨(names_mem P S _).mpr (S.min'_mem ne),?_⟩
    exact (all_names P S (fun y => decide ((S.min' ne).val ≤ y))).mpr fun y hy =>
      decide_eq_true (show (S.min' ne).val ≤ y.val from S.min'_le y hy)
  have hit := maxList_mem (l := (names P S).filter f) (fun eq => by
    rw [eq] at m
    exact List.not_mem_nil m)
  have le := (all_names P S (fun y => decide (least (names P S) ≤ y))).mp
    (List.mem_filter.mp hit).2 _ (S.min'_mem ne)
  exact le_antisymm (of_decide_eq_true le) (le_maxList_of_mem m)

theorem clean_eq : clean P.code.N (names P B) = names P B :=
  names_eq P B (fun x => decide (x ∈ names P B)) fun x =>
    decide_eq_true_iff.trans (names_mem P B x)

theorem difference_eq : difference P.code.N (names P S) (names P D) = names P (S \ D) := by
  unfold difference
  refine names_eq P _ _ ?_
  intro x
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,
    names_mem,mem_sdiff]

theorem erase_eq (z : Fin P.code.N) :
    difference P.code.N (names P D) [z.val] = names P (D.erase z) := by
  unfold difference
  refine names_eq P _ _ ?_
  intro x
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,
    names_mem,List.mem_singleton,Fin.val_inj,mem_erase,and_comm]

theorem extend_eq (z : Fin P.code.N) :
    extend P.code.N z.val (names P E) = names P (insert z E) := by
  unfold extend
  refine names_eq P _ _ ?_
  intro x
  simp only [Bool.or_eq_true,decide_eq_true_eq,names_mem,Fin.val_inj,mem_insert]

theorem region_eq (ne : S.Nonempty) :
    region P (names P S) (names P B) = names P (part P B (tag P B (S.min' ne))) := by
  unfold region
  refine names_eq P _ _ ?_
  intro x
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,
    names_mem,least_eq P S ne,mem_part,tag]

theorem boundary_eq :
    boundary P (names P D) (names P B) = names P (contacts P D B) := by
  unfold boundary
  refine names_eq P _ _ ?_
  intro y
  simp only [Bool.and_eq_true,decide_eq_true_eq,names_mem,any_names,Pairs.edge_iff,
    contacts,mem_filter]

theorem pivots_eq :
    pivots P m (names P D) (names P (contacts P D B)) =
      names P (choices P (current P m) D B) := by
  classical
  unfold pivots
  refine names_eq P _ _ ?_
  intro z
  rw [choices,Finset.mem_filter]
  simp only [Bool.and_eq_true,decide_eq_true_eq,names_mem,extend_eq,clique,all_names,
    CliqueOn,current,relation]

end HasseJump.Frontier.Exact.Incidence.Coded.Writer
