import MathProofs.HasseJump.BagAtomBridge

/-! # Enumerating regions by at most three names

For each deleted clique, outside vertices must agree with all the
surviving names, and at least one name must survive. If the boundary
has at least three vertices, any three distinct names suffice.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset
open Slices (names names_mem label rows rows_mem)

variable (P : Poset)

def fitsCut (s : List ℕ) (x : ℕ) (c : List ℕ) :=
  decide (x ∈ c) || ((s.any fun a => !decide (a ∈ c)) &&
    s.all fun a => decide (a ∈ c) || decide (label P c x = label P c a))

def fits (s : List ℕ) (x : ℕ) := (cuts P).all (fitsCut P s x)

theorem fits_iff (s : List ℕ) (x : ℕ) :
    fits P s x = true ↔ ∀ c ∈ cuts P, x ∈ c ∨
      (∃ a ∈ s, a ∉ c) ∧ ∀ a ∈ s, a ∈ c ∨ label P c x = label P c a := by
  simp only [fits,fitsCut,List.all_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq]

theorem seed (B : Finset (Fin P.code.N)) (h : Together P B) :
    ∃ s ∈ rows P.code.N 3, ∀ x ∈ B, fits P s x.val = true := by
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (s := B) (min_le_right 3 B.card)
  have short : S.card ≤ 3 := sz.le.trans (min_le_left _ _)
  refine ⟨names P S,rows_mem _ _ _ ?_ ?_,?_⟩
  · rw [names,List.length_map,row_length]
    exact short
  · intro i hi
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact v.isLt
  intro x mx
  refine (fits_iff P _ _).mpr fun c hc => ?_
  by_cases hit : x.val ∈ c
  · exact .inl hit
  refine .inr ⟨?_,?_⟩
  · by_cases small : B.card ≤ 3
    · have eq := eq_of_subset_of_card_le sub (sz.trans (min_eq_right small)).ge
      exact ⟨x.val,(names_mem P S x).mpr (eq.symm ▸ mx),hit⟩
    by_contra! all
    have inc : (names P S).toFinset ⊆ c.toFinset := by
      intro a ha
      exact List.mem_toFinset.mpr (all a (List.mem_toFinset.mp ha))
    have few := (card_le_card inc).trans ((List.toFinset_card_le c).trans (cut_length P hc))
    have nd : (names P S).Nodup := (row_nd S).map Fin.val_injective
    rw [List.toFinset_card_of_nodup nd,names,List.length_map,row_length] at few
    omega
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    rw [← List.mem_toFinset,row_set] at hv
    exact or_iff_not_imp_left.mpr fun nv => h c hc x mx hit v (sub hv) nv

variable (L : ℕ)

def members (s : List ℕ) :=
  (List.range P.code.N).filter fun x => fits P s x && !Pairs.omitBit P L x

def core (s : List ℕ) : Finset (Fin P.code.N) :=
  univ.filter fun x => fits P s x.val = true ∧ Pairs.omitBit P L x.val = false

def largest := maxList ((rows P.code.N 3).map fun s => (members P L s).length)

theorem mem_core (s : List ℕ) (x : Fin P.code.N) :
    x ∈ core P L s ↔ fits P s x.val = true ∧ ¬ Pairs.Leaf P L x := by
  simp only [core,mem_filter,mem_univ,true_and,Pairs.Leaf,Bool.eq_false_iff]

theorem members_eq (s : List ℕ) : members P L s = names P (core P L s) := by
  rw [members,← List.map_coe_finRange_eq_range,List.filter_map,names,row,listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
  simp only [Function.comp_def,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    core,mem_filter,mem_univ,true_and]

theorem members_length (s : List ℕ) : (members P L s).length = (core P L s).card := by
  rw [members_eq,names,List.length_map,row_length]

theorem together_core (s : List ℕ) : Together P (core P L s) := by
  intro c hc x mx nx y my ny
  have step (v) (mv : v ∈ core P L s) (nv : v.val ∉ c) :=
    (((fits_iff P s v.val).mp ((mem_core P L s v).mp mv).1) c hc).resolve_left nv
  obtain ⟨⟨a,ma,na⟩,hx⟩ := step x mx nx
  exact ((hx a ma).resolve_left na).trans (((step y my ny).2 a ma).resolve_left na).symm

theorem le_largest (s : List ℕ) (m : s ∈ rows P.code.N 3) :
    (members P L s).length ≤ largest P L :=
  le_maxList_of_mem (List.mem_map.mpr ⟨s,m,rfl⟩)

theorem attaining : ∃ s ∈ rows P.code.N 3, (members P L s).length = largest P L := by
  have ne : ((rows P.code.N 3).map fun s => (members P L s).length) ≠ [] := by
    rw [rows,List.map_cons]
    simp
  exact List.mem_map.mp (maxList_mem ne)

end HasseJump.Frontier.Exact.Atoms
