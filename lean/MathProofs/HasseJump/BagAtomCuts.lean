import MathProofs.HasseJump.BagPairsWriter

/-! # Separating a boundary by deletions of cliques

On a cover graph the empty set, a singleton and the two ends of
an edge exhaust the cliques. Work directly with the lists tried by
the machine, including repeated names.
-/

namespace HasseJump.Frontier.Exact.Atoms
open HasseTreedepth Param Finset

variable (P : Poset)

def completeBit (c : List ℕ) :=
  c.all fun i => c.all fun j => decide (i = j) || Pairs.edge P i j

def cuts := (Slices.rows P.code.N 2).filter (completeBit P)

def Together (B : Finset (Fin P.code.N)) : Prop :=
  ∀ c ∈ cuts P, ∀ x ∈ B, x.val ∉ c → ∀ y ∈ B, y.val ∉ c →
    Slices.label P c x.val = Slices.label P c y.val

theorem Together.subset {P : Poset} {A B : Finset (Fin P.code.N)} (h : Together P B)
    (sub : A ⊆ B) : Together P A :=
  fun c hc x hx nx y hy ny => h c hc x (sub hx) nx y (sub hy) ny

theorem cut_edge {c : List ℕ} (hc : c ∈ cuts P) {x y : Fin P.code.N}
    (hx : x.val ∈ c) (hy : y.val ∈ c) (ne : x ≠ y) : HasseAdj P.code.rel x y := by
  have all := (List.mem_filter.mp hc).2
  simp only [completeBit,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at all
  exact (Pairs.edge_iff P x y).mp ((all _ hx _ hy).resolve_left fun e => ne (Fin.ext e))

theorem cut_length {c : List ℕ} (hc : c ∈ cuts P) : c.length ≤ 2 := by
  have bound (k : ℕ) (s : List ℕ) (m : s ∈ Slices.rows P.code.N k) : s.length ≤ k := by
    induction k generalizing s with
    | zero =>
      rw [Slices.rows,List.mem_singleton] at m
      simp [m]
    | succ k ih =>
      rw [Slices.rows,List.mem_cons] at m
      rcases m with rfl | m
      · exact Nat.zero_le _
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp m
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
      exact Nat.succ_le_succ (ih l hl)
  exact bound _ _ (List.mem_filter.mp hc).1

theorem same_label {c : List ℕ} {x y : Fin P.code.N} (hx : x.val ∉ c) (hy : y.val ∉ c)
    (e : HasseAdj P.code.rel x y) : Slices.label P c x.val = Slices.label P c y.val := by
  let C := (univ : Finset (Fin P.code.N)).filter fun v => v.val ∈ c
  have memC (u : Fin P.code.N) : u ∈ C ↔ u.val ∈ c := by simp [C]
  have incl (v : Fin P.code.N) : decide (v.val ∈ Slices.names P C) = decide (v.val ∈ c) := by
    rw [decide_eq_decide,Slices.names_mem,memC]
  have cell (a b : Fin P.code.N) :
      Slices.step P c a.val b.val = Slices.step P (Slices.names P C) a.val b.val := by
    simp only [Slices.step,incl]
  have eq (a : Fin P.code.N) : Slices.label P c a.val = Slices.tag P C a := by
    have f : (fun s t : Fin P.code.N => Slices.step P c s.val t.val = true) =
        (fun s t : Fin P.code.N => Slices.step P (Slices.names P C) s.val t.val = true) := by
      funext s t
      rw [cell]
    unfold Slices.tag Slices.label Slices.reached
    apply congrArg maxList
    refine List.filter_congr fun i hi => Bool.eq_iff_iff.mpr ?_
    let b : Fin P.code.N := ⟨i,List.mem_range.mp hi⟩
    change (StrictPath.matrix (Slices.step P c) P.code.N).rel a b ↔
      (StrictPath.matrix (Slices.step P (Slices.names P C)) P.code.N).rel a b
    rw [StrictPath.matrix_rel,StrictPath.matrix_rel,f]
  rw [eq,eq]
  exact Slices.tag_link P C (.inr ⟨⟨fun m => hx ((memC x).mp m),fun m => hy ((memC y).mp m)⟩,e⟩)

end HasseJump.Frontier.Exact.Atoms
