import CircuitPrefix

namespace PrescribedCoverAlgebra

open scoped BigOperators
universe u v w a
variable {E : Type u} {V : Type v} {L : Type w} {A : Type a} [AddCommGroup A]

noncomputable def part (p : E → Prop) (s : Finset E) : Finset E := by
  classical
  exact s.filter p

theorem mem_part (p : E → Prop) (s : Finset E) (e : E) :
    e ∈ part p s ↔ e∈s ∧ p e := by
  classical
  simp [part]

private theorem sum_parts (p : E → Prop) (s : Finset E) (f : E → A) :
    (∑ e ∈ s, f e) = (∑ e ∈ part (fun e => ¬p e) s, f e) +
      (∑ e ∈ part p s, f e) := by
  classical
  have ho : part (fun e => ¬p e) s ∪ part p s = s := by
    ext e
    simp only [Finset.mem_union,mem_part]
    by_cases h : p e <;> simp [h]
  have hd : Disjoint (part (fun e => ¬p e) s) (part p s) := by
    apply Finset.disjoint_left.mpr
    intro e h₁ h₂
    exact ((mem_part _ _ _).mp h₁).2 ((mem_part _ _ _).mp h₂).2
  rw [←Finset.sum_union hd,ho]

def predecessor {n : Nat} (hn : 0<n) (j : Fin n) : Fin n :=
  ⟨if j.val=0 then n-1 else j.val-1,by
    by_cases h : j.val=0
    · simp only [if_pos h]; omega
    · simp only [if_neg h]; have hj := j.isLt; omega⟩

/-- Extend a coloring on unprescribed edges given explicit cyclic
incidences of each prescribed circuit. Each incidence has exactly the
preceding and following circuit edge or has no circuit edge. -/
theorem extend_flow_from_chart [DecidableEq E] (twice : ∀ a : A, a+a=0)
    (inc : V → Finset E) (prescribed : E → Prop) (old : E → A)
    (len : L→Nat) (pos : ∀ i, 0<len i)
    (edgeAt : (i : L) → Fin (len i) → E)
    (lookup : E → Option (Σ i : L, Fin (len i)))
    (inverse : ∀ i j, lookup (edgeAt i j)=some ⟨i,j⟩)
    (isPrescribed : ∀ e, prescribed e ↔ (lookup e).isSome = true)
    (d : L→Nat→A) (balanced : ∀ i, (∑ j ∈ Finset.range (len i), d i j)=0)
    (localLoads : ∀ v, (
       part prescribed (inc v)=∅ ∧
         (∑ e ∈ part (fun e => ¬prescribed e) (inc v), old e)=0) ∨
       ∃ (i : L) (j : Fin (len i)),
         edgeAt i j ≠ edgeAt i (predecessor (pos i) j) ∧
         part prescribed (inc v)={edgeAt i j,edgeAt i (predecessor (pos i) j)} ∧
         (∑ e ∈ part (fun e => ¬prescribed e) (inc v), old e)=d i j.val) :
    ∃ ext : E→A, (∀ e, ¬prescribed e → ext e=old e) ∧
      ∀ v, (∑ e ∈ inc v, ext e)=0 := by
  classical
  let ext (e : E) : A := match lookup e with
    | none => old e
    | some ⟨i,j⟩ => prefixEdge (d i) j.val
  have out (e : E) (hn : ¬prescribed e) : ext e=old e := by
    unfold ext
    cases hl : lookup e with
    | none => rfl
    | some p => exact (hn ((isPrescribed e).mpr (by simp [hl]))).elim
  have eAt (i : L) (j : Fin (len i)) :
      ext (edgeAt i j)=prefixEdge (d i) j.val := by
    simp [ext,inverse]
  refine ⟨ext,out,?_⟩
  intro v
  rw [sum_parts prescribed (inc v) ext]
  have ho : (∑ e ∈ part (fun e => ¬prescribed e) (inc v), ext e) =
      (∑ e ∈ part (fun e => ¬prescribed e) (inc v), old e) :=
    Finset.sum_congr rfl fun e he => out e ((mem_part _ _ _).mp he).2
  rw [ho]
  rcases localLoads v with ⟨hs,hl⟩|⟨i,j,hne,hs,hl⟩
  · simp [hs,hl]
  · rw [hs,Finset.sum_pair hne,eAt,eAt,hl]
    have hh := cyclic_prefix_routing twice (len i) (pos i) (d i) (balanced i) j.val j.isLt
    change prefixEdge (d i) j.val + prefixEdge (d i) (predecessor (pos i) j).val =
      d i j.val at hh
    rw [hh,twice]

#print axioms extend_flow_from_chart
end PrescribedCoverAlgebra
