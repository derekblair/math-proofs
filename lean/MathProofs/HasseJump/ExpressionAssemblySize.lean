import MathProofs.HasseJump.ExpressionAssemblyFPT

/-! # Length of the assembled witness

Every vertex is charged to one local script. Empty indices cost one
instruction apiece, and the final reduction uses one fork per index.
At bounded local diversity the number of instructions is linear.
-/

namespace HasseJump.Clique.Search.Parts
open HasseTreedepth Param Slots.Syntax Finset
open Frontier.Exact.Blocks (members members_length group label label_lt)
open Frontier.Transfer (listBudget listBudget_bound)
open Profiles (width quotient diversity)

variable (d : Bool) (p : Poset)

def limit := min p.code.N (localDiversity p * 2)

theorem local_size_sum : ∑ i ∈ range p.code.N, (part p i).code.N = p.code.N := by
  have maps : ∀ x ∈ (univ : Finset (Fin p.code.N)), label p x.val ∈ range p.code.N :=
    fun x _ => mem_range.mpr (label_lt p x)
  change ∑ i ∈ range p.code.N, (members p i).length = p.code.N
  simp only [members_length,group]
  simpa [Finset.sum_const] using sum_fiberwise_of_maps_to (g := fun x : Fin p.code.N => label p x.val)
    maps (fun _ => (1 : ℕ))

theorem script_length {i : ℕ} (hi : i < p.code.N) :
    (script d p i).2.length ≤ (limit p + 3) * (part p i).code.N + 1 := by
  let q := part p i
  have small : diversity q ≤ localDiversity p :=
    le_maxList_of_mem (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  have r := Profiles.size_le q
  have le : (quotient q).code.N ≤ limit p := le_min (r.trans (size_le p i))
    ((Profiles.classes_le q).trans (Nat.mul_le_mul_right 2 small))
  obtain ⟨t,_,e,len,_⟩ := Profiles.discover_spec d q
  obtain ⟨u,_,f,short,_⟩ := (Profiles.original_spec d (quotient q)).2.2
  rw [f] at len
  change (named t).length + 2 * (quotient q).code.N =
    (named u).length + 2 * q.code.N at len
  change ((Profiles.discover d q).2.2.map (redirect (members p i))).length ≤
    (limit p + 3) * q.code.N + 1
  rw [e,List.length_map]
  change (named t).length ≤ _
  have square := Nat.mul_le_mul le r
  rw [horizon] at short
  rw [Nat.add_mul]
  omega

theorem witness_length :
    (assemble d p).2.2.length ≤ (limit p+5)*p.code.N + 1 := by
  have total : ∑ i ∈ range p.code.N, (script d p i).2.length ≤
      (limit p+3)*p.code.N + p.code.N := by
    have small := sum_le_sum (s := range p.code.N)
      (fun i hi => script_length d p (mem_range.mp hi))
    rw [sum_add_distrib,← mul_sum,local_size_sum] at small
    simpa using small
  change (body (scripts d p)).length ≤ _
  simp only [body,scripts,List.length_append,List.length_singleton,List.length_map,
    List.length_range,List.length_flatMap,List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [Nat.add_mul] at total
  rw [Nat.add_mul]
  omega

theorem witness_size :
    csize (assemble d p).2.2 ≤ listBudget ((limit p+5)*p.code.N+1)
      (2 * width d p + p.code.N + 9) := by
  apply listBudget_bound (witness_length d p)
  obtain ⟨t,_,e⟩ := assemble_spec d p
  rw [e]
  exact fun _ m => instruction (t := t) m

end HasseJump.Clique.Search.Parts
