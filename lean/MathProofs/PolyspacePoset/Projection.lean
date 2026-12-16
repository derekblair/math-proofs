import MathProofs.PolyspacePoset.Incidence

/-! A full permutation induces exactly one core word. It survives
the extension filter precisely when the core comparisons hold. -/
namespace PolyspacePoset.Volume
open Finset
variable {α : Type} [DecidableEq α] {H P : Finset α} {v w : List α}

theorem order_self (hn : v.Nodup) : Ordered v v := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  rwa [hn.idxOf_getElem i hi,hn.idxOf_getElem j hj]

theorem at_positions {R : α → α → Prop} (pair : w.Pairwise R) {x y : α}
    (hx : x ∈ w) (hy : y ∈ w) (le : w.idxOf x < w.idxOf y) : R x y := by
  have h := List.pairwise_iff_getElem.mp pair _ _ (List.idxOf_lt_length_iff.mpr hx)
    (List.idxOf_lt_length_iff.mpr hy) le
  simpa only [List.getElem_idxOf] using h

variable [PartialOrder α]

def respects (v : List α) (H : Finset α) :=
  ∀ x ∈ H, ∀ y ∈ H, x < y → v.idxOf x < v.idxOf y

theorem ordered_extension (o : Ordered v w) (hw : w ∈ arrangements H) :
    w ∈ extensions H ↔ respects v H := by
  obtain ⟨n,rfl⟩ := mem_arrangements.mp hw
  rw [mem_extensions]
  refine ⟨fun h x hx y hy lt => ?_,fun h => ⟨n,rfl,?_⟩⟩
  · have a := List.mem_toFinset.mp hx
    have b := List.mem_toFinset.mp hy
    rcases lt_trichotomy (w.idxOf x) (w.idxOf y) with le|eq|le
    · exact at_positions o a b le
    · exact False.elim (lt.ne ((List.idxOf_inj a).mp eq))
    · exact False.elim (at_positions h.2.2 b a le lt)
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt e
    exact (List.pairwise_iff_getElem.mp o i j hi hj lt).not_ge
      (h _ (List.mem_toFinset.mpr (List.getElem_mem hj)) _
        (List.mem_toFinset.mpr (List.getElem_mem hi)) e).le

theorem unique_projection (hv : v ∈ arrangements P) (sub : H ⊆ P) :
    (∑ w ∈ extensions H, flag (Ordered v w)) = flag (respects v H) := by
  obtain ⟨n,rfl⟩ := mem_arrangements.mp hv
  let w := v.filter (fun a => decide (a ∈ H))
  have m : w ∈ arrangements H := by
    refine mem_arrangements.mpr ⟨n.filter _,?_⟩
    ext x
    simp only [w,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun e => ⟨List.mem_toFinset.mp (sub e),e⟩⟩
  have ord : Ordered v w := List.Pairwise.filter _ (order_self n)
  have eq := ordered_extension ord m
  have unique (u) (hu : u ∈ extensions H) (o : Ordered v u) : u = w := by
    let : Std.Antisymm (fun x y => v.idxOf x < v.idxOf y) :=
      ⟨fun _ _ a b => False.elim (a.not_ge b.le)⟩
    let : Std.Irrefl (fun x y => v.idxOf x < v.idxOf y) := ⟨fun _ => lt_irrefl _⟩
    exact List.Pairwise.eq_of_mem_iff o ord (fun a => by
      rw [← List.mem_toFinset,← List.mem_toFinset (l := w),(mem_extensions.mp hu).2.1,
        (mem_arrangements.mp m).2])
  by_cases h : respects v H
  · rw [sum_eq_single_of_mem w (eq.mpr h),flag_yes ord,flag_yes h]
    exact fun u hu ne => flag_no (fun k => ne (unique u hu k))
  rw [flag_no h]
  apply sum_eq_zero
  intro u hu
  exact flag_no fun k => h (eq.mp ((unique u hu k) ▸ hu))

theorem respects_count (P : Finset α) :
    ∑ v ∈ arrangements P, flag (respects v P) = ((extensions P).card:ℚ) := by
  classical
  have e : (arrangements P).filter (fun v => respects v P) = extensions P := by
    ext v
    rw [mem_filter]
    by_cases hv : v ∈ arrangements P
    · rw [ordered_extension (order_self (mem_arrangements.mp hv).1) hv,and_iff_right hv]
    · exact iff_of_false (fun k => hv k.1)
        (fun k => hv (mem_arrangements.mpr ⟨(mem_extensions.mp k).1,(mem_extensions.mp k).2.1⟩))
  rw [← e,← sum_boole]
  exact sum_congr rfl fun _ _ => by simp [flag]

end PolyspacePoset.Volume
