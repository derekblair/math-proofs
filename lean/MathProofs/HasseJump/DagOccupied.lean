import MathProofs.HasseJump.DagFaces

/-! # The occupied names in vertex order

Frames need not be ordered. Reindex them by the global vertex list
before dropping duplicates, retaining the last occurrence of each name.
This recovers the exact order of the semantic scan.
-/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame Displays)
open Dag (Label used)

def present (us : Frame) (x : ℕ) := us.any fun a => decide (a.1 = x)

def atVertex (us : Frame) (x : ℕ) :=
  ((us.filter fun a => decide (a.1 = x)).getD 0 (0,0)).2

def witness (us : Frame) (i : ℕ) :=
  ((us.filter fun a => decide (a.2 = i)).getD 0 (0,0)).1

def occupied (n : ℕ) (us : Frame) :=
  (((List.range n).filter (present us)).map (atVertex us)).dedup

private theorem first_mem {A : Type} {xs : List A} {a : A} (h : a ∈ xs) (d : A) :
    xs.getD 0 d ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons x l => exact List.mem_cons_self

theorem witness_mem {us : Frame} {x i : ℕ} (h : (x,i) ∈ us) :
    (witness us i,i) ∈ us := by
  let a := (us.filter fun r => decide (r.2 = i)).getD 0 (0,0)
  have pick : a ∈ us.filter (fun r => decide (r.2 = i)) :=
    first_mem (List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩) _
  obtain ⟨m,e⟩ := List.mem_filter.mp pick
  have pair : (witness us i,i) = a :=
    Prod.ext rfl (of_decide_eq_true e).symm
  exact pair.symm ▸ m

variable {n k : ℕ} {w : Term (Fin n) (Label (Fin k))} {us : Frame}

theorem present_iff (h : Displays code w us) (x : Fin n) :
    present us x.val = true ↔ x ∈ w.verts := by
  rw [present,List.any_eq_true]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨y,hy,rfl⟩ := h.origin a ha
    exact (show y = x from Fin.ext (of_decide_eq_true eq)) ▸ hy
  · exact fun hx => ⟨_,h.has x hx,decide_eq_true rfl⟩

theorem atVertex_eq (h : Displays code w us) {x : Fin n} (hx : x ∈ w.verts) :
    atVertex us x.val = code (w.color x) := by
  let pick := (us.filter fun a => decide (a.1 = x.val)).getD 0 (0,0)
  have m : pick ∈ us.filter (fun a => decide (a.1 = x.val)) :=
    first_mem (List.mem_filter.mpr ⟨h.has x hx,decide_eq_true rfl⟩) _
  obtain ⟨mem,e⟩ := List.mem_filter.mp m
  obtain ⟨y,_,eq⟩ := h.origin pick mem
  have same : y = x := Fin.ext ((congrArg Prod.fst eq).trans (of_decide_eq_true e))
  subst y
  exact congrArg Prod.snd eq.symm

private theorem dedup_code (ks : List (Label (Fin k))) :
    (ks.map code).dedup = ks.dedup.map code := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    rw [List.map_cons]
    by_cases h : a ∈ ks
    · rw [List.dedup_cons_of_mem h,List.dedup_cons_of_mem (show code a ∈ ks.map code from List.mem_map.mpr ⟨a,h,rfl⟩),ih]
    · have miss : code a ∉ ks.map code := by
        intro hit
        obtain ⟨i,hi,e⟩ := List.mem_map.mp hit
        exact h (code_injective e ▸ hi)
      rw [List.dedup_cons_of_notMem h,List.dedup_cons_of_notMem miss,List.map_cons,ih]

theorem occupied_eq (h : Displays code w us) :
    occupied n us = (used (List.finRange n) w).map code := by
  have filter : (List.range n).filter (present us) =
      ((List.finRange n).filter fun x => decide (x ∈ w.verts)).map Fin.val := by
    rw [← List.map_coe_finRange_eq_range,List.filter_map]
    refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_eq]
    exact present_iff h x
  rw [occupied,filter,List.map_map,used,← dedup_code,List.map_map]
  exact congrArg List.dedup (List.map_congr_left fun x hx =>
    atVertex_eq h (of_decide_eq_true (List.mem_filter.mp hx).2))

end HasseJump.Clique.Slots.Syntax.Shortcut
