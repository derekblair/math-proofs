import MathProofs.HasseJump.AnnotationRoutes

/-! # Locating leaf flags by tags in the postorder stream -/

namespace HasseJump.Clique.Verifier.Routes
open Finset

variable {n k : ℕ}

def blankTags (cs : List ℕ) := (cs ×ˢ cs).map fun _ => (0 : ℕ)

def tags (cs : List ℕ) : Term (Fin n) (Fin k) → List ℕ
  | .empty _ => []
  | .leaf v _ => [v.val+1,0]
  | .fork l r => (tags cs l ++ tags cs r) ++ (blankTags cs ++ blankTags cs)
  | .paint _ _ t | .link _ _ t => tags cs t

theorem tags_length (cs : List ℕ) (t : Term (Fin n) (Fin k)) :
    (tags cs t).length = slots cs.length (cuts t) := by
  induction t <;> simp_all only [tags,cuts,slots,blankTags,List.length_append,
    List.length_map,List.length_product,List.length_cons,List.length_nil]

theorem tag_mem (cs : List ℕ) (t : Term (Fin n) (Fin k)) (x : Fin n) :
    x.val+1 ∈ tags cs t ↔ x ∈ t.verts := by
  have miss : x.val+1 ∉ blankTags cs := by simp [blankTags]
  induction t with
  | empty i => simp [tags,Term.verts]
  | leaf v i => simp [tags,Term.verts,Fin.val_inj]
  | paint i j t ih => exact ih
  | link i j t ih => exact ih
  | fork l r il ir =>
    simp only [tags,List.mem_append,miss,or_false,Term.verts,mem_union,il,ir]

theorem tag_position (cs : List ℕ) {t : Term (Fin n) (Fin k)} (x : Fin n)
    (b : Bool) (hx : x ∈ t.verts) :
    (tags cs t).idxOf (x.val+1) + b.toNat = position cs.length x b t := by
  induction t with
  | empty i => exact (notMem_empty _ hx).elim
  | leaf v i =>
    have eq : x = v := mem_singleton.mp hx
    subst x
    rw [tags,List.idxOf_cons_self,Nat.zero_add,position]
  | paint i j t ih => exact ih hx
  | link i j t ih => exact ih hx
  | fork l r il ir =>
    have mem : x.val+1 ∈ tags cs l ++ tags cs r := by
      rw [List.mem_append,tag_mem,tag_mem]
      exact mem_union.mp hx
    rw [tags,List.idxOf_append_of_mem mem,position]
    split
    · rename_i h
      rw [List.idxOf_append_of_mem ((tag_mem cs l x).mpr h),il h]
    · rename_i h
      have hr := (mem_union.mp hx).resolve_left h
      rw [List.idxOf_append_of_notMem (mt (tag_mem cs l x).mp h),tags_length,
        Nat.add_assoc,ir hr]

def locate (m : ℕ) (ts : List ℕ) :=
  (Slots.questions (List.range m)).map fun q => ts.idxOf (q.1+1) + q.2.toNat

theorem locate_eq (ks : List (Fin k)) {t : Term (Fin n) (Fin k)} (full : ∀ x, x ∈ t.verts) :
    locate n (tags (ks.map Fin.val) t) = offsets (List.finRange n) ks.length t := by
  have eq : Slots.questions (List.range n) =
      (Slots.questions (List.finRange n)).map (Prod.map Fin.val id) := by
    rw [Slots.questions,Slots.questions,← List.map_coe_finRange_eq_range]
    exact HasseTreedepth.List.map_product (List.finRange n) [false,true] Fin.val id
  rw [locate,eq,List.map_map,offsets]
  apply List.map_congr_left
  intro q _
  have h := tag_position (ks.map Fin.val) q.1 q.2 (full q.1)
  rw [List.length_map] at h
  exact h

end HasseJump.Clique.Verifier.Routes
