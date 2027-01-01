import MathProofs.HasseJump.AnnotationRead
import MathProofs.HasseJump.CliqueShape
import MathProofs.HasseJump.SlotIndex
import MathProofs.HasseJump.Run

/-! # Projecting a full annotation to the two slots of each vertex

The incoming and outgoing bits occur at the vertex leaf. Indexing by
the size of the left subtree skips the panels of all earlier unions.
No root search or enumeration of feasible selections is needed.
-/

namespace HasseJump.Clique.Verifier
open Term Finset HasseTreedepth

variable {V K : Type} [DecidableEq V]

def position (k : ℕ) (x : V) (b : Bool) : Term V K → ℕ
  | .empty _ => 0
  | .leaf _ _ => b.toNat
  | .paint _ _ t | .link _ _ t => position k x b t
  | .fork l r => if x ∈ l.verts then position k x b l
      else slots k (cuts l) + position k x b r

theorem position_lt (k : ℕ) (x : V) (b : Bool) {t : Term V K} (hx : x ∈ t.verts) :
    position k x b t < slots k (cuts t) := by
  induction t with
  | empty i => exact (notMem_empty _ hx).elim
  | leaf v i => cases b <;> simp [position,cuts,slots]
  | paint i j t ih => exact ih hx
  | link i j t ih => exact ih hx
  | fork l r il ir =>
    rw [position,cuts,slots]
    split
    · rename_i h
      exact (il h).trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    · rename_i h
      have lt := ir ((mem_union.mp hx).resolve_left h)
      omega

def offsets (xs : List V) (k : ℕ) (t : Term V K) : List ℕ :=
  (Slots.questions xs).map fun q => position k q.1 q.2 t

def project (offset : List ℕ) (bits : List Bool) := offset.map fun i => bits.getD i false

private theorem shift (a b : List Bool) (i : ℕ) :
    (a ++ b).getD (a.length + i) false = b.getD i false := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,List.length_cons,Nat.succ_add,List.getD_cons_succ,ih]

variable [DecidableEq K] [Fintype V] {lt : V → V → Prop} [DecidableRel lt]
  [IsStrictOrder V lt] {S : V → V → Bool} {t : Term V K}

omit [DecidableEq K] in
private theorem leaf_flag (ok : Feasible (coversB lt) S) (v : V) (i : K) (b : Bool) :
    flag (.leaf v i) v b S = Slots.bit (v,b) S := by
  apply Bool.eq_iff_iff.mpr
  rw [flag,Slots.bit,decide_eq_true_eq,decide_eq_true_eq,ports,mem_filter]
  constructor
  · rintro ⟨_,y,_,h⟩
    exact ⟨y,h⟩
  · rintro ⟨y,h⟩
    refine ⟨mem_singleton_self _,y,?_,h⟩
    intro m
    have eq : y = v := mem_singleton.mp m
    subst y
    have loop : S v v = true := by cases b <;> exact h
    exact irrefl_of lt v ((coversB_eq_true lt).mp (ok.1 v v loop)).1

theorem answer_length (ks : List K) (t : Term V K) (S : V → V → Bool) :
    (answers ks t S).length = slots ks.length (cuts t) := by
  rw [answers,List.length_map,questions_slots]

theorem read_position (ks : List K) (ok : Feasible (coversB lt) S)
    (x : V) (b : Bool) (hx : x ∈ t.verts) :
    (answers ks t S).getD (position ks.length x b t) false = Slots.bit (x,b) S := by
  induction t with
  | empty i => exact (notMem_empty _ hx).elim
  | leaf v i =>
    have eq : x = v := mem_singleton.mp hx
    subst x
    cases b with
    | false => exact leaf_flag ok v i false
    | true => exact leaf_flag ok v i true
  | paint i j t ih => exact ih hx
  | link i j t ih => exact ih hx
  | fork l r il ir =>
    have left := answer_length ks l S
    have right := answer_length ks r S
    rw [answers_fork,position]
    split
    · rename_i h
      have len : position ks.length x b l < (answers ks l S).length :=
        (position_lt ks.length x b h).trans_eq left.symm
      have before : position ks.length x b l < (answers ks l S ++ answers ks r S).length := by
        rw [List.length_append]
        exact len.trans_le (Nat.le_add_right _ _)
      rw [getD_append_left false before,getD_append_left false len,il h]
    · rename_i h
      have m : x ∈ r.verts := (mem_union.mp hx).resolve_left h
      have len := position_lt ks.length x b m
      have before : slots ks.length (cuts l) + position ks.length x b r <
          (answers ks l S ++ answers ks r S).length := by
        rw [List.length_append,left,right]
        omega
      rw [getD_append_left false before,← left,shift,ir m]

theorem project_eq (ks : List K) (ok : Feasible (coversB lt) S)
    (xs : List V) (all : ∀ x, x ∈ t.verts) :
    project (offsets xs ks.length t) (answers ks t S) =
      (Slots.questions xs).map fun q => Slots.bit q S := by
  rw [project,offsets,List.map_map]
  apply List.map_congr_left
  intro q _
  exact read_position ks ok q.1 q.2 (all q.1)

end HasseJump.Clique.Verifier
