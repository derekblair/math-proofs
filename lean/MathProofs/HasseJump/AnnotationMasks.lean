import MathProofs.HasseJump.AnnotationRead
import MathProofs.HasseJump.CliqueShape
import MathProofs.HasseJump.SlotCorrect
import MathProofs.HasseJump.Storage

/-! # Reading annotation words by disjunctions of matrix entries

For each question, test all singleton matrices once. Keep the addresses
on which the question is true. Even a repeated colour in the palette
causes no ambiguity, since each occurrence gets its own list.
-/

namespace HasseJump.Clique.Verifier
open Term Finset HasseTreedepth Param
open Frontier.Transfer (listBudget listBudget_bound)

variable {V K : Type}

/-- The predicate on pairs is independent of the supplied selection. -/
def Disjunctive (q : Test V) : Prop :=
  ∃ P : V → V → Prop, ∀ S, q S = true ↔ ∃ x y, P x y ∧ S x y = true

variable [DecidableEq V] [DecidableEq K] [Fintype V]

omit [DecidableEq K] in
theorem flag_disjunctive (t : Term V K) (v : V) (b : Bool) : Disjunctive (flag t v b) := by
  cases b with
  | false =>
    refine ⟨fun x y => v ∈ t.verts ∧ x ∉ t.verts ∧ y = v,fun S => ?_⟩
    rw [flag,decide_eq_true_eq,ports,mem_filter]
    constructor
    · rintro ⟨m,x,hx,e⟩
      exact ⟨x,v,⟨m,hx,rfl⟩,e⟩
    · rintro ⟨x,_,⟨m,hx,rfl⟩,e⟩
      exact ⟨m,x,hx,e⟩
  | true =>
    refine ⟨fun x y => v ∈ t.verts ∧ y ∉ t.verts ∧ x = v,fun S => ?_⟩
    rw [flag,decide_eq_true_eq,ports,mem_filter]
    constructor
    · rintro ⟨m,y,hy,e⟩
      exact ⟨v,y,⟨m,hy,rfl⟩,e⟩
    · rintro ⟨_,y,⟨m,hy,rfl⟩,e⟩
      exact ⟨m,y,hy,e⟩

omit [Fintype V] in
theorem panel_disjunctive (l r : Term V K) (ij : K × K) : Disjunctive (paired l r ij) := by
  refine ⟨fun x y => x ∈ l.verts ∧ y ∈ r.verts ∧
    l.color x = ij.1 ∧ r.color y = ij.2,fun S => ?_⟩
  rw [paired,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx,y,hy,i,j,e⟩
    exact ⟨x,y,⟨hx,hy,i,j⟩,e⟩
  · rintro ⟨x,y,⟨hx,hy,i,j⟩,e⟩
    exact ⟨x,hx,y,hy,i,j,e⟩

theorem question_disjunctive (ks : List K) (t : Term V K) {q : Test V}
    (m : q ∈ questions ks t) : Disjunctive q := by
  induction t with
  | empty i => simp [questions] at m
  | leaf v i =>
    simp only [questions,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact flag_disjunctive _ _ _
  | paint i j t ih => exact ih m
  | link i j t ih => exact ih m
  | fork l r il ir =>
    simp only [questions,List.mem_append] at m
    rcases m with (a | b) | (a | b)
    · exact il a
    · exact ir b
    · obtain ⟨ij,_,rfl⟩ := List.mem_map.mp a
      exact panel_disjunctive l r ij
    · obtain ⟨ij,_,rfl⟩ := List.mem_map.mp b
      exact panel_disjunctive r l ij

variable {n : ℕ}

def probe (e : Fin n × Fin n) (x y : Fin n) := decide ((x,y) = e)

def addresses (q : Test (Fin n)) :=
  ((List.finRange n ×ˢ List.finRange n).filter fun e => q (probe e)).map
    fun e => e.1.val * n + e.2.val

def masks (ks : List K) (t : Term (Fin n) K) := (questions ks t).map addresses

def scan (a : List (List ℕ)) (bits : List Bool) :=
  a.map fun row => row.any fun i => bits.getD i false

theorem scan_row {q : Test (Fin n)} (h : Disjunctive q) (bits : List Bool) :
    ((addresses q).any fun i => bits.getD i false) = q (Slots.Machine.relation n bits) := by
  obtain ⟨P,spec⟩ := h
  have one (x y : Fin n) : q (probe (x,y)) = true ↔ P x y := by
    rw [spec]
    constructor
    · rintro ⟨u,v,hp,e⟩
      have eq : (u,v) = (x,y) := of_decide_eq_true e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact hp
    · exact fun hp => ⟨x,y,hp,decide_eq_true rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,spec]
  constructor
  · rintro ⟨i,m,bit⟩
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := List.mem_map.mp m
    exact ⟨x,y,(one x y).mp (List.mem_filter.mp hm).2,bit⟩
  · rintro ⟨x,y,hp,bit⟩
    have m : (x,y) ∈ List.finRange n ×ˢ List.finRange n := by simp [List.mem_product]
    exact ⟨_,List.mem_map.mpr ⟨(x,y),List.mem_filter.mpr ⟨m,(one x y).mpr hp⟩,rfl⟩,bit⟩

theorem scan_eq (ks : List K) (t : Term (Fin n) K) (bits : List Bool) :
    scan (masks ks t) bits = answers ks t (Slots.Machine.relation n bits) := by
  rw [scan,masks,List.map_map,answers]
  apply List.map_congr_left
  intro q hq
  exact scan_row (question_disjunctive ks t hq) bits

theorem masks_size (ks : List K) (t : Term (Fin n) K) :
    csize (masks ks t) ≤ listBudget (t.nodes * (2*ks.length*ks.length+2))
      (listBudget (n*n) (n*n)) := by
  apply listBudget_bound
  · rw [masks,List.length_map]
    exact questions_length _ _
  intro row hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  apply listBudget_bound
  · rw [addresses,List.length_map]
    refine (List.length_filter_le _ _).trans_eq ?_
    rw [List.length_product,List.length_finRange]
  intro i hi
  obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hi
  rw [csize_nat]
  have le := Nat.mul_le_mul_right n (show x.val + 1 ≤ n from x.isLt)
  rw [Nat.succ_mul] at le
  exact (Nat.add_le_add_left (show y.val + 1 ≤ n from y.isLt) (x.val*n)).trans le

theorem pts_scan {M : CostModel} : PTS M fun x : List (List ℕ) × List Bool => scan x.1 x.2 :=
  PTS.map₂ (F := fun (x : List (List ℕ) × List Bool) (row : List ℕ) =>
    row.any fun i => x.2.getD i false) PTS.fst
    (pts_anyB PTS.snd (PTS.getD' PTS.fst.fst'.snd' PTS.snd false))

end HasseJump.Clique.Verifier
