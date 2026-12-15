import MathProofs.TomarPencil.Ledger

/-! From the color of the unique meeting of two cells to a subset of
unblocked links. The quota is summed over the same nine zeros in any
layout order. -/
namespace TomarPencil
open Tiles Tiles.Ledger Finset

namespace Tiles.Ledger

def charge : List ℕ → List ℕ → ℕ
  | m::ms, a::as => scale m * a + charge ms as
  | _, _ => 0

theorem charge_eq (l : List Cell) (f d : Cell → ℕ) :
    charge (l.map f) (l.map d) = (l.map fun z => scale (f z) * d z).sum := by
  induction l <;> simp [charge, *]

def allowed (t a : List ℕ) :=
  let s := charge t a
  decide (s ≤ target) && accepts (links t) (target-s)

end Tiles.Ledger

namespace Board.Numbered
variable {P L : Type*} [DecidableEq P] [DecidableEq L]
  {B : Board P L} {s : Columns.TypeCode} (N : B.Numbered (profile s))
  {p q r : Fin 3} {x : Cell}
  (V : B.View (N.packet p) (N.zero x)) {f : Cell → ℕ} {l : List Cell}

theorem billed (h : B.Sieved) (q : Fin 3) (o : l.Perm nine)
    (ink : ∀ z, V.Prints (N.zero z) (f z)) :
    charge (l.map f) (l.map fun z => valAt (profile s z) q) =
      ∑ i, wt i * ∑ z ∈ B.ends (V.cell i), B.deficit (N.packet q) z := by
  let g (i : Cell) (z : P) :=
    (if z ∈ B.ends (V.cell i) then wt i else 0) * B.deficit (N.packet q) z
  have eq (i) :
      wt i * (∑ z ∈ B.ends (V.cell i), B.deficit (N.packet q) z) =
      ∑ z ∈ B.Z, g i z := by
    have t : B.Z.filter (fun z => z ∈ B.ends (V.cell i)) = B.ends (V.cell i) := by
      ext z
      exact mem_filter.trans (and_iff_right_of_imp (fun e => (h.valid.edge _ _ (V.mem i)).2.1 e))
    simp only [g,ite_mul,zero_mul,← sum_filter,t,mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  have per := (o.map N.zero).trans N.nine_perm
  have e : B.Z = (l.map N.zero).toFinset := by
    ext z
    rw [List.mem_toFinset,per.mem_iff,mem_toList]
  rw [charge_eq,e,List.sum_toFinset _ (per.symm.nodup (nodup_toList _)),List.map_map]
  congr 1
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,g,scale,← sum_eq,← ink z _,N.col]
  rw [sum_mul]

theorem accepted (h : B.Sieved) (a : p ≠ q) (b : p ≠ r) (d : q ≠ r)
    (o : l.Perm nine) (ink : ∀ z, V.Prints (N.zero z) (f z)) :
    allowed (l.map f) (l.map fun z => valAt (profile s z) q) = true := by
  obtain ⟨C⟩ := h.colors (N.packet p)
  have α := N.packet.injective.ne a
  have β := N.packet.injective.ne b
  have γ := N.packet.injective.ne d
  let c (i j) := C.count (N.packet r) (V.cell i) (V.cell j)
  have bound (i j) : c i j ≤ B.link (V.cell i) (V.cell j) :=
    (Nat.le_add_right ..).trans (C.total h (V.mem i) α β γ (V.mem j)).le
  have apart (i j) (u : c i j ≠ 0) :
      Disjoint (B.ends (V.cell i)) (B.ends (V.cell j)) ∧ far i j = true := by
    have v := bound i j
    unfold link at v
    split at v
    · rename_i w
      exact ⟨w.1,(V.post _ _).mpr w.2⟩
    omega
  have good : accepts (links (l.map f)) (∑ i, wt i * ∑ j, c i j) = true := by
    apply cost_sum _ c (fun _ _ => C.symm _ _ _)
      (fun i j => (bound i j).trans (link_bound ..))
    · intro i
      by_contra n
      have v := (apart i i n).2
      simp [far] at v
    intro i j t n
    obtain ⟨u,v⟩ := apart i j n
    apply links_mem (places_mem _ _ t v (fun y =>
      disjoint_left.mp u ((V.diag _).mp y.1) ((V.diag _).mp y.2)))
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hm
    rw [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    exact (fun w =>
      disjoint_left.mp u ((ink z i).mp (Bool.and_eq_true_iff.mp w).1)
        ((ink z j).mp (Bool.and_eq_true_iff.mp w).2))
  have cost :
      (∑ i, wt i * ∑ j, c i j) + charge (l.map f) (l.map fun z => valAt (profile s z) q)
      = target := by
    rw [N.billed V h _ o ink,← sum_add_distrib,target,← sum_eq,Nat.mul_comm,sum_mul]
    apply sum_congr rfl
    intro i _
    have t := C.mass (V.mem i) α β γ
    rw [V.grid,sum_image V.inj.injOn] at t
    rw [← Nat.mul_add,t]
  unfold allowed
  dsimp only
  rw [← cost,Nat.add_sub_cancel]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_add_left ..),good⟩

end Board.Numbered
end TomarPencil
