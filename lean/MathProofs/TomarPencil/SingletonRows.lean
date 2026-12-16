import MathProofs.TomarPencil.Directions

/-! Every row on a singleton radial contains one cell from each packet and one
extra line through the side containing the singleton index. -/
namespace TomarPencil
open Finset

def facing (i : Fin 4) (p : Fin 3) : Bool := decide (i ∉ side p false)

theorem facing_spec : ∀ i p b, i ∈ side p b ↔ b = facing i p := by decide +kernel

namespace Pencil
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {A : Arc P L}
variable (D : Pencil A) {x : P} {l d : L} {p : Fin 3} {i : Fin 4}

def cells (x : P) (p : Fin 3) := (D.packet p).filter fun l => x ∈ A.pts l
def uses (x : P) (d : L) (p : Fin 3) (b : Bool) :=
  ((A.pencil x).erase d).filter fun l => D.inside l = 0 ∧ D.touches l p b

omit [DecidableEq L] in
theorem cells_total (x : P) : ∑ p, (D.cells x p).card = D.pairCount x := by
  classical
  let B := (A.pencil x).filter fun l => D.z l = 2
  have mem (l) : l ∈ B ↔ D.Two l ∧ x ∈ A.pts l := by
    simp only [B,mem_filter,Arc.mem_pencil,Two]; tauto
  have e (p : Fin 3) : D.cells x p = B.filter (· ∈ D.packet p) := by
    ext l
    simp only [cells,mem_filter,mem,D.mem_packet]; tauto
  have u (l) (hl : l ∈ B) :
      ∑ p : Fin 3, (if l ∈ D.packet p then 1 else 0 : ℕ) = 1 := by
    rw [← card_filter]
    apply unique_card
    simpa only [mem_filter,mem_univ,true_and] using D.packet_partition ((mem l).mp hl).1
  simp_rw [e,card_filter]
  rw [sum_comm,sum_congr rfl u]
  simp [B,pairCount]

theorem cells_sub (hd : d ∈ A.pencil D.o) (x : P) (p) (b) :
    D.cells x p ⊆ D.uses x d p b := by
  intro l hl
  obtain ⟨hk,ha⟩ := mem_filter.mp hl
  have ht := (D.mem_packet.mp hk).1
  obtain ⟨hi,ho⟩ := D.exterior_of_edge ht.1 (Or.inr ht.2)
  have hn : l ≠ d := by rintro rfl; exact ho (A.mem_pencil.mp hd).2
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨hn,A.mem_pencil.mpr ⟨ht.1,ha⟩⟩,
    hi,(D.packet_iff ht b).mp hk⟩

theorem use_count (hx : x ∉ A.K) (hd : d ∈ A.pencil D.o) (ha : d ∈ A.pencil x)
    (hm : D.mark d = {i}) (p) (b) :
    (D.uses x d p b).card = 1 + if b = facing i p then 1 else 0 := by
  obtain ⟨j,k,ne,e⟩ := card_eq_two.mp (side_size p b)
  have ho := (A.mem_pencil.mp hd).2
  have t := D.capacity hx ha ho j k ne
  have w (l) (hl : l ∈ (A.pencil x).erase d) :
      D.exteriorUse j k l = if D.inside l = 0 ∧ D.touches l p b then 1 else 0 := by
    obtain ⟨hn,hl⟩ := mem_erase.mp hl
    have h : D.o ∉ A.pts l := fun a => disjoint_left.mp (A.row_disjoint hx hl ha hn)
      (A.mem_block.mpr ⟨a,D.centre_mem⟩) (A.mem_block.mpr ⟨ho,D.centre_mem⟩)
    have v : A.pts l ∩ D.group p b = A.pts l ∩ (D.X j ∩ D.X k) := by
      rw [D.group_eq p b ne e,inter_erase,erase_eq_of_notMem (fun h' => h (mem_inter.mp h').1)]
    have a := D.touches_once (A.mem_pencil.mp hl).1 h p b
    have pos : D.touches l p b ↔ 0 < (A.pts l ∩ D.group p b).card := card_pos.symm
    unfold exteriorUse overlap
    rw [← v]
    split_ifs <;> grind
  have f (a : Fin 4) : D.hit a d = if a = i then 1 else 0 := by
    have v : A.block d ⊆ D.X a ↔ a = i := by rw [← D.mem_mark,hm,mem_singleton]
    simp [hit,v]
  rw [sum_congr rfl w,← card_filter,f,f] at t
  have v := facing_spec i p b
  rw [e,mem_insert,mem_singleton] at v
  unfold uses
  split_ifs at t ⊢ <;> grind

theorem one_cell (hx : x ∉ A.K) (hd : d ∈ A.pencil D.o) (ha : d ∈ A.pencil x)
    (hm : D.mark d = {i}) (p) : (D.cells x p).card = 1 := by
  have le (q) : (D.cells x q).card ≤ 1 := by
    have k := card_le_card (D.cells_sub hd x q (!(facing i q)))
    rw [D.use_count hx hd ha hm] at k
    cases e : facing i q <;> simp [e] at k <;> exact k
  have u := D.cells_total x
  have m := D.row_profile hx ha (A.mem_pencil.mp hd).2
  have k := (D.single_radial hd hm).2
  have s : D.pairCount x = 3 := by omega
  have eq : ∑ q : Fin 3, (D.cells x q).card = ∑ _ : Fin 3, 1 := by rw [u,s]; simp
  by_contra h
  exact (ne_of_lt (sum_lt_sum (fun q _ => le q)
    ⟨p,mem_univ _,lt_of_le_of_ne (le p) h⟩)) eq

theorem one_extra (hx : x ∉ A.K) (hd : d ∈ A.pencil D.o) (ha : d ∈ A.pencil x)
    (hm : D.mark d = {i}) (p) :
    (D.uses x d p (facing i p) \ D.cells x p).card = 1 := by
  rw [card_sdiff_of_subset (D.cells_sub hd x p _),D.use_count hx hd ha hm,D.one_cell hx hd ha hm]
  simp

end Pencil
end TomarPencil
