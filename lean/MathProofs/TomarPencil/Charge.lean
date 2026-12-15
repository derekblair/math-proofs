import MathProofs.TomarPencil.ColumnBound

/-! The three aligned triples partition the packet. Summing their bounds
contradicts the incidence mass checked for each of the eleven tests. -/
namespace TomarPencil.Board
open Finset Columns Patterns
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {T : Test}
variable {D E : Finset L} {p : Fin 3}

theorem Diagonal.transfer (d : B.Diagonal p D) (e : B.Diagonal p E) (h : B.Valid)
    (de : Disjoint D E) (f : L → L)
    (hf : ∀ l ∈ D, f l ∈ E ∧ Disjoint (B.posts l) (B.posts (f l)))
    (g : L → ℕ) : ∑ l ∈ D, g (f l) = ∑ m ∈ E, g m := by
  refine sum_bij (fun l _ => f l) (fun l t => (hf l t).1) ?_ ?_ (fun _ _ => rfl)
  · intro l hl m hm eq
    obtain ⟨k,i⟩ := hf l hl
    have j := (hf m hm).2
    rw [← eq] at j
    exact (d.avoid h (e.sub k) (disjoint_left.mp de.symm k)).unique ⟨hl,i.symm⟩ ⟨hm,j.symm⟩
  intro m hm
  obtain ⟨l,⟨hl,t⟩,_⟩ := d.avoid h (e.sub hm) (disjoint_left.mp de.symm hm)
  exact ⟨l,hl,(e.avoid h (d.sub hl) (disjoint_left.mp de hl)).unique (hf l hl) ⟨hm,t.symm⟩⟩

theorem Frame.exclude (F : B.Frame T) (ht : T ∈ tests) : False := by
  obtain ⟨x,hx,y,hy,ne,vx,vy⟩ := F.two ht
  have low (z) (k : z ∈ F.U) (v : F.mark z = base) : B.Diagonal F.p (B.incident z F.p) := by
    have t := (F.h.valid.part _ F.u).2 k
    have e := (F.digits t).1
    rw [v] at e
    exact F.h.diagonal t e.symm
  have d := low x hx vx
  have e := low y hy vy
  have de : Disjoint (B.incident x F.p) (B.incident y F.p) := by
    apply disjoint_left.mpr
    intro l hl k
    exact (F.h.valid.edge _ _ (d.sub hl)).2.2 _ (mem_filter.mp hl).2 _
      (mem_filter.mp k).2 ne _ F.u hx hy
  have f := complement F.h.valid d e de
  have df : Disjoint (B.incident x F.p) (B.grid F.p \ (B.incident x F.p ∪ B.incident y F.p)) :=
    disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (mem_union_left _ i)
  let _ : Nonempty L := by
    obtain ⟨l,_⟩ := card_pos.mp (show 0 < (B.grid F.p).card by rw [F.h.valid.size]; decide)
    exact ⟨l⟩
  have pick : ∀ l ∈ B.incident x F.p, ∃ m n,
      m ∈ B.incident y F.p ∧ n ∈ B.grid F.p \ (B.incident x F.p ∪ B.incident y F.p) ∧
      Disjoint (B.posts l) (B.posts m) ∧ Disjoint (B.posts l) (B.posts n) ∧
        Disjoint (B.posts m) (B.posts n) := by
    intro l hl
    obtain ⟨m,hm,n,hn,a,b,c⟩ := aligned F.h.valid d e de hl
    exact ⟨m,n,hm,hn,a,b,c⟩
  choose! m n hm hn lm ln mn using pick
  have left := d.transfer e F.h.valid de m (fun l hl => ⟨hm l hl,lm l hl⟩) F.charge
  have right := d.transfer f F.h.valid df n (fun l hl => ⟨hn l hl,ln l hl⟩) F.charge
  have k := sum_le_sum (fun l hl =>
    F.aligned_bound ht hx hy ne vx vy d e de hl (hm l hl) (hn l hl) (lm l hl) (ln l hl) (mn l hl))
  rw [sum_add_distrib,sum_add_distrib,left,right,sum_const,d.size,smul_eq_mul,← sum_union de,
    add_comm,sum_sdiff (union_subset d.sub e.sub),F.total] at k
  exact (not_le.mpr (verified _ ht).1) k

end TomarPencil.Board
