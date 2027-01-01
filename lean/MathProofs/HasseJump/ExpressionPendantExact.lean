import MathProofs.HasseJump.ExpressionPendantRay
import MathProofs.HasseJump.ExpressionPendantMixed

/-! # An exact search independent of the length of a pendant path -/

namespace HasseJump.Clique.Search.Pendant
open HasseTreedepth Param Term Finset Exterior
open Profiles (target width)

namespace Ray
variable {p : Poset} {n k : ℕ} (q : Ray p n) (d : Bool) (long : 4 ≤ n)

theorem socket (i : Fin 4) :
    (q.strip d long).Socket i (suffixSet q.names i.val) := by
  refine ⟨(suffix_mem _ _ _).mpr ⟨⟨i.val,by omega⟩,le_rfl,rfl⟩,?_,?_,?_⟩
  · intro x m
    obtain ⟨j,h,e⟩ := (suffix_mem q.names 4 x).mp m
    exact (suffix_mem _ _ _).mpr ⟨j,i.isLt.le.trans h,e⟩
  · intro x m
    obtain ⟨j,h,rfl⟩ := (suffix_mem _ _ _).mp m
    by_cases le : 4 ≤ j.val
    · exact .inr ((suffix_mem _ _ _).mpr ⟨j,le,rfl⟩)
    exact .inl ⟨⟨j.val+1,by omega⟩,Nat.succ_pos _,rfl⟩
  · intro x nx w mw e
    obtain ⟨j,h,rfl⟩ := (suffix_mem _ _ _).mp mw
    have a := (tail_adj d p _ _).mp (Or.symm e)
    rcases (q.adj j.val j.isLt x).mp a with eq|⟨lt,eq⟩
    · have same : j.val = i.val := by
        by_contra ne
        apply nx
        exact (suffix_mem _ _ _).mpr ⟨⟨j.val-1,by omega⟩,by simp only; omega,by
          change q.r (j.val-1+1) = x
          rw [Nat.sub_add_cancel (by omega : 1 ≤ j.val),← eq]⟩
      exact ⟨eq.trans (congrArg q.r same),congrArg q.r (congrArg Nat.succ same)⟩
    exact (nx ((suffix_mem _ _ _).mpr ⟨⟨j.val+1,lt⟩,h.trans (Nat.le_succ _),eq.symm⟩)).elim

theorem repair (room : 3 ≤ k) : (q.strip d long).Repair (Fin k) := by
  intro t f i z h
  let j : Fin n := ⟨i.val,by omega⟩
  obtain ⟨u,g⟩ := suffix_piece (p := p) d room q.injective q.path j h.diff
  exact ⟨_,Strip.splice h (q.socket d long i) g (Cuts.no_loop d p)⟩

/-- The guide is independent of how the input vertices are named.
A path shorter than four requires no restrictions on supports. -/
theorem guided (room : 3 ≤ k) {t : Term (Fin p.code.N) (Fin k)}
    (pres : t.Presents d (target d p)) :
    ∃ u : Term (Fin p.code.N) (Fin k), u.Presents d (target d p) ∧
      Guided (ListedTail (extras q.names)) u := by
  by_cases enough : 4 ≤ n
  · exact Strip.normalize (s := q.strip d enough) (asymmetric d p) (q.repair d enough room) pres
  have empty : extras q.names = [] := List.length_eq_zero_iff.mp (by rw [extras_length]; omega)
  rw [empty]
  exact ⟨t,pres,guided_of_all (fun _ => .inr ⟨0,by simp⟩) t⟩

theorem promise (room : 3 ≤ width d p) (pref : extras q.names <+: Woods.order p)
    (small : p.code.N ≤ 36 * (width d p)^2 + n) : Promise d p := by
  obtain ⟨t,pres,_⟩ := (Profiles.original_spec d p).2.2
  refine ⟨_,pref,?_,q.guided d room pres⟩
  rw [live_length pref,extras_length]
  omega

end Ray

def ShortCore (d : Bool) (p : Poset) :=
  ∃ n, ∃ q : Ray p n, 3 ≤ width d p ∧ extras q.names <+: Woods.order p ∧
    p.code.N ≤ 36 * (width d p)^2 + n

theorem short_core (M : CostModel) (d : Bool) :
    Tapes M d (ShortCore d) id ∧ Orders M d (ShortCore d) id := by
  have hit : Tapes M d (ShortCore d) id := by
    apply tapes
    rintro _ ⟨_,q,room,pref,small⟩
    exact q.promise d room pref small
  exact ⟨hit,hit.orders⟩

end HasseJump.Clique.Search.Pendant
