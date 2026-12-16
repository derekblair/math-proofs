import MathProofs.TomarPencil.SymbolRows

/-! The same symbol has the same frequency in each cyclic rotation.
Together with the reverse order this accounts for its appearances on
one marked side, except for a single diagonal occurrence in column five. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

def rows := Q.pickup T.rows

def rev : S.Selection U D o :=
  ⟨Q.V,Q.W,Q.X,Q.quad,Q.I,Q.H,Q.J,Q.i,Q.h,Q.j,Q.ih,Q.ij,Q.jh.symm,Q.parts,Q.lines⟩

theorem mem_rows : l ∈ Q.rows ↔ Q.inSquare l := by
  simp only [rows,pickup,mem_filter,inSquare]
  tauto

theorem subset_rows : Q.rows ⊆ T.rows := filter_subset _ _

theorem positions (r : l ∈ T.rows) :
    S.marksIn Q.V Q.I l + S.marksIn Q.V Q.J l + S.marksIn Q.V Q.H l = 1 ∧
    S.marksIn Q.W Q.I l + S.marksIn Q.W Q.J l + S.marksIn Q.W Q.H l = 1 ∧
    S.marksIn Q.X Q.I l + S.marksIn Q.X Q.J l + S.marksIn Q.X Q.H l = 1 :=
  ⟨Q.side_total r Q.quad.v Q.quad.uv.symm,Q.side_total r Q.quad.w Q.quad.uw.symm,
    Q.side_total r Q.quad.x Q.quad.ux.symm⟩

theorem two_sides (r : l ∈ T.rows) :
    (S.marksIn Q.V Q.I l = 1 ∧ S.marksIn Q.W Q.J l = 1 → Q.inSquare l) ∧
    (S.marksIn Q.V Q.I l = 1 ∧ S.marksIn Q.X Q.H l = 1 → Q.inSquare l) ∧
    (S.marksIn Q.V Q.I l = 1 ∧ S.marksIn U Q.I l = 0 →
      Q.inSquare l ∨ Q.rev.inSquare l) := by
  have p := Q.positions r
  have i := Q.label_total r Q.i
  have j := Q.label_total r Q.j
  have h := Q.label_total r Q.h
  have u : S.marksIn U Q.I l ≤ 1 := mark_bound Q.quad.u r
  simp only [inSquare,rev,r,true_and]
  omega

theorem freq_pickup (x : P) :
    T.freq Q.rows x = (Q.pickup (T.fiber T.rows x)).card := by
  unfold freq fiber rows pickup
  rw [filter_filter,filter_filter]
  congr 1
  ext
  simp only [mem_filter]
  tauto

theorem three_marks (i : x ∈ V) (v : V ∈ T.columns)
    (a : V ≠ Q.V) (b : V ≠ Q.W) (c : V ≠ Q.X) :
    ∑ l ∈ T.fiber T.rows x, Q.weight3 l = 9 := by
  obtain ⟨I⟩ := Q.parts.small _ Q.i
  obtain ⟨J⟩ := Q.parts.small _ Q.j
  obtain ⟨H⟩ := Q.parts.small _ Q.h
  unfold weight3
  rw [sum_add_distrib,sum_add_distrib,marks_fiber Q.quad.v v a i,marks_fiber Q.quad.w v b i,
    marks_fiber Q.quad.x v c i,I.three _ (mem_erase.mp Q.quad.v).2 (mem_erase.mp Q.quad.v).1,
    J.three _ (mem_erase.mp Q.quad.w).2 (mem_erase.mp Q.quad.w).1,
    H.three _ (mem_erase.mp Q.quad.x).2 (mem_erase.mp Q.quad.x).1]

theorem turn_freq (i : x ∈ U ∨ x ∈ S.extra) :
    T.freq Q.turn.rows x = T.freq Q.rows x := by
  have e := Q.balance (show T.fiber T.rows x ⊆ T.rows from filter_subset _ _)
  rw [Q.turn.freq_pickup,Q.freq_pickup]
  rcases i with i|i
  · obtain ⟨_,v⟩ := mem_erase.mp Q.quad.u
    rw [Q.three_marks i v Q.quad.uv Q.quad.uw Q.quad.ux,
      Q.turn.three_marks i v Q.quad.uv Q.quad.uw Q.quad.ux] at e
    omega
  have a := (mem_erase.mp Q.quad.v).1.symm
  have b := (mem_erase.mp Q.quad.w).1.symm
  have c := (mem_erase.mp Q.quad.x).1.symm
  rw [Q.three_marks i S.column a b c,Q.turn.three_marks i S.column a b c] at e
  omega

omit [DecidableEq L] in
theorem touches (r : l ∈ T.rows) (v : V ∈ S.cols) :
    (∃ x ∈ V ∩ Y, x ∈ T.symbols l) ↔ S.marksIn V Y l = 1 := by
  constructor
  · rintro ⟨x,i,b⟩
    rw [mark_symbol r v (mem_inter.mp i).1 b,ite_eq_left (mem_inter.mp i).2]
  intro h
  obtain ⟨x,i,b⟩ := symbol_in r (mem_erase.mp v).2
  rw [mark_symbol r v i b] at h
  exact ⟨x,mem_inter.mpr ⟨i,by split at h <;> simp_all only [Nat.zero_ne_one]⟩,b⟩

theorem diagonal (A : T.Subarray S.extra Q.I) (r : l ∈ T.rows) :
    l ∈ A.rows ↔ S.marksIn Q.V Q.I l = 1 ∧ S.marksIn U Q.I l = 1 := by
  constructor
  · exact fun t => ⟨marks_one Q.quad.v r A t,marks_one Q.quad.u r A t⟩
  rintro ⟨v,u⟩
  obtain ⟨x,i,b⟩ := (touches r Q.quad.v).mpr v
  obtain ⟨y,j,c⟩ := (touches r Q.quad.u).mpr u
  obtain ⟨nu,cu⟩ := mem_erase.mp Q.quad.u
  obtain ⟨nv,cv⟩ := mem_erase.mp Q.quad.v
  obtain ⟨m,⟨h,s,t⟩,_⟩ := A.pairs _ cu nu _ cv nv Q.quad.uv _ j _ i
  have k := (T.orthogonal _ cu _ cv Q.quad.uv _ (mem_inter.mp j).1 _ (mem_inter.mp i).1).unique
    ⟨A.sub h,s,t⟩ ⟨r,c,b⟩
  exact k ▸ h

theorem split_freq (A : T.Subarray S.extra Q.I) (i : x ∈ V) (v : V ∈ T.columns)
    (n : V ≠ Q.V) :
    T.freq Q.rows x + T.freq Q.rev.rows x + T.freq A.rows x = 3 := by
  let B := T.fiber T.rows x
  have h (R) (sub : R ⊆ T.rows) :
      T.freq R x = ∑ l ∈ B, if l ∈ R then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    have eq : T.fiber R x = B.filter fun l => l ∈ R := by
      ext l
      simp only [fiber,B,mem_filter]
      exact ⟨fun ⟨k,j⟩ => ⟨⟨sub k,j⟩,k⟩,fun ⟨⟨_,j⟩,k⟩ => ⟨k,j⟩⟩
    exact congrArg card eq
  rw [h _ Q.subset_rows,h _ Q.rev.subset_rows,h _ A.sub,← sum_add_distrib,← sum_add_distrib]
  have t : ∑ l ∈ B, S.marksIn Q.V Q.I l = 3 :=
    (marks_fiber Q.quad.v v n i).trans
      (A.three _ (mem_erase.mp Q.quad.v).2 (mem_erase.mp Q.quad.v).1)
  rw [← t]
  refine sum_congr rfl fun l hl => ?_
  have r := (mem_filter.mp hl).1
  have a := (Q.two_sides r).2.2
  have b : S.marksIn U Q.I l ≤ 1 := mark_bound Q.quad.u r
  have c := Q.positions r
  by_cases f : l ∈ Q.rows <;> by_cases g : l ∈ Q.rev.rows <;> by_cases t : l ∈ A.rows <;>
    simp only [f,g,t,ite_true,ite_false] <;>
    simp only [Q.mem_rows,Q.rev.mem_rows,Q.diagonal A r] at f g t <;>
    simp only [inSquare,rev,r,true_and] at a f g <;> omega

theorem common_freq (i : x ∈ U \ Q.I) :
    T.freq Q.rows x + T.freq Q.rev.rows x = 3 := by
  obtain ⟨A⟩ := Q.parts.small _ Q.i
  obtain ⟨a,c⟩ := mem_erase.mp Q.quad.u
  have f := Q.split_freq A (mem_sdiff.mp i).1 c Q.quad.uv
  have z : T.fiber A.rows x = ∅ := by
    apply eq_empty_of_forall_notMem
    intro l h
    exact (mem_sdiff.mp i).2 (A.restrict _ (mem_filter.mp h).1 _ c a
      (mem_inter.mpr ⟨(mem_filter.mp h).2,(mem_sdiff.mp i).1⟩))
  rw [show T.freq A.rows x = 0 from card_eq_zero.mpr z,add_zero] at f
  exact f

theorem extra_freq (i : x ∈ S.extra) :
    T.freq Q.rows x + T.freq Q.rev.rows x = 2 := by
  obtain ⟨A⟩ := Q.parts.small _ Q.i
  have f := Q.split_freq A i S.column (mem_erase.mp Q.quad.v).1.symm
  have j : T.freq A.rows x = 1 := by
    simpa only [freq,fiber,card_eq_one_iff_existsUnique,mem_filter] using A.fifth _ i
  omega

end TomarPencil.TD.Skeleton.Selection
