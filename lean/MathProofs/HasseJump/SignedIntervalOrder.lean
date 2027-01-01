import MathProofs.HasseJump.SignedKernelOrder

/-! # Keeping the original names while thinning the order

Work inside closed intervals between active vertices. A strict comparison
survives there if its own closed interval meets the active set. All covers
of the new order therefore touch that set. No coordinates are renumbered.
-/

namespace HasseJump.Clique.Active.Interval
open HasseTreedepth Param CountProgram
open Targets (Source)

variable (x : Source)

def edge (i j : ℕ) := entry (rowsOf x.1.code.lt) i j

def lower (i : ℕ) := incident x i || (endpoints x).any fun a => edge x a i

def upper (j : ℕ) := incident x j || (endpoints x).any fun b => edge x j b

def across (i j : ℕ) :=
  (incident x i || incident x j) || (endpoints x).any fun a => edge x i a && edge x a j

def keep (i j : ℕ) := (edge x i j && lower x i) && (upper x j && across x i j)

variable (i j : Fin x.1.code.N)

theorem edge_iff : edge x i.val j.val = true ↔ x.1.code.rel i j := by
  rw [edge,entry_rowsOf x.1.code i.isLt j.isLt] <;> exact Iff.rfl

theorem across_iff :
    across x i.val j.val = true ↔ (active x i ∨ active x j) ∨
      ∃ z, active x z ∧ x.1.code.rel i z ∧ x.1.code.rel z j := by
  rw [across,Bool.or_eq_true,Bool.or_eq_true,List.any_eq_true]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,m,h⟩
    let z : Fin x.1.code.N := ⟨a,List.mem_range.mp (List.mem_filter.mp m).1⟩
    exact ⟨z,(mem_endpoints x z).mp m,((edge_iff x i z).mp (Bool.and_eq_true_iff.mp h).1),
      (edge_iff x z j).mp (Bool.and_eq_true_iff.mp h).2⟩
  · rintro ⟨z,az,h,k⟩
    exact ⟨z.val,(mem_endpoints x z).mpr az,Bool.and_eq_true_iff.mpr
      ⟨(edge_iff x i z).mpr h,(edge_iff x z j).mpr k⟩⟩

theorem keep_iff :
    keep x i.val j.val = true ↔
      (x.1.code.rel i j ∧ lower x i.val = true) ∧
      upper x j.val = true ∧ ((active x i ∨ active x j) ∨
        ∃ z, active x z ∧ x.1.code.rel i z ∧ x.1.code.rel z j) := by
  simp only [keep,Bool.and_eq_true,edge_iff,across_iff]

def thin : Poset where
  code := ⟨x.1.code.N,fun i j => keep x i.val j.val⟩
  isPoset := by
    show IsStrictOrder _ (fun i j : Fin x.1.code.N => keep x i.val j.val = true)
    refine { irrefl := fun i h => x.1.isPoset.irrefl i ((keep_iff x i i).mp h).1.1,
             trans := ?_ }
    intro a b c f g
    obtain ⟨⟨ab,lo⟩,_⟩ := (keep_iff x a b).mp f
    obtain ⟨⟨bc,_⟩,hi,mid⟩ := (keep_iff x b c).mp g
    refine (keep_iff x a c).mpr ⟨⟨x.1.isPoset.trans a b c ab bc,lo⟩,hi,?_⟩
    rcases mid with (act | act) | ⟨z,act,bz,zc⟩
    · exact .inr ⟨b,act,ab,bc⟩
    · exact .inl (.inr act)
    · exact .inr ⟨z,act,x.1.isPoset.trans a b z ab bz,zc⟩

theorem sub (h : (thin x).code.rel i j) : x.1.code.rel i j :=
  ((keep_iff x i j).mp h).1.1

theorem between (ai : active x i) (aj : active x j) {z : Fin x.1.code.N}
    (a : x.1.code.rel i z) (b : x.1.code.rel z j) :
    (thin x).code.rel i z ∧ (thin x).code.rel z j := by
  have hi : upper x z.val = true := Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨j.val,(mem_endpoints x j).mpr aj,(edge_iff x z j).mpr b⟩))
  have lo : lower x z.val = true := Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨i.val,(mem_endpoints x i).mpr ai,(edge_iff x i z).mpr a⟩))
  exact ⟨(keep_iff x i z).mpr
    ⟨⟨a,Bool.or_eq_true_iff.mpr (.inl ai)⟩,hi,.inl (.inl ai)⟩,
    (keep_iff x z j).mpr
    ⟨⟨b,lo⟩,Bool.or_eq_true_iff.mpr (.inl aj),.inl (.inr aj)⟩⟩

theorem cover (ai : active x i) (aj : active x j) (h : Covers x.1.code.rel i j) :
    Covers (thin x).code.rel i j :=
  ⟨(keep_iff x i j).mpr
    ⟨⟨h.1,Bool.or_eq_true_iff.mpr (.inl ai)⟩,Bool.or_eq_true_iff.mpr (.inl aj),
      .inl (.inl ai)⟩,
    fun z a b => h.2 z (sub x i z a) (sub x z j b)⟩

theorem touched (h : Covers (thin x).code.rel i j) : active x i ∨ active x j := by
  obtain ⟨⟨_,lo⟩,hi,mid⟩ := (keep_iff x i j).mp h.1
  rcases mid with hit | ⟨z,az,iz,zj⟩
  · exact hit
  exact (h.2 z ((keep_iff x i z).mpr
    ⟨⟨iz,lo⟩,Bool.or_eq_true_iff.mpr (.inl az),.inl (.inr az)⟩)
    ((keep_iff x z j).mpr
    ⟨⟨zj,Bool.or_eq_true_iff.mpr (.inl az)⟩,hi,.inl (.inl az)⟩)).elim

end HasseJump.Clique.Active.Interval
