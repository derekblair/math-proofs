import MathProofs.HasseJump.CountingDepth

/-! # A singleton truth table with expensive unary output

The source counts one object at zero and none elsewhere. Its question
uses the value n as declared size. Replace that question by the leaf
2^n with declared size its bit length. Both parameters are constant.
-/

namespace HasseJump.WeightedCNF.Leaf
open HasseTreedepth Param CountingEncode

abbrev initial : ParamProblem where
  I := ℕ
  size := id
  param _ := 0
  Yes n := 2^n = (1 : ℕ)

abbrev binary : ParamProblem where
  I := ℕ
  size := Nat.size
  param _ := 0
  Yes q := q = 1

noncomputable abbrev source : Problem where
  base := initial.toParameterized
  value n := (initial.answer n).toNat

def first (n : ℕ) : List ℕ := [n]
def second (n : ℕ) : List ℕ := [2^n]

private theorem natural : PolyIn (fun n => csize n) initial.size :=
  ⟨1,1,fun n => by change n+1 ≤ 1*(n+1)^1; simp⟩

theorem start (M : CostModel) : WordTable M source initial first := by
  have p : PT M first := (PT.ident.pair (PT.const ())).recode fun _ => rfl
  obtain ⟨a,last⟩ := M.snd (α := ℕ) (β := List Bool)
  obtain ⟨b,zero⟩ := M.const (α := ℕ × List Bool) (0 : ℕ)
  obtain ⟨c,d,bit⟩ := M.getD false
  obtain ⟨j,yes⟩ := M.const (α := ℕ × List Bool) [(1 : ℕ)]
  obtain ⟨k,no⟩ := M.const (α := ℕ × List Bool) ([] : List ℕ)
  let t := a+b+c*(0+1)^d+j+k
  let read := fun z : ℕ × List Bool => bif z.2.getD 0 false then [(1 : ℕ)] else []
  have runs : M.Runs read (fun _ => t) :=
    M.branch (M.comp (M.pair last zero) bit) yes no
  refine ⟨FPTComputable.of_pt p natural,⟨fun _ => 3,1,?_⟩,⟨fun _ => 0,fun _ _ _ => le_rfl⟩,
    ⟨fun _ => 1,1,?_⟩,read,_,?_,runs,fun _ => t+4,0,?_⟩
  · intro n
    exact (show ∀ m : ℕ, m+1+1+1 ≤ 3*(m+1)^1 from by intro m; rw [pow_one]; omega) n
  · intro n q h
    change q ∈ [n] at h
    obtain rfl := List.mem_singleton.mp h
    rw [one_mul,pow_one]
    exact Nat.le_succ _
  · intro n
    change (bif initial.answer n then [(1 : ℕ)] else []) = word (initial.answer n).toNat
    cases initial.answer n <;> rfl
  · intro z
    rw [pow_zero,mul_one]
    apply Nat.add_le_add_left
    unfold read
    cases z.2.getD 0 false <;> decide

def replace (M : CostModel) : TTReduction M initial binary where
  queries := second
  combine ys := ys.any id
  correct n := by
    change (2^n : ℕ) = 1 ↔ ([binary.answer (2^n)].any id) = true
    have eq (x : Bool) : [x].any id = x := by cases x <;> rfl
    rw [eq]
    exact (binary.answer_eq_true _).symm
  computable := by
    have pow : BitPT M fun n : ℕ => 2^n := (BitPT.of_pts (PTS.const 2)).pow PTS.ident
    have p : PT M second := (pow.1.pair (PT.const ())).recode fun _ => rfl
    exact FPTComputable.of_pt p natural
  combine_runs := by
    obtain ⟨c,any⟩ := M.any
    exact ⟨c,1,by simpa only [pow_one] using any⟩
  paramBound _ := 0
  param_le _ _ _ := le_rfl
  size_le := by
    refine ⟨fun _ => 1,1,fun n q h => ?_⟩
    change q ∈ [(2^n : ℕ)] at h
    obtain rfl := List.mem_singleton.mp h
    rw [one_mul,pow_one]
    exact Nat.size_le.mpr (show (2^n : ℕ) < 2^(n+1) from Nat.pow_lt_pow_succ (by decide))
  length_le := ⟨fun _ => 1,0,fun _ => by simp [second]⟩

theorem solved (M : CostModel) : FPT M binary := by
  obtain ⟨a,copy⟩ := M.ident (α := ℕ)
  obtain ⟨b,one⟩ := M.const (α := ℕ) (1 : ℕ)
  have x : PolyIn Nat.size Nat.size := PolyIn.self
  have w := (x.add (PolyIn.const (1 : ℕ).size)).add (PolyIn.const 1)
  have t : PolyIn (fun n => a+b+Op.cost n 1) Nat.size :=
    (PolyIn.const (a+b)).add ((w.mul w).mono fun _ => (pow_two _).le)
  obtain ⟨c,d,h⟩ := t
  exact ⟨fun n => decide (n = 1),fun _ => decide_eq_true_iff,
    _,M.comp (M.pair copy one) M.beq,fun _ => c,d,h⟩

end HasseJump.WeightedCNF.Leaf
