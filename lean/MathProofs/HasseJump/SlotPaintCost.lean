import MathProofs.HasseJump.SlotViewCost
import MathProofs.HasseJump.SlotLocal

/-! # Cost of coalescing extrema

Only the value of a chosen extremum is observable. Scan all the
extremizers, which agree in rank, and test uniqueness separately.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open Extrema Finset HasseTreedepth Param
open scoped Classical
variable {M : CostModel} {A : Type} [Code A] {X Y : A → Pins}
  {D : A → Bool} {S : A → View Colour} {F : A → Token → ℕ}
  {I : A → Token} {Q : A → Colour → Colour}

private theorem check_toward {U V : A → ℕ} (d : PTS M D) (u : PTS M U) (v : PTS M V) :
    Check M fun a => toward (D a) (U a) (V a) := by
  refine ⟨_,PTS.cond' d (PTS.le' u v) (PTS.le' v u),fun a => ?_⟩
  cases h : D a <;> simp [toward,h]

theorem check_best (s : PTS M fun a => tokens (X a)) (d : PTS M D)
    (f : LevelCost M F) (i : PTS M I) :
    Check M fun a => Best (X a) (D a) (F a) (I a) :=
  (Check.mem s i).both (Check.every (P := fun a j => toward (D a) (F a j) (F a (I a)))
    s (check_toward (pts_up d) (f.read PTS.fst PTS.snd) (pts_up (f.read PTS.ident i))))

theorem check_ready (s : PTS M fun a => tokens (X a)) (d : PTS M D)
    (v : Readable M S) :
    Check M fun a => Extrema.Ready (X a) (D a) (S a).1 (S a).2 := by
  have cmp : Check M fun z : (A × Token) × Token =>
      Best (X z.1.1) (D z.1.1) (S z.1.1).1 z.2 :=
    check_best (X := fun z : (A × Token) × Token => X z.1.1) (pts_up (pts_up s)) (pts_up (pts_up d))
      (v.level.pull PTS.fst.fst') PTS.snd
  have uniq : Check M fun z : A × Token =>
      ∀ j ∈ X z.1, Best (X z.1) (D z.1) (S z.1).1 j → j = z.2 :=
    Check.every (X := fun z : A × Token => X z.1)
      (P := fun z j => Best (X z.1) (D z.1) (S z.1).1 j → j = z.2)
      (pts_up s) (cmp.implies (Check.pinEq PTS.snd PTS.fst.snd'))
  have best : Check M fun z : A × Token => Best (X z.1) (D z.1) (S z.1).1 z.2 :=
    check_best (X := fun z : A × Token => X z.1) (pts_up s) (pts_up d) (v.level.pull PTS.fst) PTS.snd
  let test := fun a i => Best (X a) (D a) (S a).1 i → (S a).2 i ∧
    ∀ j ∈ X a, Best (X a) (D a) (S a).1 j → j = i
  refine (Check.every s (P := test) (best.implies (v.free.both uniq))).equiv fun a => ?_
  constructor
  · intro h i hi
    exact ⟨(h i hi.1 hi).1,fun j hj => (h i hi.1 hi).2 j hj.1 hj⟩
  · intro h i _ hi
    exact ⟨(h i hi).1,fun j _ hj => (h i hi).2 j hj⟩

theorem pts_extreme (s : PTS M fun a => tokens (X a)) (d : PTS M D)
    (f : LevelCost M F) : PTS M fun a => F a (Extrema.pick (X a) (D a) (F a)) := by
  have best : Check M fun z : A × Token => Best (X z.1) (D z.1) (F z.1) z.2 :=
    check_best (X := fun z : A × Token => X z.1) (pts_up s) (pts_up d) (f.pull PTS.fst) PTS.snd
  let winners := fun a => (tokens (X a)).filter fun i => decide (Best (X a) (D a) (F a) i)
  have w : PTS M winners := PTS.filter₂
    (P := fun a i => decide (Best (X a) (D a) (F a) i)) s best.run
  have nonempty : Check M fun a => (X a).Nonempty := by
    refine (Check.natEq (PTS.length' s) (PTS.const 0)).neg.equiv fun a => ?_
    rw [token_length,card_eq_zero,nonempty_iff_ne_empty]
  let fallback := Classical.choice (inferInstance : Nonempty Token)
  refine (nonempty.branch (pts_maxList (f.values w))
    (f.read PTS.ident (PTS.const fallback))).of_eq fun a => ?_
  by_cases h : (X a).Nonempty
  · rw [ite_eq_left h]
    have top := picked h (D a) (F a)
    apply le_antisymm
    · exact le_maxList_of_mem (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨token_mem.mpr top.1,decide_eq_true top⟩))
    · apply maxList_le
      intro n hn
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
      exact (Best.eq (of_decide_eq_true (List.mem_filter.mp hj).2) top).le
  · rw [ite_eq_right h,Extrema.pick,dite_eq_right h]

theorem pts_sources (s : PTS M fun a => tokens (X a))
    (q : PTS M fun z : A × Colour => Q z.1 z.2) (i : PTS M I) :
    PTS M fun a => tokens (sources (X a) (Q a) (I a)) := by
  have image : PTS M fun z : A × Token => (Q z.1 z.2.1,z.2.2) :=
    ((PTS.fst.pair PTS.snd.fst').comp q).pair PTS.snd.snd'
  have p := Check.pinEq image (pts_up i)
  refine ((PTS.filter₂ (P := fun a j => decide ((Q a j.1,j.2) = I a)) s p.run).comp
    pts_tokens).of_eq fun a => ?_
  apply congrArg tokens
  ext j
  simp only [sources,mem_filter,List.mem_toFinset,List.mem_filter,token_mem,decide_eq_true_eq,
    Prod.ext_iff]

theorem read_paint (x : PTS M fun a => tokens (X a)) (y : PTS M fun a => tokens (Y a))
    (q : PTS M fun z : A × Colour => Q z.1 z.2) (v : Readable M S) :
    Readable M fun a => paint (X a) (Y a) (Q a) (S a) := by
  have src : PTS M fun z : A × Token => tokens (sources (X z.1) (Q z.1) z.2) :=
    pts_sources (X := fun z : A × Token => X z.1) (Q := fun z => Q z.1) (pts_up x)
      ((PTS.fst.fst'.pair PTS.snd).comp q) PTS.snd
  exact read_norm (F := fun a j => (S a).1 (Extrema.pick (sources (X a) (Q a) j) j.2 (S a).1))
    (P := fun a j => Extrema.Ready (sources (X a) (Q a) j) j.2 (S a).1 (S a).2)
    y (pts_extreme src PTS.snd.snd' (v.level.pull PTS.fst))
    (check_ready src PTS.snd.snd' (v.pull PTS.fst))

end HasseJump.Clique.Slots.Syntax.Compiler
