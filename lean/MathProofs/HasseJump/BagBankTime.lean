import MathProofs.HasseJump.BagPowerGrowth
import MathProofs.HasseJump.PacketDepth

/-! # When can the tree machine write the full exact-width table?

The machine has to produce the table, including its failure entries.
The lower bound does not apply to the minimum width or a single tape.
-/

namespace HasseJump.Frontier.Exact.Power
open HasseTreedepth Param
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)

def finalTable (P : Poset) := bank P (leastWidth P) (P.code.N+1)

theorem final_length (P : Poset) : (finalTable P).length = 3^P.code.N :=
  bank_length _ _ _

theorem pts_final {M : CostModel} : PTS M fun q : Pad => finalTable q.val.1 := by
  have v : PTS M fun q : Pad => q.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun q : Pad => 3^q.val.1.code.N) csize :=
    v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact pts_finalBank v.fst' (pts_leastWidth v.fst' power) power

theorem final_time (M : CostModel) :
    ∃ τ, M.Runs finalTable τ ∧ PolyIn τ (fun P => 3^P.code.N + csize P) :=
  unpadPower (M := M) (f := finalTable) (PTS.const 3) (pts_posetCode.comp pts_N) pts_final

variable {A : Poset → Prop}

noncomputable def scale (x : {P : Poset // A P}) := base x.val + x.val.code.N

def Affordable (M : CostModel) (A : Poset → Prop) (f : Poset → Bank) : Prop :=
  ∃ τ, M.Runs f τ ∧ PolyIn (fun x : {P : Poset // A P} => τ x.val) scale

private theorem input_poly (A : Poset → Prop) :
    PolyIn (fun x : {P : Poset // A P} => csize x.val) scale := by
  have h : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  exact PolyIn.comp (f := fun x : {P : Poset // A P} => x.val) polyIn_csize_posets h

theorem affordable_of_region (M : CostModel) (d : ℕ) (h : ∀ P, A P → region d P) :
    Affordable M A finalTable := by
  obtain ⟨τ,run,time⟩ := final_time M
  have power : PolyIn (fun x : {P : Poset // A P} => 3^x.val.code.N) scale := by
    refine ⟨1,d,fun x => ?_⟩
    rw [one_mul]
    have le : base x.val ≤ scale x + 1 :=
      (Nat.le_add_right _ x.val.code.N).trans (Nat.le_succ _)
    exact ((region_iff_base d x.val).mp (h x.val x.property)).trans
      (Nat.pow_le_pow_left le _)
  exact ⟨τ,run,PolyIn.comp (f := fun x : {P : Poset // A P} => x.val)
    time (power.add (input_poly A))⟩

theorem region_of_affordable {f : Poset → Bank} (cost : Affordable treeModel A f)
    (wide : ∀ P, A P → 3^P.code.N ≤ (f P).length) :
    ∃ d, ∀ P, A P → region d P := by
  obtain ⟨τ,run,time⟩ := cost
  obtain ⟨a,c,depth⟩ := machine run
  have power : PolyIn (fun x : {P : Poset // A P} => 3^x.val.code.N) scale := by
    refine (((input_poly A).add (PolyIn.const a)).add
      ((PolyIn.const c).mul (time.add (PolyIn.const 1)))).mono ?_
    intro x
    exact ((wide x.val x.property).trans (list_depth (f x.val))).trans (depth x.val)
  obtain ⟨C,e,le⟩ := power
  exact ⟨(factor C e + e)*2,fun P hp =>
    (region_iff_base _ P).mpr (absorb (base_ge P) (le ⟨P,hp⟩))⟩

theorem affordable_iff (A : Poset → Prop) :
    Affordable treeModel A finalTable ↔ ∃ d, ∀ P, A P → active d P = true := by
  rw [uniform_iff A]
  exact ⟨fun h => region_of_affordable h (fun P _ => (final_length P).ge),
    fun ⟨d,h⟩ => affordable_of_region treeModel d h⟩

end HasseJump.Frontier.Exact.Power
