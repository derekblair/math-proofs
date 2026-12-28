import MathProofs.HasseJump.BagActiveCutoffCost
import MathProofs.HasseJump.BagBankFPT

/-! # Sharpness of the new gate for emitting the reduced table

Dependence on the order size now matters even at fixed width. The
necessary condition applies only to output as long as this table.
-/

namespace HasseJump.Frontier.Exact.Active
open HasseTreedepth Param
open HasseJump.Clique.Verifier.PacketDepth (list_depth machine)

def reducedTable (P : Poset) := table P (least P) ((vertices P).length+1)

theorem reduced_length (P : Poset) :
    (reducedTable P).length = 3^(vertices P).length := table_length _ _ _

theorem pts_reduced {M : CostModel} : PTS M fun q : ActivePad => reducedTable q.val.1 := by
  have v : PTS M fun q : ActivePad => q.val := PTS.ident.recode fun _ => rfl
  have power : PolyIn (fun q : ActivePad => 3^(vertices q.val.1).length) csize :=
    v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  exact pts_table v.fst' (pts_least v.fst' power) power

theorem reduced_time (M : CostModel) :
    ∃ τ, M.Runs reducedTable τ ∧ PolyIn τ (fun P => 3^(vertices P).length + csize P) :=
  unpadPower (M := M) (f := reducedTable) (PTS.const 3) (PTS.length' pts_vertices) pts_reduced

variable {A : Poset → Prop}

private theorem orderSize (A : Poset → Prop) :
    PolyIn (fun x : {P : Poset // A P} => csize x.val) Power.scale := by
  have h : PolyIn (fun x : {P : Poset // A P} => x.val.code.N) Power.scale :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  exact PolyIn.comp (f := fun x : {P : Poset // A P} => x.val) polyIn_csize_posets h

theorem affordable_of_fits (M : CostModel) (d : ℕ) (h : ∀ P, A P → fits d P) :
    Power.Affordable M A reducedTable := by
  obtain ⟨τ,run,time⟩ := reduced_time M
  have power : PolyIn (fun x : {P : Poset // A P} => 3^(vertices x.val).length) Power.scale := by
    refine ⟨1,2*d,fun x => ?_⟩
    rw [one_mul,pow_mul,pow_two]
    have a : Power.base x.val ≤ Power.scale x + 1 :=
      (Nat.le_add_right _ x.val.code.N).trans (Nat.le_succ _)
    have b : x.val.code.N + 1 ≤ Power.scale x + 1 :=
      Nat.succ_le_succ (Nat.le_add_left _ _)
    have m := h x.val x.property
    unfold fits at m
    exact m.trans (Nat.pow_le_pow_left (Nat.mul_le_mul a b) _)
  exact ⟨τ,run,PolyIn.comp (f := fun x : {P : Poset // A P} => x.val)
    time (power.add (orderSize A))⟩

private theorem absorb {b n m C e : ℕ} (hb : 2 ≤ b) (le : 3^m ≤ C*(b+n+1)^e) :
    3^m ≤ (b*(n+1))^(C+2*e) := by
  let u := b*(n+1)
  have hu : 2 ≤ u := hb.trans (Nat.le_mul_of_pos_right b (Nat.succ_pos n))
  have bound : b+n+1 ≤ u^2 := by
    have h : b+n+1 ≤ 2*u := by unfold u; nlinarith
    rw [pow_two]
    exact h.trans (Nat.mul_le_mul_right u hu)
  have c : C ≤ u^C :=
    (show C < 2^C from Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hu _)
  rw [pow_add,pow_mul]
  exact le.trans (Nat.mul_le_mul c (Nat.pow_le_pow_left bound e))

theorem fits_of_affordable {f : Poset → Bank} (cost : Power.Affordable treeModel A f)
    (wide : ∀ P, A P → 3^(vertices P).length ≤ (f P).length) :
    ∃ d, ∀ P, A P → fits d P := by
  obtain ⟨τ,run,time⟩ := cost
  obtain ⟨a,c,depth⟩ := machine run
  have power : PolyIn (fun x : {P : Poset // A P} => 3^(vertices x.val).length) Power.scale := by
    refine (((orderSize A).add (PolyIn.const a)).add
      ((PolyIn.const c).mul (time.add (PolyIn.const 1)))).mono ?_
    intro x
    exact ((wide x.val x.property).trans (list_depth (f x.val))).trans (depth x.val)
  obtain ⟨C,e,le⟩ := power
  exact ⟨C+2*e,fun P hp => absorb (Power.base_ge P) (le ⟨P,hp⟩)⟩

theorem affordable_iff_enabled (A : Poset → Prop) :
    Power.Affordable treeModel A reducedTable ↔ ∃ d, ∀ P, A P → enabledAt d P = true := by
  constructor
  · intro cost
    obtain ⟨d,h⟩ := fits_of_affordable cost (fun P _ => (reduced_length P).ge)
    exact ⟨d,fun P hp => (fits_exact d P (h P hp)).1⟩
  · rintro ⟨d,h⟩
    exact affordable_of_fits treeModel (73*d) fun P hp => fits_of_enabled d P (h P hp)

theorem discrete_length (n : ℕ) : (vertices (Power.discrete n)).length = 0 := by
  rw [vertices_length,Finset.card_eq_zero]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y,e⟩ := (in_support (Power.discrete n) x).mp hx
  rcases e with h|h <;> exact Bool.noConfusion (show false = true from h.1)

theorem discrete_exact (n : ℕ) :
    (reducedTable (Power.discrete n)).length = 1 ∧
      (guarded 0 (Power.discrete n)).2.2.1 = 0 := by
  have ok : fits 0 (Power.discrete n) := by simp [fits,discrete_length]
  rw [reduced_length,discrete_length,pow_zero,(fits_exact _ _ ok).2]
  exact ⟨rfl,(least_eq (Power.discrete n)).trans (Power.discrete_width n)⟩

end HasseJump.Frontier.Exact.Active
