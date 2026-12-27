import JumpStarCost

/-! # From a simple graph matrix to the ordinary clique count

Every natural k is included. Size is the number of vertices, and
k is the sole parameter of the source. This uses only the cost model
of PR #191 and the diameter-four counting hypothesis.
-/

namespace JumpStar.Matrix
open HasseTreedepth Param HasseStarForest CliqueNetwork PartiteClique
open HasseJump.AnchorOrder (Batch fours countFour)

abbrev Input := ℕ × GraphCode

def problem : Parameterized where
  I := Input
  size q := q.2.m
  param := Prod.fst

noncomputable def answer (q : Input) := kcliqueCount q.2.graph q.1

def small (q : Input) := bif decide (q.1 = 0) then 1 else q.2.m

theorem pts_small {M : CostModel} : PTS M small := by
  have k : PTS M fun q : Input => q.1 := PTS.fst
  exact (k.eq' (PTS.const 0)).cond' (PTS.const 1) (PTS.snd.comp pts_m)

noncomputable def run (q : Input) :=
  bif decide (q.1 < 2) then small q else Batch.solve (packet q)

theorem small_eq (g : GraphCode) {k : ℕ} (hk : k < 2) :
    small (k,g) = kcliqueCount g.graph k := by
  classical
  have ok (f : Fin k → Fin g.m) : IsMClique (copies g k) f := by
    intro i j hij
    have lt : i.val < j.val := hij
    omega
  let e : {f : Fin k → Fin g.m // IsMClique (copies g k) f} ≃ (Fin k → Fin g.m) :=
    ⟨Subtype.val,fun f => ⟨f,ok f⟩,fun _ => rfl,fun _ => rfl⟩
  have count : mcliqueCount (copies g k) = g.m^k := by
    refine (Fintype.card_congr e).trans ?_
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  rw [ordered] at count
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
    simpa [small] using count.symm

theorem packet_param (g : GraphCode) {k : ℕ} (hk : 2 ≤ k) :
    Batch.counting.param (packet (k,g)) = k + (k^2+1) := by
  rw [packet_eq g hk]
  exact congrArg (k + ·) (anchors g hk)

theorem run_eq (q : Input) : run q = answer q := by
  obtain ⟨k,g⟩ := q
  by_cases h : k < 2
  · exact (show run (k,g) = small (k,g) by simp [run,h]).trans (small_eq g h)
  have hk := Nat.le_of_not_gt h
  have eq := (read_join (net g hk) (numbering g hk) (by omega) (carry_pos g hk)).trans
    (ordered g k)
  have val : Batch.solve (packetFor (net g hk) (numbering g hk)) = kcliqueCount g.graph k :=
    (congrArg (fun a => a / k.factorial) eq).trans
      (Nat.mul_div_cancel_left _ (Nat.factorial_pos k))
  simp only [run,decide_eq_false h,Bool.cond_false,packet_eq g hk,val,answer]

private def charge (f : ℕ → ℕ) (q : Input) :=
  csize q + 2^q.1 + f (2*(1+2*(pairs q.1).length+q.1))

private theorem fits {f : ℕ → ℕ} {t : Input → ℕ} (p : PolyIn t (charge f)) :
    FPTBound problem t := by
  obtain ⟨c,e,bound⟩ := p
  let w := fun k => k + 2^k + f (2*(1+2*(pairs k).length+k)) + 10
  refine ⟨fun k => c * (w k)^e,2*e,fun q => ?_⟩
  change t q ≤ c * (w q.1)^e * (q.2.m+1)^(2*e)
  rw [mul_assoc,pow_mul,← mul_pow]
  refine (bound q).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
  have graph := q.2.csize_le
  have pos : 1 ≤ (q.2.m+1)^2 := one_le_succ_pow _ _
  have scale := Nat.mul_le_mul_left (q.1 + 2^q.1 + f (2*(1+2*(pairs q.1).length+q.1))) pos
  have code : csize q = q.1 + 1 + csize q.2 + 1 := rfl
  unfold charge w
  rw [add_mul]
  nlinarith

theorem clique_fpt {M : CostModel} (h : FPTComputable M fours countFour) :
    FPTComputable M problem answer := by
  have k : PTS M fun q : Input => q.1 := PTS.fst
  obtain ⟨a,check,pa⟩ := k.lt (PTS.const 2)
  obtain ⟨b,base,pb⟩ := (pts_small (M := M)).1
  obtain ⟨u,make,pu⟩ := (pts_packet (M := M)).1
  obtain ⟨f,⟨v,solve,pv⟩,_⟩ := Batch.solve_time h
  have alg : M.Runs run (fun q => a q + b q + (u q + v (packet q))) :=
    M.branch check base (M.comp make solve)
  refine ⟨_,M.of_eq alg (fun q => (run_eq q).symm),fits (f := f) ?_⟩
  have code : PolyIn (fun q : Input => csize q) (charge f) :=
    PolyIn.self.mono fun q => (Nat.le_add_right _ (2^q.1)).trans (Nat.le_add_right _ _)
  have extra : PolyIn (fun q : Input => 2^q.1 + f (2*(1+2*(pairs q.1).length+q.1)))
      (charge f) := PolyIn.self.mono fun q => by unfold charge; omega
  have budget : PolyIn (fun q => Batch.allowance f (packet q)) (charge f) := by
    refine ((PolyIn.comp (f := id) (pts_packet (M := M)).2 code).add extra).mono fun q => ?_
    change csize (packet q) + 2^q.1 + f (2*(1+2*(pairs q.1).length+q.1)) ≤ _
    exact (Nat.add_assoc _ _ _).le
  exact (PolyIn.comp (f := id) (pa.add pb) code).add
    ((PolyIn.comp (f := id) pu code).add (PolyIn.comp (f := packet) pv budget))

#check clique_fpt
#print axioms Input
#print axioms problem
#print axioms answer
#print axioms small
#print axioms pts_small
#print axioms run
#print axioms small_eq
#print axioms packet_param
#print axioms run_eq
#print axioms clique_fpt

end JumpStar.Matrix
