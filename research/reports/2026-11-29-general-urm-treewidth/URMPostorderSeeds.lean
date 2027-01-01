import URMPostorderBook
import URMPostorderTemplates

namespace URMForestLift.Reduction.Summary.Bits.Program.Post.Binary
open URMChoice
variable {b d w : ℕ}

/-- Compute the template with integer coefficients at X = 1.
Only taking the unit-price edge changes the local degree. -/
def seeds (u v : State b) : Kind b → Rows (State b) ℤ
  | .inl _ => [(key (initial b),0,1)]
  | .inr (.inl x) => introduce x u
  | .inr (.inr (.inl x)) => forget x u
  | .inr (.inr (.inr (.inl (x,y,r,a)))) => edge 1 x y r a 1 u
  | .inr (.inr (.inr (.inr _))) => join u v

def seedMode : Kind b → Mode
  | .inl _ => .start
  | .inr (.inr (.inr (.inr s))) => .two s
  | _ => .one

theorem seeds_ok (k : Kind b) (u v : State b) (hu : Good u) (hv : Good v) :
    Sound (seeds u v k) ∧ (seeds u v k).length ≤ branches b := by
  rcases k with _|x|x|⟨x,y,r,a⟩|s
  · exact ⟨by simpa only [Sound,seeds,List.mem_singleton,forall_eq] using initial_good b,
      le_trans (by decide : 1 ≤ 2) (two_branches b)⟩
  · exact ⟨sound_intro _ hu,intro_length _ _ hu⟩
  · exact ⟨sound_forget _ hu,drop_length _ _⟩
  · exact ⟨sound_edge _ _ _ _ _ _ hu,edge_length _ _ _ _ _ _ _⟩
  · exact ⟨sound_join hu hv,join_length _ _ hu hv⟩

def seedWord (e : Book b) (d w : ℕ) (x : State b × Value ℤ) : Item b d w :=
  (e.addr x.1,x.2.1,fun i => if i.val = x.2.1.natAbs then (x.2.2 : BitVec _) else 0)

variable (e : Book b) (d w : ℕ)

theorem seed_constant (u : State b) :
    seedWord e d w (u,0,1) = encode e d w (u,0,1) := by
  simp [seedWord,encode,load,Polynomial.coeff_one,apply_ite]

theorem seed_skip (p : Output.Entry b) :
    seedWord e d w (finish 0 1 p) = encode e d w (finish 0 1 p) := by
  simp only [seedWord,encode,load,finish,Polynomial.coeff_intCast_mul]
  congr 2
  funext i
  by_cases h : i.val = 0 <;> simp [h,Polynomial.coeff_one]

theorem seed_take (p : Output.Entry b) :
    seedWord e d w (finish 1 (-1) p) = encode e d w (finish 1 (-Polynomial.X) p) := by
  simp only [seedWord,encode,load,finish,Polynomial.coeff_intCast_mul]
  congr 2
  funext i
  by_cases h : i.val = 1 <;> simp [h,Polynomial.coeff_X,eq_comm (a := 1) (b := i.val)]

def seedBank (k : Kind b) : Bank b d w :=
  ⟨seedMode k,fun i j => (seeds (e.source i) (e.source j) k).map (seedWord e d w)⟩

/-- Ordered equality before padding, including the two edge branches
and the projection sign of each accepted order at a join. -/
theorem seedBank_eq (k : Kind b) : seedBank e d w k = bank e d w (template k) := by
  rcases k with _|x|x|⟨x,y,r,a⟩|s
  · simp only [seedBank,seedMode,seeds,template,bank,batch,List.map_singleton,seed_constant]
  · simp only [seedBank,seedMode,seeds,template,bank,batch,introduce,apply_ite (List.map _),
      List.map_nil,List.map_cons,List.map_map,Function.comp_def,seed_constant]
  · simp only [seedBank,seedMode,seeds,template,bank,batch,forget,List.map_map,
      Function.comp_def,seed_skip]
  · cases r <;> cases a <;>
      simp only [seedBank,seedMode,seeds,template,bank,batch,edge,Bool.false_eq_true,
        ite_true,ite_false,List.map_nil,List.map_append,List.map_map,Function.comp_def,
        seed_skip,seed_take]
  · simp only [seedBank,seedMode,seeds,template,bank,batch,join,List.map_map,
      Function.comp_def,seed_skip]

end URMForestLift.Reduction.Summary.Bits.Program.Post.Binary

#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seeds_ok
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seed_constant
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seed_skip
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seed_take
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Post.Binary.seedBank_eq
