import MathProofs.DyadicRank.StoredBodyShare
import MathProofs.DyadicRank.StoredBodyGraph

/-! The same packed caller accepts the shorter body. The simulation
relates both coordinates for arbitrary weight and direction arrays. -/
noncomputable section
namespace DyadicRank.StoredBody.Runs
open StoredBit StoredLift StoredWalk
variable {n p q : ℕ} (N : Graph n) (a : Fin n)

def make (q p : ℕ) (N : Graph n) (a : Fin n) : Plan q :=
  let t := emitBody p N a
  ⟨n,p,a,lower q t.1,t.2⟩

theorem valid (p q : ℕ) : supplied (make q p N a) := by
  obtain ⟨hl,_,ho,_⟩ := emit_spec (fun _ x _ => x) (fun _ => 0)
    (expr_fits p N a) (t := []) trivial
  let v := fun _ : ℕ => (0 : ZMod q)
  let r := width p n
  exact ⟨lower_legal q v (r := r) hl,lower_spaced q v _ r,lower_live q v (r := r) _ ho⟩

theorem cursor_eq (p q : ℕ) :
    let c := make q p N a
    Stream.cursor (c.body ++ blank c) + 6*savings p (work N) = cells p N := by
  change Stream.cursor (lower q (emitBody p N a).1 ++ ports (fun _ => 0) (width p n)) + _ = _
  rw [lower_cursor,cursor,Nat.add_assoc,← Nat.mul_add,count_eq]
  rfl

theorem simulate (p : ℕ) (u : List ℕ) (v d : Weight q) :
    let c := make q p N a
    let k := program q p N a
    (primal c v u,deriv c v d u) = (primal k v u,deriv k v d u) := by
  obtain ⟨hl,_,ho,he⟩ := emit_spec combineJet (loadRow p a u v d) (expr_fits p N a)
    (t := []) trivial
  refine Eq.trans ?_ (program_read p N a u v d).symm
  rw [← expr_eval,← he]
  obtain ⟨hx,hd⟩ := lower_read (r := width p n) (assign n a.val u v)
    (tangent n (width p n) u v d) (emitBody p N a).1 hl ho
  exact Prod.ext hx hd

theorem grouped_make (z : Pattern.Weight p n) (hp : 0 < p) :
    StoredLift.grouped (make q p N a) N z := by
  intro j u hu
  let v := StoredLift.weights q z
  refine Eq.trans ?_ (grouped_program (q := q) N a z hp j u hu)
  cases j with
  | none => exact congrArg Prod.fst (simulate N a p u v v)
  | some j => exact congrArg Prod.snd (simulate N a p u v (direction v j))

end DyadicRank.StoredBody.Runs
