import MathProofs.HasseJump.ExpressionProfileSearch
import MathProofs.HasseJump.ExpressionQuotientTime
import MathProofs.HasseJump.ExpressionFromOrder

/-! # Cost of shortest expression discovery on the quotient and expansion -/

namespace HasseJump.Clique.Search.Profiles
open HasseTreedepth Param Slots.Syntax

variable {M : CostModel}

theorem pts_scatter : PTS M fun x : ℕ × List ℕ => scatter x.1 x.2 := by
  have i : PTS M fun x : ℕ × List ℕ => x.1 := PTS.fst
  have xs : PTS M fun x : ℕ × List ℕ => x.2 := PTS.snd
  have leaf : PTS M fun z : (ℕ × List ℕ) × ℕ => ((1,z.1.1,z.2) : OpCode) :=
    (PTS.const 1).pair (PTS.fst.fst'.pair PTS.snd)
  have empty : PTS M fun x : ℕ × List ℕ => ((0,x.1,0) : OpCode) :=
    (PTS.const 0).pair (i.pair (PTS.const 0))
  exact PTS.cond' (PTS.eq' (PTS.length' xs) (PTS.const 0))
    (PTS.cons' empty (PTS.const []))
    (PTS.append' (PTS.map₂ (F := fun (x : ℕ × List ℕ) j => ((1,x.1,j) : OpCode)) xs leaf)
      (PTS.map₂ (F := fun _ _ => ((2,0,0) : OpCode))
        (PTS.range' ((PTS.length' xs).sub (PTS.const 1))) (PTS.const (2,0,0))))

theorem pts_names : PTS M fun x : Poset × ℕ => names x.1 x.2 :=
  PTS.filter₂ (P := fun (x : Poset × ℕ) j => decide ((labels x.1).getD j 0 = x.2))
    (PTS.range' ((PTS.fst.comp pts_posetCode).comp pts_N))
    (PTS.eq' (PTS.getD' (pts_up (PTS.fst.comp pts_labels)) PTS.snd 0) PTS.fst.snd')

theorem pts_spread : PTS M fun x : Poset × OpCode => spread x.1 x.2 := by
  have xs : PTS M fun x : Poset × OpCode => names x.1 x.2.2.2 :=
    (PTS.fst.pair PTS.snd.snd'.snd').comp pts_names
  exact PTS.cond' (PTS.eq' PTS.snd.fst' (PTS.const 1))
    ((PTS.snd.snd'.fst'.pair xs).comp pts_scatter) (PTS.cons' PTS.snd (PTS.const []))

theorem pts_inflate : PTS M fun x : Poset × Source => inflate x.1 x.2 := by
  have n : PTS M fun x : Poset × Source => x.1.code.N :=
    (PTS.fst.comp pts_posetCode).comp pts_N
  exact PTS.snd.fst'.pair (n.pair
    (PTS.flatMap₂ (F := fun (x : Poset × Source) => spread x.1)
      PTS.snd.snd'.snd' ((PTS.fst.fst'.pair PTS.snd).comp pts_spread)))

def budget (d : Bool) (p : Poset) :=
  capacity (quotient p).code.N (width d p) + p.code.N

theorem input_time (M : CostModel) (d : Bool) :
    Within M (budget d) (fun p => p) := by
  have n : PolyIn (fun p : Poset => p.code.N) (budget d) :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have size := PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n
  obtain ⟨u,h,t⟩ := (PTS.ident (M := M) (α := Poset)).1
  exact ⟨⟨u,h,PolyIn.comp (f := id) t size⟩,size⟩

theorem discover_time (M : CostModel) (d : Bool) :
    Within M (budget d) (discover d) := by
  have search : Within M (fun p => effort p (width d p)) (original d) := by
    cases d with
    | true => exact directed_time M
    | false => exact cover_time M
  have lim : PolyIn (fun p => effort (quotient p) (width d (quotient p))) (budget d) := by
    apply PolyIn.self.mono
    intro p
    rw [effort,width_eq]
    exact Nat.add_le_add_left (size_le p) _
  have start := input_time M d
  have small := (start.post pts_quotient).comp search lim
  exact (start.pair small).post pts_inflate

end HasseJump.Clique.Search.Profiles
