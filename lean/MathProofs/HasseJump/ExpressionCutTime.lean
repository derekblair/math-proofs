import MathProofs.HasseJump.ExpressionCutCost
import MathProofs.HasseJump.GuessCost

/-! # Finding both ends of the palette interval in single exponential time

The machine returns the two numbers. It does not have to produce a
partition tree or an expression.
-/

namespace HasseJump.Clique.Search.Cuts.Numeric
open HasseTreedepth Param
open Frontier.Transfer.Traversal (seek seek_fold nextGuess pts_switch)
open Frontier.Exact (Pad)

private theorem limit (ok : ℕ → Bool) (n i : ℕ) : seek ok n i ≤ i+n := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [seek]
    split
    · omega
    · exact (ih (i+1)).trans (by omega)

variable {M : CostModel} {A : Type} [Code A]

private theorem pts_least {N : A → ℕ} {F : A → ℕ → Bool} (n : PTS M N)
    (test : PTS M fun q : A × ℕ => F q.1 q.2) :
    PTS M fun a => max 1 (seek (F a) (N a) 0) := by
  have k : PTS M fun q : A × ℕ × ℕ => q.2.1 := PTS.snd.fst'
  have op : PTS M fun q : A × ℕ × ℕ => nextGuess (F q.1) q.2.1 :=
    pts_switch ((PTS.fst.pair k).comp test) k (k.add (PTS.const 1))
  have out : PTS M fun a => seek (F a) (N a) 0 := by
    refine (pts_foldl_gen op PTS.ident (PTS.const 0) (PTS.range' n) n.2 ?_).of_eq fun a => ?_
    · intro a i _
      change csize (((List.range (N a)).take i).foldl
        (fun j _ => nextGuess (F a) j) 0) ≤ csize (N a)
      rw [← seek_fold,csize_nat,csize_nat,List.length_take,List.length_range]
      have := limit (F a) (min i (N a)) 0
      omega
    · simpa only [List.length_range] using seek_fold (F a) (List.range (N a)) 0
  refine (PTS.cond' (PTS.le' (PTS.const 1) out) out (PTS.const 1)).of_eq fun a => ?_
  by_cases h : 1 ≤ seek (F a) (N a) 0 <;> simp [max_def,h]

def endpoints (d : Bool) (p : Poset) := (lower d p,upper d p)

theorem pts_endpoints (d : Bool) : PTS M fun z : Pad => endpoints d z.val.1 := by
  have v : PTS M fun z : Pad => z.val := PTS.ident.recode fun _ => rfl
  have cap : PolyIn (fun z : Pad => 3^z.val.1.code.N) csize :=
    v.snd'.2.mono fun z => z.property.trans (by rw [csize_nat]; exact Nat.le_succ _)
  have pow : PolyIn (fun q : Pad × ℕ => 3^q.1.val.1.code.N) csize :=
    PolyIn.comp (f := Prod.fst) cap (PTS.fst (M := M)).2
  have k : PTS M fun q : Pad × ℕ => q.2 := PTS.snd
  have p : PTS M fun q : Pad × ℕ => q.1.val.1 := pts_up v.fst'
  have n := (v.fst'.comp pts_posetCode).comp pts_N
  have a := pts_least (F := fun z : Pad => fun i =>
    test (Profiles.target d z.val.1) i (i+i)) n (pts_test d p k (k.add k) pow)
  have b := pts_least (F := fun z : Pad => fun i =>
    test (Profiles.target d z.val.1) i i) n (pts_test d p k k pow)
  simpa only [endpoints,lower,upper,single,paired,Fintype.card_fin] using a.pair b

theorem time (d : Bool) (M : CostModel) :
    ∃ t, M.Runs (endpoints d) t ∧ PolyIn t (fun p => 2^p.code.N + p.code.N) := by
  obtain ⟨t,run,cost⟩ := Frontier.unpadPower (M := M) (f := endpoints d) (PTS.const 3)
    (pts_posetCode.comp pts_N) (pts_endpoints d)
  let s := fun p : Poset => 2^p.code.N + p.code.N
  have self : PolyIn s s := PolyIn.self
  have size : PolyIn (fun p => p.code.N) s := self.mono fun _ => Nat.le_add_left _ _
  have pow : PolyIn (fun p => 2^p.code.N) s := self.mono fun _ => Nat.le_add_right _ _
  have pow3 : PolyIn (fun p => 3^p.code.N) s := by
    refine (pow.mul pow).mono fun p => ?_
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ 2*2) _
  have order := PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets size
  exact ⟨t,run,PolyIn.comp (f := fun p : Poset => p) cost (pow3.add order)⟩

end HasseJump.Clique.Search.Cuts.Numeric
