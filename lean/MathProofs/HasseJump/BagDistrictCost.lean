import MathProofs.HasseJump.BagDistrictMinimum

/-! # Generating the keys with the local power allowance

The size bound applies even to out-of-range group indices. Decoding
each address from the enumeration needs only a list lookup.
-/

namespace HasseJump.Frontier.Exact.District
open HasseTreedepth Param Transfer.Traversal
open Slices (entries pts_entries)

variable {M : CostModel} {A : Type} [Code A]

theorem pts_words {X : A → List ℕ} {K : A → ℕ} (xs : PTS M X) (k : PTS M K)
    (power : PolyIn (fun a => ((X a).length+1)^(K a)) csize) :
    PTS M fun a => words (X a) (K a) := by
  have bs := Slices.pts_rows (PTS.length' xs) k power
  have val : PTS M fun q : (A × List ℕ) × ℕ => (X q.1.1).getD q.2 0 :=
    PTS.getD' (pts_up (pts_up xs)) PTS.snd 0
  exact PTS.map₂ (F := fun a (w : List ℕ) => w.map fun j => (X a).getD j 0) bs
    (PTS.map₂ (F := fun (q : A × List ℕ) j => (X q.1).getD j 0) PTS.snd val)

variable {P : A → Poset}

theorem pts_panel {W : A → List (List ℕ)} (p : PTS M P) (bs : PTS M W) :
    PTS M fun a => panel (P a) (W a) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have ids := PTS.range' (n.add (PTS.const 1))
  let X := A × List ℕ
  let Y := X × List ℕ
  let Z := Y × ℕ
  have block : PTS M fun q : Z => (List.range ((P q.1.1.1).code.N+1)).map
      fun j => entries (P q.1.1.1) q.1.1.2 q.1.2 q.2 j :=
    PTS.map₂ (F := fun (q : Z) j => entries (P q.1.1.1) q.1.1.2 q.1.2 q.2 j)
      (pts_up (pts_up (pts_up ids))) (pts_entries (pts_up (pts_up (pts_up (pts_up p))))
        PTS.fst.fst'.fst'.snd' PTS.fst.fst'.snd' PTS.fst.snd' PTS.snd)
  have pair : PTS M fun q : Y => (List.range ((P q.1.1).code.N+1)).flatMap fun i =>
      (List.range ((P q.1.1).code.N+1)).map fun j => entries (P q.1.1) q.1.2 q.2 i j :=
    PTS.flatMap₂ (F := fun (q : Y) i => (List.range ((P q.1.1).code.N+1)).map
      fun j => entries (P q.1.1) q.1.2 q.2 i j) (pts_up (pts_up ids)) block
  let f := fun (a : A) b h => (List.range ((P a).code.N+1)).flatMap fun i =>
    (List.range ((P a).code.N+1)).map fun j => entries (P a) b h i j
  exact PTS.flatMap₂ (F := fun a b =>
    (W a).flatMap (f a b)) bs
    (PTS.flatMap₂ (F := fun q : X => f q.1 q.2) (pts_up bs) pair)

theorem pts_keys {K : A → ℕ} (p : PTS M P) (k : PTS M K)
    (power : PolyIn (fun x => (Blocks.largest (P x)+1)^(K x+1)) csize) :
    PTS M fun x => keys (P x) (K x) := by
  have n := (p.comp pts_posetCode).comp pts_N
  have index : PTS M fun q : A × ℕ => (P q.1,q.2) := (pts_up p).pair PTS.snd
  have next : PolyIn (fun q : A × ℕ => (Blocks.largest (P q.1)+1)^(K q.1+1)) csize :=
    PolyIn.comp (f := Prod.fst) power (PTS.fst (M := M)).2
  have w := pts_words (index.comp Blocks.pts_members) (pts_up (k.add (PTS.const 1)))
    (next.mono fun q => Nat.pow_le_pow_left (Nat.succ_le_succ (Blocks.le_largest (P q.1) q.2)) _)
  exact PTS.flatMap₂ (F := fun x g => panel (P x) (words (Blocks.members (P x) g) (K x+1)))
    (PTS.range' (n.add (PTS.const 1))) (pts_panel (pts_up p) w)

end HasseJump.Frontier.Exact.District
