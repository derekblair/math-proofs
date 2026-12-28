import MathProofs.HasseJump.BagPairsMinimum

/-! # Scanning all neighborhood pairs and generating the reduced keys

The two outer loops choose a component and a single extra vertex.
Both are polynomial. The only power needed for the word generator
uses base two plus the maximum retained population.
-/

namespace HasseJump.Frontier.Exact.Pairs
open HasseTreedepth Param Transfer.Traversal

variable {M : CostModel} {A : Type} [Code A] {P : A → Poset} {I J L : A → ℕ}

theorem pts_edge (p : PTS M P) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => edge (P a) (I a) (J a) := by
  have g := (p.comp pts_posetCode).comp pts_coverRows
  exact (pts_entry g i j).or' (pts_entry g j i)

theorem pts_neighbors (p : PTS M P) (i : PTS M I) :
    PTS M fun a => neighbors (P a) (I a) :=
  PTS.filter₂ (P := fun a => edge (P a) (I a))
    (PTS.range' ((p.comp pts_posetCode).comp pts_N)) (pts_edge (pts_up p) (pts_up i) PTS.snd)

theorem pts_count (p : PTS M P) (i : PTS M I) (j : PTS M J) :
    PTS M fun a => count (P a) (I a) (J a) :=
  PTS.length' (PTS.filter₂ (P := fun a => edge (P a) (J a))
    (pts_neighbors p i) (pts_edge (pts_up p) (pts_up j) PTS.snd))

theorem pts_omitBit (p : PTS M P) (l : PTS M L) (i : PTS M I) :
    PTS M fun a => omitBit (P a) (L a) (I a) := by
  have ns := pts_neighbors p i
  have c : PTS M fun q : (A × ℕ) × ℕ => count (P q.1.1) q.1.2 q.2 :=
    pts_count (pts_up (pts_up p)) PTS.fst.snd' PTS.snd
  exact pts_allB ns (pts_allB (pts_up ns) (PTS.lt' (pts_up (pts_up l)) c))

theorem pts_members (p : PTS M P) (l : PTS M L) (i : PTS M I) :
    PTS M fun a => members (P a) (L a) (I a) :=
  PTS.filter₂ (P := fun a x => !(omitBit (P a) (L a) x)) ((p.pair i).comp Blocks.pts_members)
    (pts_omitBit (pts_up p) (pts_up l) PTS.snd).not'

theorem pts_largest (p : PTS M P) (l : PTS M L) :
    PTS M fun a => largest (P a) (L a) :=
  pts_maxList (PTS.map₂ (F := fun a i => (members (P a) (L a) i).length)
    (PTS.range' ((p.comp pts_posetCode).comp pts_N))
    (PTS.length' (pts_members (pts_up p) (pts_up l) PTS.snd)))

theorem pts_keys (p : PTS M P) (l : PTS M L)
    (power : PolyIn (fun x => (largest (P x) (L x)+2)^(L x+1)) csize) :
    PTS M fun x => keys (P x) (L x) := by
  let X := (A × ℕ) × ℕ
  have n := (p.comp pts_posetCode).comp pts_N
  have ids := PTS.range' (n.add (PTS.const 1))
  have names : PTS M fun q : X => q.2 :: members (P q.1.1) (L q.1.1) q.1.2 :=
    PTS.cons' PTS.snd (pts_members (pts_up (pts_up p)) (pts_up (pts_up l)) PTS.fst.snd')
  have allowance : PolyIn (fun q : X => (largest (P q.1.1) (L q.1.1)+2)^(L q.1.1+1)) csize :=
    PolyIn.comp (f := fun q : X => q.1.1) power (show PTS M (fun q : X => q.1.1) from PTS.fst.fst').2
  have ws := District.pts_words names (pts_up (pts_up (l.add (PTS.const 1))))
    (allowance.mono fun q => Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.succ_le_succ (le_largest (P q.1.1) (L q.1.1) q.1.2))) _)
  let f := fun a g i => District.panel (P a)
    (District.words (i :: members (P a) (L a) g) (L a+1))
  exact PTS.flatMap₂ (F := fun a g => (List.range ((P a).code.N+1)).flatMap (f a g)) ids
    (PTS.flatMap₂ (F := fun q : A × ℕ => f q.1 q.2) (pts_up ids)
      (District.pts_panel (pts_up (pts_up p)) ws))

end HasseJump.Frontier.Exact.Pairs
