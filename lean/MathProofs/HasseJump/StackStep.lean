import MathProofs.HasseJump.Traversal

/-! # One coded operation of the fused traversal

The fold needs a polynomial step on *arbitrary* accumulators. Limit inputs to
the exponential routines before calling them. On reachable stacks these
limits leave all bags and interfaces unchanged.
-/
namespace HasseJump.Frontier.Transfer.Traversal
open Binary HasseTreedepth Param Transport

/-- The tag is true for a visit. A join stores its bag in the region field. -/
abbrev Record := Bool × ℕ × List ℕ × List ℕ × Graph
abbrev Store := List Record × List Result

def visitCode (h : ℕ) (d a : List ℕ) (g : Graph) : Record := (true,h,d,a,g)
def joinCode (b : List ℕ) : Record := (false,0,b,[],[])

def encodeJob (xs : List ℕ) : Job → Record
  | .visit h D B H => visitCode h (listing xs D) (listing xs B) H
  | .join b => joinCode b

def encodeStacks (xs : List ℕ) (s : Stacks) : Store := (s.1.map (encodeJob xs),s.2)

def capBoundary (xs : List ℕ) (k : ℕ) (a : List ℕ) :=
  (listing xs a.toFinset).take (5*k+1)

def children (xs : List ℕ) (g : Graph) (k h : ℕ) (d a : List ℕ) (H : Graph)
    (rest : List Record) :=
  let b := capBoundary xs k a
  let q := regions xs k d.toFinset b.toFinset (forkSplit xs g k d b)
  let l := q.2.1
  let r := q.2.2.2.1
  visitCode (h-1) l q.2.2.1 (routeMatrix H l true) ::
    visitCode (h-1) r q.2.2.2.2 (routeMatrix H l false) :: joinCode q.1 :: rest

def tick (xs : List ℕ) (g : Graph) (k : ℕ) (w : Matrix) (s : Store) : Store :=
  let j := s.1.getD 0 (joinCode [])
  let h := j.2.1
  let d := j.2.2.1
  let H := j.2.2.2.2
  let b := d.take (5*k+1)
  let z := s.2
  if s.1.length = 0 then s else
  bif j.1 then
    if h = 0 then (s.1.tail,answer w (.tip b) H :: z) else
    if d.length ≤ 5*k+1 then (s.1.tail,answer w (.tip b) H :: z) else
    (children xs g k h d j.2.2.2.1 H s.1.tail,z)
  else
    if 2 ≤ z.length then
      (s.1.tail,merge b (z.getD 1 ([],[])) (z.getD 0 ([],[])) :: z.tail.tail)
    else s

variable {α β : Type} [Code α] [Code β] {M : CostModel}

/-- Rebuild a tail with indexed reads, without assuming a tail instruction. -/
private theorem pts_tail {L : α → List β} (l : PTS M L) (d : β) :
    PTS M fun a => (L a).tail := by
  have r := PTS.range' ((PTS.length' l).sub (PTS.const 1))
  refine (PTS.map₂ (F := fun a i => (L a).getD (i+1) d) r
    (PTS.getD' (pts_up l) (PTS.snd.add (PTS.const 1)) d)).of_eq fun a => ?_
  cases L a with
  | nil => rfl
  | cons x t =>
    apply List.ext_getElem
    · simp
    · intro i hi _
      change i < t.length at hi
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]

theorem pts_merge {B : α → List ℕ} {L R : α → Result} {N : α → ℕ}
    (b : PTS M B) (l : PTS M L) (r : PTS M R) (n : PTS M N)
    (pad : ∀ i, Q (B i).length ≤ N i) :
    PTS M fun i => merge (B i) (L i) (R i) := by
  have st : PTS M fun i => (⟨((B i).length,N i),pad i⟩ : StIn) :=
    ((PTS.length' b).pair n).recode fun _ => rfl
  have p := pts_transfer b l.fst' (pts_start (st.comp pts_statesP)) l.snd' n pad
  exact b.pair (pts_transfer b r.fst' p r.snd' n pad)

variable {X D A : α → List ℕ} {G H : α → Graph} {K N F : α → ℕ}

theorem pts_children {T : α → List Record}
    (x : PTS M X) (g : PTS M G) (k : PTS M K) (f : PTS M F)
    (d : PTS M D) (a : PTS M A) (h : PTS M H) (t : PTS M T)
    (nd : ∀ i, (X i).Nodup) (n : PTS M N) (pad : ∀ i, Q (5*K i+1+1) ≤ N i) :
    PTS M fun i => children (X i) (G i) (K i) (F i) (D i) (A i) (H i) (T i) := by
  have b : PTS M fun i => capBoundary (X i) (K i) (A i) :=
    pts_prefix (pts_listing x a) (((PTS.const 5).mul k).add (PTS.const 1))
  have clean (i : α) : (capBoundary (X i) (K i) (A i)).Nodup :=
    ((nd i).filter _).sublist (List.take_sublist _ _)
  have room (i : α) : 3^(5*K i+1) ≤ N i := by
    apply le_trans _ (pad i)
    unfold Q
    exact (Nat.pow_le_pow_left (show 3 ≤ 5*K i+1+1+4 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have q := pts_regions (J := fun i => 5*K i+1) x g k d b clean
    (fun i => markList_limit _ _ _ _ (nd i)
      (by simp [capBoundary]) (by omega)) n room
  have fuel := f.sub (PTS.const 1)
  have l := q.snd'.fst'
  have left := (PTS.const true).pair (fuel.pair (l.pair
    (q.snd'.snd'.fst'.pair (pts_route h l true))))
  have right := (PTS.const true).pair (fuel.pair (q.snd'.snd'.snd'.fst'.pair
    (q.snd'.snd'.snd'.snd'.pair (pts_route h l false))))
  have j := (PTS.const false).pair ((PTS.const 0).pair
    (q.fst'.pair (PTS.const (([] : List ℕ),([] : Graph)))))
  exact PTS.cons' left (PTS.cons' right (PTS.cons' j t))

theorem pts_tick {W : α → Matrix} {S : α → Store}
    (x : PTS M X) (g : PTS M G) (k : PTS M K) (w : PTS M W) (s : PTS M S)
    (nd : ∀ i, (X i).Nodup) (n : PTS M N) (pad : ∀ i, Q (5*K i+1+1) ≤ N i) :
    PTS M fun i => tick (X i) (G i) (K i) (W i) (S i) := by
  have j := PTS.getD' s.fst' (PTS.const 0) (joinCode [])
  have rest := pts_tail s.fst' (joinCode [])
  have fuel := j.snd'.fst'
  have d := j.snd'.snd'.fst'
  have h := j.snd'.snd'.snd'.snd'
  have lim := ((PTS.const 5).mul k).add (PTS.const 1)
  have b := pts_prefix d lim
  have room (i : α) :
      Q ((((S i).1.getD 0 (joinCode [])).2.2.1.take (5*K i+1)).length) ≤ N i := by
    apply le_trans _ (pad i)
    apply Q_mono
    rw [List.length_take]
    omega
  have leaf := rest.pair (PTS.cons' (b.pair (pts_leaf w h b n room)) s.snd')
  have kids := pts_children x g k fuel d j.snd'.snd'.snd'.fst' h rest nd n pad
  have pop := pts_merge b (PTS.getD' s.snd' (PTS.const 1) ([],[]))
    (PTS.getD' s.snd' (PTS.const 0) ([],[])) n room
  have done := rest.pair (PTS.cons' pop (pts_tail (pts_tail s.snd' ([],[])) ([],[])))
  exact PTS.ite ((PTS.length' s.fst').beq (PTS.const 0)) s
    (PTS.cond' j.fst'
      (PTS.ite (fuel.beq (PTS.const 0)) leaf
        (PTS.ite ((PTS.length' d).le lim) leaf (kids.pair s.snd')))
      (PTS.ite ((PTS.const 2).le (PTS.length' s.snd')) done s))

end HasseJump.Frontier.Transfer.Traversal
