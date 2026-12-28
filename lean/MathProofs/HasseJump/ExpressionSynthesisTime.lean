import MathProofs.HasseJump.ExpressionSynthesis

/-! # Search cost from the order alone

The machine carries its current palette as data. The least palette
appears only in the bound. After the scan, one last table supplies
the named postorder tape.
-/

namespace HasseJump.Clique.Search
open HasseTreedepth Param Slots.Syntax

def effort (P : Poset) (k : ℕ) := capacity P.code.N k + P.code.N

namespace Coded
variable {M : CostModel}

private theorem last_time (d : Bool) :
    Within M (fun q : Poset × ℕ => capacity q.1.code.N q.2 + csize q)
      (fun q => (q.2,q.1.code.N,(probe d q.1.code q.2).getD 0 [])) := by
  have p : PTS M fun q : Poset × ℕ => q.1.code := PTS.fst.comp pts_posetCode
  have k : PTS M fun q : Poset × ℕ => q.2 := PTS.snd
  have run := probe_time d p k
  have head : PTS M fun q : Poset × ℕ => (q.2,q.1.code.N) := k.pair (p.comp pts_N)
  have output : PTS M fun u : (ℕ × ℕ) × List Tape => (u.1.1,u.1.2,u.2.getD 0 []) :=
    PTS.fst.fst'.pair (PTS.fst.snd'.pair (PTS.getD' PTS.snd (PTS.const 0) []))
  have arg : Within M (fun q : Poset × ℕ => capacity q.1.code.N q.2 + csize q)
      (fun q => (q.2,q.1.code.N)) := Within.of_pts head (fun _ => Nat.le_add_left _ _)
  exact (arg.pair run).post output

theorem synthesis_time (M : CostModel) (d : Bool) :
    Within M (fun p => effort p (winner d p)) (synthesize d) := by
  let s := fun p => effort p (winner d p)
  have self : PolyIn s s := PolyIn.self
  have n : PolyIn (fun p : Poset => p.code.N) s := self.mono fun _ => Nat.le_add_left _ _
  have power : PolyIn (fun p : Poset => capacity p.code.N (winner d p)) s :=
    self.mono fun _ => Nat.le_add_right _ _
  have order : PolyIn (fun p : Poset => csize p) s :=
    PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n
  have k : PolyIn (winner d) s := (n.add (PolyIn.const 1)).mono fun p => (winner_spec d p).1
  obtain ⟨u,copy,pu⟩ := (PTS.ident (M := M) (α := Poset)).1
  have start : Within M s (fun p : Poset => p) :=
    ⟨⟨u,copy,PolyIn.comp (f := id) pu order⟩,order⟩
  obtain ⟨t,scan,pt⟩ := winner_time M d
  have width : Within M s (winner d) :=
    ⟨⟨t,scan,PolyIn.comp (f := id) pt ((power.add k).add order)⟩,k.add (PolyIn.const 1)⟩
  have input := start.pair width
  exact input.comp (last_time d) (power.add input.2)

end Coded

theorem directed_time (M : CostModel) :
    Within M (fun p => effort p (directedWidth p)) directedTape := by
  have w : Coded.winner true = directedWidth := funext fun p => (Coded.directed_eq p).1
  have e : Coded.synthesize true = directedTape := funext fun p => (Coded.directed_eq p).2
  rw [← w,← e]
  exact Coded.synthesis_time M true

theorem cover_time (M : CostModel) :
    Within M (fun p => effort p (coverWidth p)) coverTape := by
  have w : Coded.winner false = coverWidth := funext fun p => (Coded.cover_eq p).1
  have e : Coded.synthesize false = coverTape := funext fun p => (Coded.cover_eq p).2
  rw [← w,← e]
  exact Coded.synthesis_time M false

theorem prepare_time (M : CostModel) :
    Within M (fun p => effort p (coverWidth p)) prepare := by
  let s := fun p => effort p (coverWidth p)
  have n : PolyIn (fun p : Poset => p.code.N) s :=
    (PolyIn.self (σ := s)).mono fun _ => Nat.le_add_left _ _
  have order := PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n
  obtain ⟨u,read,pu⟩ := (pts_posetCode (M := M)).1
  have head : Within M s (fun p : Poset => p.code) :=
    ⟨⟨u,read,PolyIn.comp (f := id) pu order⟩,order⟩
  have combine : PTS M fun q : PosetCode × Source => (q.1,q.2.1,q.2.2.2) :=
    PTS.fst.pair (PTS.snd.fst'.pair PTS.snd.snd'.snd')
  exact (head.pair (cover_time M)).post combine

end HasseJump.Clique.Search
