import MathProofs.HasseJump.CountTemplateSize

/-! # Cost of indexing with a single prepared template

The input to the indexer includes the template, mode and argument. Every
prefix test, signed computation and cursor update is charged. A separate
composition result charges preparation once on the original input.
-/

namespace HasseJump
open HasseTreedepth Param
open Binary (Word)

namespace BinaryIndex

/-- Polynomial prefix replies give a polynomial walk, including the size
of the returned cursor. Only short requests need a bound on reply length. -/
theorem pts_run {A : Type} [Code A] {M : CostModel}
    {m : A → ℕ} {mode : A → Bool} {arg : A → Word} {ask : A × Word → Word}
    (n : PTS M m) (b : PTS M mode) (a : PTS M arg) (call : PTS M ask)
    (short : ∀ x (w : Word), w.length ≤ m x → (ask (x,w)).length ≤ m x+1) :
    PTS M fun x => run (fun w => ask (x,w)) (m x) (mode x) (arg x) := by
  obtain ⟨τ,r,C,e,cost⟩ := call.1
  have pm : PolyIn m csize := n.2.mono fun _ => by simp
  let size := fun x => csize x + (3*m x+1) + 1
  have ps : PolyIn size csize :=
    (PolyIn.self.add (((PolyIn.const 3).mul pm).add (PolyIn.const 1))).add (PolyIn.const 1)
  let bound := fun x => C * (size x + 1)^e
  have poly : PolyIn bound csize := by
    have outer : PolyIn (fun i : ℕ => C * (i+1)^e) (fun i => i) :=
      ⟨C,e,fun _ => le_rfl⟩
    exact PolyIn.comp (f := size) outer ps
  have time (x : A) (w : Word) (hw : w.length ≤ m x) : τ (x,w) ≤ bound x := by
    refine (cost (x,w)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.succ_le_succ ?_) _))
    rw [csize_prod]
    exact Nat.add_le_add_right (Nat.add_le_add_left ((csize_bools w).trans
      (Nat.succ_le_succ (Nat.mul_le_mul_left 3 hw))) _) 1
  obtain ⟨over,po,exec⟩ := run_time n b a r time short
  refine ⟨⟨_,exec,po.add (pm.mul poly)⟩,?_⟩
  refine (((PolyIn.const 9).mul pm).add (PolyIn.const 6)).mono fun x => ?_
  exact cursor_size (ask := fun w => ask (x,w)) (short x)
    (mode x) (arg x) (List.range (m x)) List.length_range.le

end BinaryIndex

namespace CountProgram.Guarded
variable {M : CostModel}

private theorem pts_keep : PTS M fun q : Word × Factor => keep q.1 q.2 :=
  PTS.cond' ((PTS.fst.pair PTS.snd.fst').comp pts_allows)
    (PTS.cons' PTS.snd.snd' (PTS.const [])) (PTS.const [])

theorem pts_resolve : PTS M fun q : Word × RowLine => resolve q.1 q.2 :=
  PTS.flatMap₂ (F := fun (q : Word × RowLine) e => keep q.1 e)
    PTS.snd ((PTS.fst.fst'.pair PTS.snd).comp pts_keep)

theorem pts_strip : PTS M fun q : Word × Program => strip q.1 q.2 :=
  PTS.map₂ (F := fun (q : Word × Program) l => resolve q.1 l)
    PTS.snd ((PTS.fst.fst'.pair PTS.snd).comp pts_resolve)

theorem pts_screen : PTS M fun q : Bool × Flags => screen q.1 q.2 :=
  PTS.map₂ (F := fun (q : Bool × Flags) (e : ℕ × Bool) => (e.1,e.2 && q.1))
    PTS.snd (PTS.snd.fst'.pair (PTS.snd.snd'.and' PTS.fst.fst'))

theorem pts_specialize : PTS M fun q : Template × Word => instantiate q.1 q.2 := by
  have t : PTS M fun q : Template × Word => q.1 := PTS.fst
  have bits : PTS M fun q : Template × Word => q.2 := PTS.snd
  have program := (bits.pair t.snd'.snd'.fst').comp pts_strip
  have pass := (bits.pair t.snd'.fst').comp pts_allows
  exact t.fst'.pair (program.pair ((pass.pair t.snd'.snd'.snd').comp pts_screen))

theorem pts_count : PTS M fun q : Template × Word => count q.1 q.2 :=
  pts_specialize.comp pts_reply

abbrev Request := Template × Bool × Word

theorem pts_index : PTS M fun q : Request => index q.1 q.2.1 q.2.2 := by
  have n : PTS M fun q : Request => q.1.1 := PTS.fst.fst'
  have call : PTS M fun q : Request × Word => count q.1.1 q.2 :=
    (PTS.fst.fst'.pair PTS.snd).comp pts_count
  unfold index walk
  refine BinaryIndex.pts_run (m := fun q : Request => q.1.1 * q.1.1)
    (mode := fun q => q.2.1) (arg := fun q => q.2.2)
    (ask := fun q => count q.1.1 q.2) (n.mul n) PTS.snd.fst' PTS.snd.snd' call ?_
  intro x w _
  simp only [count,reply,instantiate,takeB,List.length_map,List.length_range,le_refl]

/-- Bound the time after a single call, abstracting the possibly expensive
function that builds the template. -/
private theorem once {A : Type} [Code A] {f : A → Template} {g : A → Bool × Word}
    {τ B : A → ℕ} (gen : M.Runs f τ) (size : ∀ x, csize (f x) ≤ B x) (read : PTS M g) :
    ∃ C e : ℕ, M.Runs (fun x => index (f x) (g x).1 (g x).2)
      (fun x => τ x + C * (B x + csize x + 1)^e) := by
  obtain ⟨t,load,pt⟩ := read.1
  obtain ⟨u,exec,pu⟩ := (pts_index (M := M)).1
  let s := fun x => B x + csize x
  have self : PolyIn s s := PolyIn.self
  have px : PolyIn csize s := self.mono fun _ => Nat.le_add_left _ _
  have pf : PolyIn (fun x => csize (f x)) s :=
    self.mono fun x => (size x).trans (Nat.le_add_right _ _)
  have pg := PolyIn.comp (f := fun x : A => x) read.2 px
  have pair : PolyIn (fun x => csize (f x,g x)) s := by
    simp only [csize_prod]
    exact (pf.add pg).add (PolyIn.const 1)
  have init := PolyIn.comp (f := fun x : A => x) pt px
  have walk := PolyIn.comp (f := fun x => (f x,g x)) pu pair
  obtain ⟨C,e,h⟩ := init.add walk
  refine ⟨C,e,M.mono (M.comp (M.pair gen load) exec) ?_⟩
  intro x
  change τ x + t x + u (f x,g x) ≤ _
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (h x) _

/-- Neither the preparation function nor its time bound takes a prefix. -/
theorem index_time {A : Type} [Code A] (P : A → Poset)
    (v : ∀ x, Sheets.Weight (Fin (P x).code.N))
    {mode : A → Bool} {arg : A → Word} {τ : A → ℕ}
    (gen : M.Runs (fun x => prepare (P x) (v x)) τ)
    (b : PTS M mode) (a : PTS M arg) :
    ∃ C e : ℕ, M.Runs (fun x => index (prepare (P x) (v x)) (mode x) (arg x))
      (fun x => τ x + C * (templateBudget (P x) + csize x + 1)^e) :=
  once (B := fun x => templateBudget (P x)) gen
    (fun x => template_size (P x) (v x)) (b.pair a)

end CountProgram.Guarded
end HasseJump
