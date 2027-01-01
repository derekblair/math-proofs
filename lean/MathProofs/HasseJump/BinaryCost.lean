import MathProofs.HasseJump.Binary

/-! # Polynomial time for bit strings in every cost model -/
namespace HasseJump.Binary
open HasseTreedepth Param
variable {M : CostModel} {α : Type} [Code α]

private theorem pts_digit {f : α → Bool} (hf : PTS M f) :
    PTS M fun a => (f a).toNat :=
  ((PTS.cond' hf (PTS.const 1) (PTS.const 0))).of_eq fun a => by cases f a <;> rfl

private theorem pts_step :
    PTS M fun q : (Word × Word) × Acc × ℕ => step q.1.1 q.1.2 q.2.1 q.2.2 := by
  have u : PTS M fun q : (Word × Word) × Acc × ℕ => q.1.1.getD q.2.2 false :=
    PTS.getD' PTS.fst.fst' PTS.snd.snd' false
  have v : PTS M fun q : (Word × Word) × Acc × ℕ => q.1.2.getD q.2.2 false :=
    PTS.getD' PTS.fst.snd' PTS.snd.snd' false
  have t := ((pts_digit u).add (pts_digit v)).add (pts_digit PTS.snd.fst'.snd'.fst')
  exact (PTS.append' PTS.snd.fst'.fst'
    (PTS.cons' (PTS.eq' (t.mod (PTS.const 2)) (PTS.const 1)) (PTS.const []))).pair
    ((PTS.le' (PTS.const 2) t).pair
      (PTS.cond' u (v.and' PTS.snd.fst'.snd'.snd') (v.or' PTS.snd.fst'.snd'.snd')))

theorem pts_scan :
    PTS M fun q : Word × Word => scan q.1 q.2 (width q.1 q.2) := by
  have w : PTS M fun q : Word × Word => width q.1 q.2 := by
    have a : PTS M fun q : Word × Word => q.1.length := PTS.length' PTS.fst
    have b : PTS M fun q : Word × Word => q.2.length := PTS.length' PTS.snd
    refine (PTS.cond' (PTS.le' a b) b a).of_eq fun q => ?_
    by_cases h : q.1.length ≤ q.2.length <;> simp [width, max_def, h]
  apply pts_foldl_gen pts_step PTS.ident (PTS.const ([], false, true)) (PTS.range' w)
    (((PolyIn.const 3).mul w.2).add (PolyIn.const 7))
  intro q k hk
  rw [List.take_range]
  change csize (scan q.1 q.2 _) ≤ _
  simp only [List.length_range] at hk
  rw [min_eq_left hk]
  let j := k
  have hb := csize_bools (scan q.1 q.2 j).1
  rw [scan_length] at hb
  have hc := csize_bool_le (scan q.1 q.2 j).2.1
  have hd := csize_bool_le (scan q.1 q.2 j).2.2
  rw [show scan q.1 q.2 k = ((scan q.1 q.2 j).1, (scan q.1 q.2 j).2.1, (scan q.1 q.2 j).2.2) from rfl, csize_prod, csize_prod, csize_nat]
  dsimp only
  omega

theorem pts_add {x y : α → Word} (hx : PTS M x) (hy : PTS M y) :
    PTS M fun a => add (x a) (y a) :=
  let s := (hx.pair hy).comp pts_scan
  PTS.append' s.fst' (PTS.cons' s.snd'.fst' (PTS.const []))

theorem pts_larger {x y : α → Word} (hx : PTS M x) (hy : PTS M y) :
    PTS M fun a => larger (x a) (y a) :=
  PTS.cond' ((hx.pair hy).comp pts_scan).snd'.snd' hy hx

private theorem fold_bound (l : List Word) (a : Word) (n : ℕ) (ha : csize a ≤ n)
    (hl : ∀ b ∈ l, csize b ≤ n) : csize (l.foldl larger a) ≤ n := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    apply ih
    · unfold larger
      cases (scan a b (width a b)).2.2
      · exact ha
      · exact hl b List.mem_cons_self
    · exact fun _ h => hl _ (List.mem_cons_of_mem _ h)

theorem pts_best : PTS M best := by
  have s : PTS M fun q : Unit × Word × Word => larger q.2.1 q.2.2 :=
    pts_larger PTS.snd.fst' PTS.snd.snd'
  apply pts_foldl_gen s (PTS.const ()) (PTS.const []) PTS.ident
    (PolyIn.self.add (PolyIn.const 1))
  intro l k _
  exact fold_bound _ _ _ (Nat.le_add_left 1 _) fun _ h =>
    Nat.le_succ_of_le (csize_le_of_mem (List.mem_of_mem_take h))

end HasseJump.Binary
