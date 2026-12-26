import MathProofs.HasseJump.StackSize

/-! # Binary weighted recovery from a coded order and a promised width bound

The environment holds the original cover matrix and tagged weights. No
schedule, elimination forest or padding number is supplied with the input.
-/
namespace HasseJump.Frontier.Transfer.Traversal
open Binary HasseTreedepth Param Transport

def drive (n : ℕ) (g : Graph) (t : ℕ) (w : Matrix) : Store :=
  (List.range (3*n+1)).foldl (fun s _ => tick (List.range n) g (t+1) w s)
    (beginStore n g)

private theorem fold_ticks (F : Store → Store) (l : List ℕ) (s : Store) :
    l.foldl (fun a _ => F a) s = F^[l.length] s := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons,List.length_cons,Function.iterate_succ_apply,ih]

theorem drive_eq {n t f : ℕ} {g : Graph} (w : Matrix) (shape : Shape n g)
    (fit : (plan (List.range n) g t).Fits (5*(t+1)+1) f) :
    drive n g t w = encodeStacks (List.range n)
      ((step (List.range n) g (t+1) w)^[3*n+1] (initial (List.range n) g)) := by
  rw [drive,fold_ticks,List.length_range,← encode_initial]
  exact (simulate _ _ _ _ List.nodup_range _ (ready_initial shape fit) _).1

variable {α : Type} [Code α] {M : CostModel}

private theorem pts_beginStore {N : α → ℕ} {G : α → Graph} (n : PTS M N) (g : PTS M G) :
    PTS M fun a => beginStore (N a) (G a) := by
  have j := (PTS.const true).pair (n.pair ((PTS.range' n).pair
    ((PTS.const ([] : List ℕ)).pair g)))
  exact (PTS.cons' j (PTS.const [])).pair (PTS.const [])

theorem pts_drive {N T U : α → ℕ} {G : α → Graph} {W : α → Matrix}
    (n : PTS M N) (g : PTS M G) (t : PTS M T) (w : PTS M W) (u : PTS M U)
    (pad : ∀ a, Q (5*(T a+1)+1+1) ≤ U a) (shape : ∀ a, Shape (N a) (G a))
    (fits : ∀ a, ∃ f ≤ N a, (plan (List.range (N a)) (G a) (T a)).Fits (5*(T a+1)+1) f) :
    PTS M fun a => drive (N a) (G a) (T a) (W a) := by
  have k := t.add (PTS.const 1)
  have b := ((PTS.const 5).mul k).add (PTS.const 1)
  have op : PTS M fun q : α × Store × ℕ =>
      tick (List.range (N q.1)) (G q.1) (T q.1+1) (W q.1) q.2.1 :=
    pts_tick (pts_up (PTS.range' n)) (pts_up g) (pts_up k) (pts_up w) PTS.snd.fst'
      (fun _ => List.nodup_range) (pts_up u) (fun q => pad q.1)
  have steps := PTS.range' (((PTS.const 3).mul n).add (PTS.const 1))
  have pn : PolyIn N csize := n.2.mono fun a => by simp
  have pb : PolyIn (fun a => 5*(T a+1)+1) csize := b.2.mono fun a => by simp
  have pu : PolyIn (fun a => Q (5*(T a+1)+1+1)) csize :=
    u.2.mono fun a => (pad a).trans (by simp)
  refine pts_foldl_gen op PTS.ident (pts_beginStore n g) steps (poly_store pn pb pu w.2) ?_
  intro a i hi
  obtain ⟨f,hf,fit⟩ := fits a
  rw [List.length_range] at hi
  change csize (((List.range (3*N a+1)).take i).foldl
    (fun s _ => tick (List.range (N a)) (G a) (T a+1) (W a) s)
    (beginStore (N a) (G a))) ≤ _
  rw [fold_ticks,List.length_take,List.length_range,min_eq_left hi]
  exact prefix_size (W a) (shape a) fit hf hi

/-- Only the order, unary upper bound and binary weights are encoded. -/
abbrev Input := {q : Poset × ℕ × Matrix // TreewidthLE (Covers q.1.code.rel) q.2.1}
instance : Code Input := Code.via Subtype.val Subtype.val_injective

def solve (x : Input) :=
  let p := x.val.1.code
  let s := drive p.N (coverRows p) x.val.2.1 (tagged p.N x.val.2.2)
  output p (s.2.getD 0 ([],[])).2

theorem solve_eq (x : Input) :
    solve x = Transfer.run x.val.1.code x.val.2.1 x.val.2.2 := by
  obtain ⟨⟨f,_,fit⟩,_⟩ := optimize_correct x.val.1 x.val.2.1 x.val.2.2 x.property
  rw [← recoverList_eq _ _ _ x.property]
  unfold solve recoverList
  dsimp only
  simp only [drive_eq (tagged x.val.1.code.N x.val.2.2) (shape_cover x.val.1.code) fit,
    List.length_range,encodeStacks]

theorem solve_correct (x : Input) :
    let p := x.val.1.code
    ∃ v ∈ exts p.rel Finset.univ, solve x = v.map Fin.val ∧
      ∀ z ∈ exts p.rel Finset.univ, bumpWeight p.rel (scores p.N x.val.2.2) z ≤
        bumpWeight p.rel (scores p.N x.val.2.2) v := by
  rw [solve_eq]
  exact Transfer.run_correct x.val.1 x.val.2.1 x.val.2.2 x.property

def universeIndex (t : ℕ) := 5*(t+1)+1+1

abbrev WithSpace := PowerPad (fun x : Input => universeIndex x.val.2.1 + 4)
  (fun x => 2 * universeIndex x.val.2.1 + 4)

theorem pts_solve_padded : PTS M fun y : WithSpace => solve y.val.1 := by
  have v : PTS M fun y : WithSpace => y.val := PTS.ident.recode fun _ => rfl
  have x : PTS M fun y : WithSpace => y.val.1.val := v.fst'.recode fun _ => rfl
  have p := x.fst'.comp pts_posetCode
  have n := p.comp pts_N
  have w := (n.pair x.snd'.snd').comp pts_tagged
  have d := pts_drive n (p.comp pts_coverRows) x.snd'.fst' w v.snd'
    (fun y => y.property) (fun y => shape_cover y.val.1.val.1.code)
    (fun y => (optimize_correct y.val.1.val.1 y.val.1.val.2.1
      y.val.1.val.2.2 y.val.1.property).1)
  exact pts_output p (PTS.getD' d.snd' (PTS.const 0) ([],[])).snd'

/-- Includes the cost of computing the padding by repeated multiplication. -/
theorem solve_time (M : CostModel) :
    ∃ time, M.Runs solve time ∧
      PolyIn time (fun x => Q (universeIndex x.val.2.1) + csize x) := by
  have v : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  have d : PTS M fun x : Input => universeIndex x.val.2.1 :=
    ((((PTS.const 5).mul (v.snd'.fst'.add (PTS.const 1))).add (PTS.const 1)).add (PTS.const 1))
  exact unpadPower (f := solve) (d.add (PTS.const 4))
    (((PTS.const 2).mul d).add (PTS.const 4)) pts_solve_padded

/-- A width factor times a polynomial in vertex count and raw weight size.
The unary width field itself is absorbed by the width factor. -/
theorem solve_width_time (M : CostModel) :
    ∃ (time : Input → ℕ) (C E : ℕ), M.Runs solve time ∧
      ∀ x, time x ≤ C * ((Q (universeIndex x.val.2.1) + 1) *
        (x.val.1.code.N + csize x.val.2.2 + 1))^E := by
  obtain ⟨time,run,poly⟩ := solve_time M
  let size := fun x : Input =>
    Q (universeIndex x.val.2.1) + (x.val.1.code.N + csize x.val.2.2)
  have s : PolyIn size size := PolyIn.self
  have n : PolyIn (fun x : Input => x.val.1.code.N) size :=
    s.mono fun x => by unfold size; omega
  have p := PolyIn.comp (f := fun x : Input => x.val.1) polyIn_csize_posets n
  have measure : PolyIn (fun x : Input => Q (universeIndex x.val.2.1) + csize x) size := by
    refine (((s.add p).add s).add (PolyIn.const 3)).mono fun x => ?_
    change Q (universeIndex x.val.2.1) + csize (x.val.1,x.val.2.1,x.val.2.2) ≤ _
    have large := le_Q (universeIndex x.val.2.1)
    simp only [size,csize_prod,csize_nat,universeIndex] at large ⊢
    omega
  obtain ⟨C,E,h⟩ := PolyIn.comp (f := fun x : Input => x) poly measure
  refine ⟨time,C,E,run,fun x => (h x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))⟩
  unfold size
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
  omega

def problem : Parameterized where
  I := Input
  size x := x.val.1.code.N + csize x.val.2.2
  param x := x.val.2.1

theorem fpt_solve (M : CostModel) : FPTComputable M problem solve := by
  obtain ⟨time,C,E,run,bound⟩ := solve_width_time M
  refine ⟨time,run,fun t => C * (Q (universeIndex t) + 1)^E,E,fun x => ?_⟩
  simpa only [problem,mul_pow,Nat.mul_assoc] using bound x

end HasseJump.Frontier.Transfer.Traversal
