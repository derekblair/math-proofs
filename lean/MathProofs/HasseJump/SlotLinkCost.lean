import MathProofs.HasseJump.SlotViewCost
import MathProofs.HasseJump.SlotLocal

/-! # Cost of a leaf or link contribution

The rank test at a link has three outcomes. Absence or strict increase
copies the old entry. An available tie closes the two slots, raises
the degree and reverses the sign. All other cases emit the empty line.
-/
namespace HasseJump.Clique.Slots.Syntax.Compiler
open HasseTreedepth Param Extrema Extrema.Program CountProgram CountProgram.Builder
open Sheets (polarity polarity_sq)
open CountProgram.Targets (pts_productTerm productTerm_eq)
open scoped Classical

variable {M : CostModel} {A : Type} [Code A] {X : A → Pins} {I J : A → Colour}
  {C L : A → List ℕ} {N : A → Names} {S : A → View Colour} {D W : A → ℕ}

private theorem row_support (X : Pins) (c : List ℕ) :
    Supported X (decodeRow X c).1 :=
  norm_supported X (lookup (tokens X) (ranks 2 c.tail))
    (fun i => lookup (tokens X) c.tail i % 2 = 1)

private theorem pts_hit (s : PTS M fun a => tokens (X a)) (u : Readable M S)
    (hu : ∀ a, Supported (X a) (S a)) (w : PTS M W) (c : PTS M C)
    (p : PTS M N) (d : PTS M D) :
    PTS M fun a => signedPair (N a) (1,0)
      (polarity (D a) * test (decodeRow (X a) (C a)) (S a) (W a)) := by
  have view := check_view s u (read_row s c) hu (fun a => row_support (X a) (C a))
  have hit : Check M fun a => (S a,W a) = decodeRow (X a) (C a) := by
    refine (view.both (Check.natEq w (PTS.getD' c (PTS.const 0) 0))).equiv fun a => ?_
    exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩
  have emit := (p.pair ((PTS.const ((1,0) : Names)).pair d)).comp pts_productTerm
  refine (hit.branch emit (PTS.const [])).of_eq fun a => ?_
  by_cases e : (S a,W a) = decodeRow (X a) (C a)
  · have nz : polarity (D a) ≠ 0 := by
      intro z
      have h := polarity_sq (D a)
      rw [z,zero_mul] at h
      exact zero_ne_one h
    simp only [test,ite_eq_left e,mul_one,signedPair,ite_eq_right nz,productTerm_eq]
  · simp only [test,ite_eq_right e,mul_zero,signedPair,ite_eq_left (rfl : (0 : ℤ) = 0)]

theorem pts_atom (s : PTS M fun a => tokens (X a)) (d : PTS M D) (c : PTS M C) :
    PTS M fun a => atom (X a) (D a) (decodeRow (X a) (C a)) := by
  have zero : LevelCost M fun (_ : A) (_ : Token) => 0 := PTS.const 0
  have free : Check M fun _ : A × Token => True :=
    ⟨fun _ => true,PTS.const true,fun _ => ⟨fun _ => trivial,fun _ => rfl⟩⟩
  have init := read_norm (P := fun _ _ => True) s zero free
  exact pts_hit s init (fun a => norm_supported (X a) (fun _ => 0) (fun _ => True))
    (PTS.const 0) c (PTS.const (1,0)) d

private theorem read_close (i : PTS M I) (j : PTS M J) (u : Readable M S) :
    Readable M fun a => close (I a) (J a) (S a) := by
  have x : PTS M fun z : A × Token => (I z.1,true) := (pts_up i).pair (PTS.const true)
  have y : PTS M fun z : A × Token => (J z.1,false) := (pts_up j).pair (PTS.const false)
  exact ⟨u.level,u.free.both ((Check.pinEq PTS.snd x).neg.both (Check.pinEq PTS.snd y).neg)⟩

private theorem closed_support {Z : Pins} {t : View Colour} (h : Supported Z t) (i j : Colour) :
    Supported Z (close i j t) :=
  fun x hx => ⟨(h x hx).1,fun m => (h x hx).2 m.1⟩

private theorem pts_cases {F : A → Test Colour}
    (s : PTS M fun a => tokens (X a)) (i : PTS M I) (j : PTS M J) (u : Readable M S)
    (keep : PTS M fun a => signedPair (N a) (1,0) (F a (S a) (W a)))
    (tied : PTS M fun a => signedPair (N a) (1,0)
      (-(F a (close (I a) (J a) (S a)) (W a+1)))) :
    PTS M fun a => signedPair (N a) (1,0) (connect (X a) (I a) (J a) (F a) (S a) (W a)) := by
  have x := i.pair (PTS.const true)
  have y := j.pair (PTS.const false)
  have live := (Check.mem s x).both (Check.mem s y)
  have l := u.level.read PTS.ident x
  have r := u.level.read PTS.ident y
  have lt : Check M fun a => (S a).1 (I a,true) < (S a).1 (J a,false) :=
    ⟨_,PTS.lt' l r,fun _ => decide_eq_true_iff⟩
  have tie := (Check.natEq l r).both ((u.flag PTS.ident x).both (u.flag PTS.ident y))
  refine (live.branch (lt.branch keep (tie.branch tied (PTS.const []))) keep).of_eq fun a => ?_
  have empty : signedPair (N a) (1,0) 0 = [] := by simp [signedPair]
  unfold connect
  split_ifs <;> first | exact empty | rfl

theorem pts_link (s : PTS M fun a => tokens (X a)) (i : PTS M I) (j : PTS M J)
    (c : PTS M C) (l : PTS M L) (p : PTS M N) :
    PTS M fun a => signedPair (N a) (1,0)
      (connect (X a) (I a) (J a) (test (decodeRow (X a) (C a)))
        (decodeRow (X a) (L a)).1 ((L a).getD 0 0)) := by
  have u := read_row s l
  have w := PTS.getD' l (PTS.const 0) 0
  have hu := fun a => row_support (X a) (L a)
  refine pts_cases (F := fun a => test (decodeRow (X a) (C a)))
    (N := N) (W := fun a => (L a).getD 0 0) s i j u ?_ ?_
  · refine (pts_hit s u hu w c p (PTS.const 0)).of_eq fun _ => ?_
    rw [show polarity 0 = 1 by simp [polarity],one_mul]
  · refine (pts_hit s (read_close i j u) (fun a => closed_support (hu a) (I a) (J a))
      (w.add (PTS.const 1)) c p (PTS.const 1)).of_eq fun _ => ?_
    rw [show polarity 1 = -1 by norm_num [polarity],neg_one_mul]

end HasseJump.Clique.Slots.Syntax.Compiler
