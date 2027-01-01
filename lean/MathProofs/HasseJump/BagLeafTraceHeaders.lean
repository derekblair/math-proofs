import MathProofs.HasseJump.BagLeafTraceWeights
import MathProofs.HasseJump.BagLeafTraceSwitch

/-! # Computing output transitions from indexed head records

An output record names the two saved descendants and the target
represented by the entire head. All target numbers share one index,
including zero for the dummy terminal. This index is separate from the
head numbers, where zero means absence.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Slack

abbrev Form := (Bool × List ℕ) × ℕ × ℕ
abbrev Header := (Mask × ℕ) × Form
abbrev Branch := (Bool × ℕ) × Header

variable {n : ℕ} {H : List (Head n)} {h g : Head n}

def references : Head n → List (Target n)
  | .tip D i => [.tip D i]
  | .fork D w a b => [(Head.fork D w a b).target,a,b]

def terms (H : List (Head n)) := Target.tip ∅ 0 :: H.flatMap references

def form (H : List (Head n)) : Head n → Form
  | .tip _ i => ((false,[i]),0,0)
  | .fork _ w a b => ((true,w),(terms H).idxOf a,(terms H).idxOf b)

theorem form_iff (m : h ∈ H) (face : mask h = mask g) :
    form H h = form H g ↔ h = g := by
  cases h with
  | tip => cases g <;> simp_all [form,mask]
  | fork C w a b =>
    have ma : a ∈ terms H := List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,m,by simp [references]⟩)
    have mb : b ∈ terms H := List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨_,m,by simp [references]⟩)
    cases g <;> simp only [mask] at face <;> subst_vars <;>
      simp [form,List.idxOf_inj ma,List.idxOf_inj mb]

def header (H : List (Head n)) (h : Head n) : Header :=
  ((names (mask h),(terms H).idxOf h.target),form H h)

def branch (H : List (Head n)) (x : Option (Head n)) : Branch :=
  ((x.isSome,tag H x),header H (x.getD (.tip ∅ 0)))

def extend (a r : ℕ) (C : Mask) (i : ℕ) (u : Header) : Form :=
  bif u.2.1.1 && agree C u.1.1 then
    ((true,compress a r (i :: u.2.1.2)),u.2.2)
  else ((true,[i]),u.1.2,0)

def produce (a r : ℕ) (C : Mask) (i : ℕ) (u v : Branch) : Form :=
  bif u.1.1 then
    bif v.1.1 then ((true,[i]),u.2.1.2,v.2.1.2)
    else extend a r C i u.2
  else bif v.1.1 then extend a r C i v.2 else ((false,[i]),0,0)

theorem extend_eq (H : List (Head n)) (a K : ℕ) (C : Area n) (i : ℕ) (h : Head n) :
    extend a (K-C.card) (names C) i (header H h) = form H (Head.unary a K C i h) := by
  cases h with
  | tip => simp [extend,header,form,Head.unary,terms]
  | fork D w l r =>
    have agree_eq : agree (names C) (names D) = decide (C = D) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact (lists_names _).agree (lists_names _)
    simp only [extend,header,form,mask,Head.unary,agree_eq]
    by_cases e : C = D
    · rw [ite_eq_left e,decide_eq_true e]
      rfl
    rw [ite_eq_right e,decide_eq_false e]
    simp [terms]

theorem produce_eq (H : List (Head n)) (c : Config n) (C : Area n) (i : ℕ)
    (x y : Option (Head n)) :
    produce (c.price C) (c.cap-C.card) (names C) i (branch H x) (branch H y) =
      form H (send c.price c.cap C i x y) := by
  cases x <;> cases y <;> first | rfl | exact extend_eq _ _ _ _ _ _

theorem send_face (c : Config n) (C : Area n) (i : ℕ) (x y : Option (Head n)) :
    mask (send c.price c.cap C i x y) = C := by
  have one (v : Head n) : mask (Head.unary (c.price C) c.cap C i v) = C := by
    cases v with
    | tip => rfl
    | fork => simp only [Head.unary]; split <;> rfl
  cases x <;> cases y <;> first | rfl | exact one _

def sameForm (u v : Form) :=
  sameBit u.1.1 v.1.1 && (eqN u.1.2 v.1.2 &&
    (decide (u.2.1 = v.2.1) && decide (u.2.2 = v.2.2)))

theorem sameForm_iff (u v : Form) : sameForm u v = true ↔ u = v := by
  simp only [sameForm,Bool.and_eq_true,sameBit_iff,eqN_iff,decide_eq_true_eq]
  simp only [Prod.ext_iff,and_assoc]

variable {M : CostModel} {X : Type} [Code X] {a r i : X → ℕ} {C : X → Mask}

theorem pts_extend {u : X → Header} (p : PTS M a) (q : PTS M r) (s : PTS M C)
    (j : PTS M i) (x : PTS M u) : PTS M fun z => extend (a z) (r z) (C z) (i z) (u z) := by
  have w := pts_compress p q (PTS.cons' j x.snd'.fst'.snd')
  exact PTS.cond' (x.snd'.fst'.fst'.and' (pts_agree s x.fst'.fst'))
    (((PTS.const true).pair w).pair x.snd'.snd')
    (((PTS.const true).pair (PTS.cons' j (PTS.const []))).pair (x.fst'.snd'.pair (PTS.const 0)))

theorem pts_produce {u v : X → Branch} (p : PTS M a) (q : PTS M r) (s : PTS M C)
    (j : PTS M i) (x : PTS M u) (y : PTS M v) :
    PTS M fun z => produce (a z) (r z) (C z) (i z) (u z) (v z) := by
  have w := PTS.cons' j (PTS.const [])
  exact PTS.cond' x.fst'.fst' (PTS.cond' y.fst'.fst'
    (((PTS.const true).pair w).pair (x.snd'.fst'.snd'.pair y.snd'.fst'.snd'))
    (pts_extend p q s j x.snd')) (PTS.cond' y.fst'.fst' (pts_extend p q s j y.snd')
    (((PTS.const false).pair w).pair (PTS.const (0,0))))

theorem pts_sameForm {u v : X → Form} (x : PTS M u) (y : PTS M v) :
    PTS M fun z => sameForm (u z) (v z) :=
  (pts_sameBit x.fst'.fst' y.fst'.fst').and' ((pts_eqN x.fst'.snd' y.fst'.snd').and'
    ((PTS.eq' x.snd'.fst' y.snd'.fst').and' (PTS.eq' x.snd'.snd' y.snd'.snd')))

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
