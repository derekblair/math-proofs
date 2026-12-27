import MathProofs.HasseJump.CliqueOrient
import MathProofs.HasseJump.SlotColours
import MathProofs.HasseTreedepth.Matrices

/-! # Numerical colours and postorder unary passes for orientation

The semantic constructor wraps the first instruction around the others.
A postorder tape therefore visits the palette in reverse.
-/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth
abbrev Label := Hue ℕ
variable {n k : ℕ}

def widen (a : Hue (Fin k)) : Label := (a.1.val,a.2)

def pack (a : Label) := 4*a.1 + 2*a.2.1.toNat + a.2.2.toNat

def code (a : Hue (Fin k)) := pack (widen a)

theorem pack_injective : Function.Injective pack := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [pack,Bool.toNat_false,Bool.toNat_true] at h <;>
    first | (exfalso; omega) | rw [show i = j by omega]

theorem widen_injective : Function.Injective (@widen k) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  change (i.val,s) = (j.val,t) at h
  obtain ⟨hi,hs⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext hi) hs

def index (a : Hue (Fin k)) : Fin (4*k) :=
  ⟨code a,by
    rcases a with ⟨i,s,b⟩
    have := i.isLt
    cases s <;> cases b <;> simp only [code,pack,widen,Bool.toNat_false,Bool.toNat_true] <;>
      omega⟩

theorem index_injective : Function.Injective (@index k) :=
  fun a b h => widen_injective (pack_injective (show code a = code b from congrArg Fin.val h))

def shades (k : ℕ) : List Label :=
  List.range k ×ˢ ([false,true] ×ˢ [false,true])

theorem shades_eq (k : ℕ) : shades k = (Clique.palette k).map widen := by
  unfold shades Clique.palette
  rw [← List.map_coe_finRange_eq_range]
  exact List.map_product (List.finRange k) ([false,true] ×ˢ [false,true]) Fin.val id

def recolour (ks : List Label) (f : Label → Label) : Tape :=
  ks.reverse.flatMap fun a =>
    bif decide (pack a = pack (f a)) then [] else [(3,pack a,pack (f a))]

def connect (ps : List (Label × Label)) : Tape :=
  ps.reverse.map fun p => (4,pack p.1,pack p.2)

abbrev Directed (n k : ℕ) := Term (Fin n) (Hue (Fin k))

theorem paints_code (ks : List (Hue (Fin k))) (t : Directed n k)
    (f : Hue (Fin k) → Hue (Fin k)) (g : Label → Label)
    (eq : ∀ a, g (widen a) = widen (f a)) :
    encode Fin.val code (Term.paints f ks t) =
      encode Fin.val code t ++ recolour (ks.map widen) g := by
  induction ks with
  | nil => simp [Term.paints,recolour]
  | cons a ks ih =>
    have inj : Function.Injective (@code k) := pack_injective.comp widen_injective
    have cmp : decide (pack (widen a) = pack (widen (f a))) = decide (a = f a) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      exact inj.eq_iff
    simp only [Term.paints,recolour,List.map_cons,List.reverse_cons,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,eq,cmp] at ih ⊢
    by_cases h : a = f a
    · rw [ite_eq_left h,decide_eq_true h,Bool.cond_true,List.append_nil,ih]
    · rw [ite_eq_right h,encode,ih,decide_eq_false h,Bool.cond_false,List.append_assoc] <;> rfl

theorem links_code (ps : List (Hue (Fin k) × Hue (Fin k))) (t : Directed n k) :
    encode Fin.val code (Term.links ps t) =
      encode Fin.val code t ++ connect (ps.map (Prod.map widen widen)) := by
  induction ps with
  | nil => simp [Term.links,connect]
  | cons a ps ih =>
    rw [Term.links,encode,ih]
    simp only [connect,List.map_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.append_assoc] <;> rfl

theorem change_eq (i j : Fin k) (a : Hue (Fin k)) :
    changeName i.val j.val (widen a) = widen (changeName i j a) := by
  simp only [changeName,widen,Term.recode,Fin.val_inj]
  split <;> rfl

end HasseJump.Clique.Slots.Syntax.Orientation
