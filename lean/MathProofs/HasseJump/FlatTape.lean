import MathProofs.HasseJump.FlatPalette
import MathProofs.HasseJump.OrientTime

/-! # One output instruction for each input instruction

Use the ordinary orientation stack for names and colours. A link reads
the current frame and the reverse entries in the final cover matrix.
No check is required at leaves, paints or disjoint unions.
-/

namespace HasseJump.Clique.Flat
open HasseTreedepth Param Slots.Syntax
open Slots.Syntax.Orientation (Frame Stack Data Displays writeBlock annotate_named)
open Slots.Syntax.Compiler (annotate)

def flipBit (P : PosetCode) (us : Frame) (i j : ℕ) :=
  (us.product us).any fun a =>
    decide (a.1.2 = i) && (decide (a.2.2 = j) && entry (coverRows P) a.2.1 a.1.1)

def block (P : PosetCode) (fs : Stack) (a : Slots.Syntax.Compiler.Node) : Tape :=
  let o := a.2
  let b := decide (o.1 = 4) && flipBit P (fs.getD 0 []) o.2.1 o.2.2
  [(o.1,(bif b then o.2.2 else o.2.1),(bif b then o.2.1 else o.2.2))]

def translate (q : Data) : Source :=
  (q.2.1,q.1.N,((annotate q.2.2).2.foldl (writeBlock block q.1) ([],[])).2)

variable {P : PosetCode} {k : ℕ} {t : Term (Fin P.N) (Fin k)}

theorem flip_eq {us : Frame} (h : Displays Fin.val t us) (i j : Fin k) :
    flipBit P us i.val j.val = backwards (Covers P.rel) t i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [flipBit,List.any_eq_true,backwards,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,m,r⟩
    obtain ⟨ma,mb⟩ := List.mem_product.mp m
    obtain ⟨x,hx,rfl⟩ := h.origin a ma
    obtain ⟨y,hy,rfl⟩ := h.origin b mb
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,entry_coverRows P y x,
      coversB_eq_true] at r
    exact ⟨x,hx,y,hy,r.1,r.2⟩
  · rintro ⟨x,hx,y,hy,a,b,r⟩
    refine ⟨((x.val,(t.color x).val),(y.val,(t.color y).val)),
      List.mem_product.mpr ⟨h.has x hx,h.has y hy⟩,?_⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj,entry_coverRows P y x,
      coversB_eq_true]
    exact ⟨a,b,r⟩

theorem scan (ok : t.Valid) (b : Bool) (fs : Stack) (xs : Tape) :
    ∃ us, Displays Fin.val t us ∧
      (Orientation.nodes t b).foldl (writeBlock block P) (fs,xs) =
        (us :: fs,xs ++ encode Fin.val Fin.val (direct (Covers P.rel) t)) := by
  induction t generalizing b fs xs with
  | empty i =>
    refine ⟨[],?_,rfl⟩
    constructor <;> simp [Term.verts]
  | leaf x i =>
    refine ⟨[(x.val,i.val)],?_,rfl⟩
    constructor <;> simp [Term.verts,Term.color]
  | fork l r il ir =>
    obtain ⟨ls,hl,el⟩ := il ok.1 false fs xs
    obtain ⟨rs,hr,er⟩ := ir ok.2.1 true (ls :: fs)
      (xs ++ encode Fin.val Fin.val (direct (Covers P.rel) l))
    refine ⟨_,hl.join hr ok.2.2,?_⟩
    rw [Orientation.nodes,List.foldl_append,List.foldl_append,el,er,direct,encode,
      ← List.append_assoc,← List.append_assoc]
    rfl
  | paint i j t ih =>
    obtain ⟨us,h,eq⟩ := ih ok b fs xs
    refine ⟨_,h.paint i j,?_⟩
    rw [Orientation.nodes,List.foldl_append,eq,direct,encode,← List.append_assoc]
    rfl
  | link i j t ih =>
    obtain ⟨us,h,eq⟩ := ih ok.1 b fs xs
    refine ⟨us,⟨h.has,h.origin⟩,?_⟩
    rw [Orientation.nodes,List.foldl_append,eq,direct,encode,← List.append_assoc]
    simp only [List.foldl_cons,List.foldl_nil,writeBlock,block,List.getD_cons_zero,
      flip_eq (P := P) h]
    cases backwards (Covers P.rel) t i j <;> rfl

theorem translate_eq (ok : t.Valid) :
    translate (P,k,named t) = source (direct (Covers P.rel) t) := by
  obtain ⟨_,_,eq⟩ := scan (P := P) ok false [] []
  dsimp only [translate]
  rw [annotate_named ok,eq,List.nil_append]
  rfl

end HasseJump.Clique.Flat
