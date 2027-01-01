import MathProofs.HasseJump.ExpressionRows
import MathProofs.HasseJump.ExpressionRead

/-! # Comparing the numerical and mathematical candidate tests -/

namespace HasseJump.Clique.Search.Coded
open HasseTreedepth Param Slots.Syntax
open Shortcut (edge)

abbrev View := Orientation.Frame × Tape

def agree (a b : Bool) := bif a then b else !b

def pairOK (d : Bool) (P : PosetCode) (a : Row) (s : View) (x y : ℕ) :=
  let i := colour s.1 x
  let j := colour s.1 y
  let g := coverRows P
  let target := both d (entry g x y) (entry g y x)
  let arcs := both d (edge s.2 x y) (edge s.2 y x)
  decide (i = 0) || (decide (j = 0) || agree target (arcs || later a (i-1) (j-1)))

def matchesGraph (d : Bool) (P : PosetCode) (a : Row) (w : Tape) :=
  let s := read w
  let xs := List.range P.N
  clean w && xs.all fun x => xs.all (pairOK d P a s x)

def judge (d : Bool) (P : PosetCode) (a : Row) (w : Tape) :=
  decide (w.length ≤ horizon P.N) &&
    (((List.range P.N).all fun x => decide (colour (read w).1 x = shade a x)) &&
      matchesGraph d P a w)

def finish (d : Bool) (P : PosetCode) (w : Tape) :=
  ((List.range P.N).all fun x => !(decide (colour (read w).1 x = 0))) &&
    matchesGraph d P ([],[]) w

private theorem agree_iff (a b : Bool) : agree a b = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> simp [agree]

private theorem all_iff (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ x : Fin n, f x.val = true := by
  rw [List.all_eq_true]
  exact ⟨fun h x => h _ (List.mem_range.mpr x.isLt),
    fun h i hi => h ⟨i,List.mem_range.mp hi⟩⟩

variable {P : PosetCode} {d : Bool} {G : Fin P.N → Fin P.N → Prop}
  {k : ℕ} {t : Term (Fin P.N) (Fin k)}

def Reflects (d : Bool) (P : PosetCode) (G : Fin P.N → Fin P.N → Prop) :=
  ∀ x y : Fin P.N, both d (entry (coverRows P) x.val y.val)
    (entry (coverRows P) y.val x.val) = true ↔ G x y

theorem reflects_true (P : PosetCode) : Reflects true P (Covers P.rel) := by
  intro x y
  simp [both,entry_coverRows,coversB_eq_true]

theorem reflects_false (P : PosetCode) : Reflects false P (und (Covers P.rel)) := by
  intro x y
  simp [both,entry_coverRows,coversB_eq_true,und]

theorem matchesGraph_iff (g : Reflects d P G) (a : Row) :
    matchesGraph d P a (named t) = true ↔ Fits d G (decode P.N k a).2 t := by
  simp only [matchesGraph,Bool.and_eq_true,clean_iff,all_iff]
  by_cases ok : t.Valid
  · obtain ⟨col,arc⟩ := read_spec ok
    have one (x y : Fin P.N) (hx : x ∈ t.verts) (hy : y ∈ t.verts) :
        pairOK d P a (read (named t)) x.val y.val = true ↔
          (G x y ↔ t.edge d x y ∨ (decode P.N k a).2 (t.color x,t.color y) = true) := by
      have live (v : ℕ) : decide (v+1 = 0) = false := decide_eq_false (Nat.succ_ne_zero v)
      simp only [pairOK,col,stamp,if_pos hx,if_pos hy,Option.map_some,Option.getD_some,
        live,Bool.false_or,agree_iff,g x y,Bool.or_eq_true,
        arc d x hx y hy,Nat.add_sub_cancel]
      <;> rfl
    constructor
    · exact fun h => ⟨ok,fun x hx y hy => (one x y hx hy).mp (h.2 x y)⟩
    · refine fun h => ⟨ok,fun x y => ?_⟩
      by_cases hx : x ∈ t.verts
      · by_cases hy : y ∈ t.verts
        · exact (one x y hx hy).mpr (h.arcs x hx y hy)
        · simp [pairOK,col,stamp,hy]
      · simp [pairOK,col,stamp,hx]
  · exact ⟨fun h => (ok h.1).elim,fun h => (ok h.valid).elim⟩

variable [DecidableRel G]

private theorem same_digit (a b : Option (Fin k)) :
    (a.map fun i => i.val+1).getD 0 = (b.map fun i => i.val+1).getD 0 ↔ a = b := by
  cases a <;> cases b <;> simp [Fin.val_inj]

theorem judge_eq (g : Reflects d P G) {a : Row} (ha : a ∈ rows P.N k)
    (t : Term (Fin P.N) (Fin k)) :
    judge d P a (named t) = test d G P.N (decode P.N k a) t := by
  apply Bool.eq_iff_iff.mpr
  have len : (named t).length = t.nodes := encode_length Fin.val Fin.val t
  simp only [judge,Bool.and_eq_true,decide_eq_true_eq,all_iff,matchesGraph_iff g,test_iff,len]
  by_cases ok : t.Valid
  · simp only [(read_spec ok).1,shade_eq ha,same_digit]
    exact and_congr Iff.rfl (and_congr ⟨fun h => funext h,fun h => congrFun h⟩ Iff.rfl)
  · exact ⟨fun h => (ok h.2.2.valid).elim,fun h => (ok h.2.2.valid).elim⟩

theorem finish_eq (g : Reflects d P G) (t : Term (Fin P.N) (Fin k)) :
    finish d P (named t) = finalBit d G t := by
  apply Bool.eq_iff_iff.mpr
  simp only [finish,finalBit,Bool.and_eq_true,all_iff,matchesGraph_iff g,
    decide_eq_true_eq,fitsBit_iff]
  by_cases ok : t.Valid
  · have hit (x : Fin P.N) :
        (!(decide (colour (read (named t)).1 x.val = 0))) = true ↔ x ∈ t.verts := by
      rw [(read_spec ok).1]
      by_cases hx : x ∈ t.verts <;> simp [stamp,hx]
    simp only [hit] <;> rfl
  · exact ⟨fun h => (ok h.2.valid).elim,fun h => (ok h.2.valid).elim⟩

end HasseJump.Clique.Search.Coded
