import MathProofs.HasseJump.ExpressionSaturateExact
import MathProofs.HasseJump.ExpressionJudgeCost

/-! # Computing safe links from the numerical key

Zero means absent. Each link checks every ordered pair in the two
colour classes, regardless of which child supplied a vertex.
-/

namespace HasseJump.Clique.Search.Saturated.Numeric
open HasseTreedepth Param Coded Slots.Syntax Term

abbrev Digits := List (ℕ × ℕ)

def permits (d : Bool) (P : PosetCode) (r : Digits) (p : ℕ × ℕ) (x y : ℕ) :=
  let g := coverRows P
  !decide (shade (r,[]) x = p.1+1) || (!decide (shade (r,[]) y = p.2+1) ||
    both d (HasseJump.entry g x y) (HasseJump.entry g y x))

def allowed (d : Bool) (P : PosetCode) (r : Digits) (p : ℕ × ℕ) :=
  !decide (p.1 = p.2) && (List.range P.N).all fun x =>
    (List.range P.N).all (permits d P r p x)

def block (d : Bool) (P : PosetCode) (k : ℕ) (r : Digits) : Tape :=
  (((List.range k ×ˢ List.range k).filter (allowed d P r)).map fun p => (4,p)).reverse

variable {P : PosetCode} {d : Bool} {G : Fin P.N → Fin P.N → Prop}
  {k : ℕ} {r : Digits}

theorem all_range (n : ℕ) (f : ℕ → Bool) :
    (List.range n).all f = true ↔ ∀ i : Fin n, f i.val = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i => h _ (List.mem_range.mpr i.isLt),
    fun h i hi => h ⟨i,List.mem_range.mp hi⟩⟩

private theorem digit (hr : r ∈ paintRows P.N k) (x : Fin P.N) (i : Fin k) :
    shade (r,[]) x.val = i.val+1 ↔ paintKey P.N k r x = some i := by
  rw [shade_first (a := (r,[])) (k := k) hr,paintKey]
  cases (decode P.N k (r,[])).1 x <;> simp [Fin.val_inj]

variable [DecidableRel G]

theorem allowed_eq (g : Reflects d P G) (hr : r ∈ paintRows P.N k) (p : Fin k × Fin k) :
    allowed d P r (p.1.val,p.2.val) = safe G (paintKey P.N k r) p := by
  apply Bool.eq_iff_iff.mpr
  have edge (x y : Fin P.N) := g x y
  simp only [allowed,safe,all_range,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq,Fin.val_inj,permits,Bool.or_eq_true,
    edge,digit (P := P) hr,ne_eq]
  exact and_congr Iff.rfl (forall_congr' fun _ => forall_congr' fun _ => by tauto)

private theorem encode_links (ps : List (Fin k × Fin k)) (t : Term (Fin P.N) (Fin k)) :
    named (links ps t) = named t ++ (ps.map fun p => (4,p.1.val,p.2.val)).reverse := by
  induction ps with
  | nil => simp [links]
  | cons p ps ih =>
    change named (links ps t) ++ [(4,p.1.val,p.2.val)] = _
    rw [ih,List.map_cons,List.reverse_cons,List.append_assoc]

theorem append_eq (g : Reflects d P G) (hr : r ∈ paintRows P.N k)
    (t : Term (Fin P.N) (Fin k)) :
    named t ++ block d P k r = named (links (pairs G (paintKey P.N k r)) t) := by
  have eq : allowed d P r ∘ Prod.map (@Fin.val k) (@Fin.val k) =
      safe G (paintKey P.N k r) := funext (allowed_eq g hr)
  rw [encode_links (P := P),block,← List.map_coe_finRange_eq_range,
    List.map_product,List.filter_map,eq,List.map_map,pairs] <;> rfl

end HasseJump.Clique.Search.Saturated.Numeric
