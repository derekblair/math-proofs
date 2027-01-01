import MathProofs.HasseJump.DagRouting

/-! # Cross rectangles between the two child banks -/
namespace HasseJump.Clique.Slots.Syntax.Shortcut
open HasseTreedepth Param
open Orientation (Frame Displays)
open Dag (Label rectangles)

def crosses (P : PosetCode) (us : Frame) (p : ℕ × ℕ) :=
  (!(decide (p.1 % 3 = p.2 % 3))) && (us ×ˢ us).any fun z =>
    decide (z.1.2 = p.1) && (decide (z.2.2 = p.2) && entry (coverRows P) z.1.1 z.2.1)

def connect (P : PosetCode) (us : Frame) : Tape :=
  let ks := occupied P.N us
  ((ks ×ˢ ks).filter (crosses P us)).reverse.map fun p => (4,p.1,p.2)

variable {P : PosetCode} {k : ℕ} {w : Term (Fin P.N) (Label (Fin k))} {us : Frame}

theorem crosses_iff (h : Displays code w us) (p : Label (Fin k) × Label (Fin k)) :
    crosses P us (Prod.map code code p) = true ↔
      p.1.1 ≠ p.2.1 ∧ ∃ x ∈ w.verts, ∃ y ∈ w.verts,
        w.color x = p.1 ∧ w.color y = p.2 ∧ Covers P.rel x y := by
  have ne : (!decide (code p.1 % 3 = code p.2 % 3)) = true ↔ p.1.1 ≠ p.2.1 := by
    rw [bank,bank]
    simp [tag_injective.eq_iff]
  rw [crosses,Bool.and_eq_true,List.any_eq_true]
  refine and_congr ne ?_
  constructor
  · rintro ⟨⟨a,b⟩,m,test⟩
    obtain ⟨ma,mb⟩ := List.mem_product.mp m
    obtain ⟨x,hx,rfl⟩ := h.origin a ma
    obtain ⟨y,hy,rfl⟩ := h.origin b mb
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    exact ⟨x,hx,y,hy,code_injective test.1,code_injective test.2.1,
      (coversB_eq_true P.rel).mp ((entry_coverRows P x y).symm.trans test.2.2)⟩
  · rintro ⟨x,hx,y,hy,c,d,xy⟩
    refine ⟨((x.val,code (w.color x)),(y.val,code (w.color y))),
      List.mem_product.mpr ⟨h.has x hx,h.has y hy⟩,?_⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨congrArg code c,congrArg code d,(entry_coverRows P x y).trans
      ((coversB_eq_true P.rel).mpr xy)⟩

private theorem links_code (ps : List (Label (Fin k) × Label (Fin k))) :
    encode Fin.val code (Term.links ps w) = encode Fin.val code w ++
      (ps.map (Prod.map code code)).reverse.map (fun p => (4,p.1,p.2)) := by
  induction ps with
  | nil => simp [Term.links]
  | cons p ps ih =>
    rw [Term.links,encode,ih]
    simp only [List.map_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.append_assoc] <;> rfl

theorem connect_code (h : Displays code w us) :
    encode Fin.val code (Term.links (rectangles (List.finRange P.N) (Covers P.rel) w) w) =
      encode Fin.val code w ++ connect P us := by
  have eq : ((occupied P.N us ×ˢ occupied P.N us).filter (crosses P us)) =
      (rectangles (List.finRange P.N) (Covers P.rel) w).map (Prod.map code code) := by
    rw [occupied_eq h,List.map_product,List.filter_map,rectangles]
    refine congrArg (List.map (Prod.map code code)) (List.filter_congr fun p _ => ?_)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact crosses_iff h p
  rw [links_code]
  dsimp only [connect]
  rw [eq]

theorem connected {n : ℕ} {v : Term (Fin n) (Label (Fin k))}
    (h : Displays code v us) (ps : List (Label (Fin k) × Label (Fin k))) :
    Displays code (Term.links ps v) us := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact ⟨ih.has,ih.origin⟩

end HasseJump.Clique.Slots.Syntax.Shortcut
