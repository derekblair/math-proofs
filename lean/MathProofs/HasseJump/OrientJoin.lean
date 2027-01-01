import MathProofs.HasseJump.OrientFrames

/-! # Witness tests for the three passes following a union -/
namespace HasseJump.Clique.Slots.Syntax.Orientation
open HasseTreedepth Param

def crosses (P : PosetCode) (us : Faces) (p : Label × Label) : Bool :=
  decide (p.1.2.1.toNat ≠ p.2.2.1.toNat) &&
    (us ×ˢ us).any fun e =>
      decide (pack e.1.2 = pack p.1) && (decide (pack e.2.2 = pack p.2) &&
        entry (coverRows P) e.1.1 e.2.1)

def live (P : PosetCode) (us : Faces) (a : Label) : Bool :=
  us.any fun v => decide (pack v.2 = pack a) && outside P us v.1

def passes (P : PosetCode) (k : ℕ) (b : Bool) (us : Faces) : Tape :=
  let ks := shades k
  connect ((ks ×ˢ ks).filter (crosses P us)) ++
    recolour ks (lowerBit (live P us)) ++ recolour ks (move b)

variable {P : PosetCode} {k : ℕ} {w : Directed P.N k} {us : Faces}

private theorem bit_ne (a b : Bool) : a.toNat ≠ b.toNat ↔ a ≠ b := by
  cases a <;> cases b <;> decide

theorem Displays.cross_eq (h : Displays widen w us) (p : Hue (Fin k) × Hue (Fin k)) :
    crosses P us (Prod.map widen widen p) = true ↔
      p.1.2.1 ≠ p.2.2.1 ∧ ∃ x y, x ∈ w.verts ∧ y ∈ w.verts ∧
        w.color x = p.1 ∧ w.color y = p.2 ∧ Covers P.rel x y := by
  rw [crosses,Bool.and_eq_true,decide_eq_true_eq,bit_ne,List.any_eq_true]
  refine and_congr_right fun _ => ?_
  have inj : Function.Injective (@code k) := pack_injective.comp widen_injective
  constructor
  · rintro ⟨⟨a,b⟩,hab,test⟩
    obtain ⟨ma,mb⟩ := List.mem_product.mp hab
    obtain ⟨x,hx,rfl⟩ := h.origin a ma
    obtain ⟨y,hy,rfl⟩ := h.origin b mb
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at test
    exact ⟨x,y,hx,hy,inj test.1,inj test.2.1,
      (coversB_eq_true P.rel).mp ((entry_coverRows P x y).symm.trans test.2.2)⟩
  · rintro ⟨x,y,hx,hy,e,f,xy⟩
    refine ⟨((x.val,widen (w.color x)),(y.val,widen (w.color y))),
      List.mem_product.mpr ⟨h.has x hx,h.has y hy⟩,?_⟩
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨congrArg code e,congrArg code f,(entry_coverRows P x y).trans
      ((coversB_eq_true P.rel).mpr xy)⟩

theorem Displays.pairs_eq (h : Displays widen w us) :
    ((shades k ×ˢ shades k).filter (crosses P us)) =
      (crossPairs (Covers P.rel) (Clique.palette k) w).map (Prod.map widen widen) := by
  rw [shades_eq,List.map_product,List.filter_map,crossPairs]
  refine congrArg (List.map (Prod.map widen widen)) (List.filter_congr fun p _ => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact h.cross_eq (P := P) p

theorem Displays.live_eq (h : Displays widen w us) (a : Hue (Fin k)) :
    live P us (widen a) = remains (Covers P.rel) w a := by
  apply Bool.eq_iff_iff.mpr
  simp only [live,List.any_eq_true,remains,decide_eq_true_eq]
  constructor
  · rintro ⟨v,hv,test⟩
    obtain ⟨x,hx,rfl⟩ := h.origin v hv
    rw [Bool.and_eq_true,decide_eq_true_eq] at test
    exact ⟨x,hx,widen_injective (pack_injective test.1),
      (h.outside_eq (P := P) x).symm.trans test.2⟩
  · rintro ⟨x,hx,e,d⟩
    refine ⟨_,h.has x hx,?_⟩
    rw [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨congrArg code e,(h.outside_eq (P := P) x).trans d⟩

theorem Displays.passes_eq (h : Displays widen w us) (b : Bool) :
    encode Fin.val code (Clique.finish (Covers P.rel) (Clique.palette k) b w) =
      encode Fin.val code w ++ passes P k b us := by
  have lower (a : Hue (Fin k)) : lowerBit (live P us) (widen a) =
      widen (lowerBit (remains (Covers P.rel) w) a) := by
    rw [lowerBit,h.live_eq (P := P)]
    rfl
  rw [Clique.finish,paints_code (Clique.palette k) _ (move b) (move b) (fun _ => rfl),
    paints_code _ _ _ _ lower,links_code]
  dsimp only [passes]
  rw [h.pairs_eq (P := P),shades_eq]
  simp only [List.append_assoc]

end HasseJump.Clique.Slots.Syntax.Orientation
