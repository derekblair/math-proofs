import MathProofs.HasseJump.CountingEncodeTime

/-! # Converting a count at a parameterized interface

A numerical majorant on output length need not itself be computable.
We ask separately for a machine producing a sufficient width.
-/

namespace HasseJump.CountingEncode
open HasseTreedepth Param WeightedCNF
open HasseJump.AnchorOrder.Batch (unpack_time unpack_digits)

def word (a : ℕ) := digits a.size 2 a

def HasWidth (M : CostModel) (B : Parameterized) (f : B.I → ℕ) : Prop :=
  ∃ w : B.I → ℕ, FPTComputable M B w ∧ FPTBound B w ∧ ∀ x, (f x).size ≤ w x

variable {M : CostModel} {B : Parameterized} {f w : B.I → ℕ}

private theorem charge {A : Type} {s t : A → ℕ} (z : B.I → A)
    (h : FPTBound B fun x => s (z x)) (p : PolyIn t s) :
    FPTBound B fun x => t (z x) := by
  obtain ⟨g,d,hg⟩ := h
  obtain ⟨c,e,hc⟩ := p
  exact ⟨fun k => Param.sup (fun _ => c) 0 * (g k+1)^e,d*e,fun x =>
    (hc _).trans (query_bound (fun _ => c) e (le_refl 0) (hg x))⟩

theorem writer_bound (hw : FPTBound B w) (le : ∀ x, (f x).size ≤ w x)
    {t : ℕ × ℕ → ℕ} (p : PolyIn t budget) :
    FPTBound B fun x => t (f x,w x) := by
  have both : FPTBound B fun x => budget (f x,w x) := by
    obtain ⟨g,e,b⟩ := sum_time hw hw
    exact ⟨g,e,fun x => (Nat.add_le_add_right (le x) _).trans (b x)⟩
  exact charge (B := B) (s := budget) (fun x => (f x,w x)) both p

theorem word_size (h : HasWidth M B f) :
    FPTBound B fun x => csize (word (f x)) := by
  obtain ⟨w,_,hw,le⟩ := h
  have size := writer_bound hw le (write_time (M := M)).2
  obtain ⟨g,e,b⟩ := size
  refine ⟨g,e,fun x => ?_⟩
  have bx := b x
  dsimp only at bx
  rw [write_eq _ _ (le x)] at bx
  exact bx

theorem word_iff (h : HasWidth M B f) :
    FPTComputable M B (fun x => word (f x)) ↔ FPTComputable M B f := by
  constructor
  · rintro ⟨_,make,hm⟩
    obtain ⟨u,read,pu⟩ := (unpack_time (M := M)).1
    have cost := charge (B := B) (s := csize) (fun x => word (f x)) (word_size h) pu
    exact ⟨_,M.of_eq (M.comp make read) (fun x =>
      (unpack_digits _ (f x) (Nat.size_le.mp le_rfl)).symm),sum_time hm cost⟩
  · rintro ⟨_,count,hc⟩
    obtain ⟨w,⟨_,width,ht⟩,hw,le⟩ := h
    obtain ⟨u,emit,pu⟩ := (write_time (M := M)).1
    exact ⟨_,M.of_eq (M.comp (M.pair count width) emit)
      (fun x => (write_eq _ _ (le x)).symm),sum_time (sum_time hc ht) (writer_bound hw le pu)⟩

end HasseJump.CountingEncode
