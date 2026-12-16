import MathProofs.ATSPCore.Rewire

/-! Correctness of every prepared bit. Only the mask controls which price
is used. Unavailable ports stay disabled even if their payload is negative. -/
noncomputable section
namespace ATSPCore.Meter
open Finset Circuit
open scoped Classical
variable {V I X Y : Type} {b L k m n a t u p q w : ℕ}

open Emit Emit.Form
def asPrice (b : ℕ) (D : V → V → ℤ) : Price V b → Bool :=
  fun p => decide (digit (D p.1 p.2.1) p.2.2.val)

def asEdge (E : V → V → Prop) (x : V × V) := decide (E x.1 x.2)

lemma pad_digit {z : ℤ} (h : fits z b) (i : Fin (b+2)) :
    digit z (extendIndex i).val ↔ digit z i.val := by
  change digit z (min i.val b) ↔ _
  rcases le_total i.val b with lo|hi
  · rw [min_eq_left lo]
  rw [min_eq_right hi]
  exact (sign h le_rfl).trans (sign h hi).symm

lemma magnitude {z : ℤ} (h : fits z b) : |z| ≤ 2^b := abs_le.mpr ⟨h.1,h.2.le⟩

variable (a : Instance V I b) (S : Finset V) (E : V → V → Prop) (D : V → V → ℤ)

def fitted (ok : ∀ u v, fits (D u v) b) : Job V I b :=
  ⟨a.N.overlay a.w S E D,by
    refine ⟨by positivity,fun u v => ⟨?_,fun i =>
      ⟨magnitude (a.row u i),magnitude (a.col i v)⟩⟩⟩
    simp only [Network.overlay]
    split
    · exact magnitude (ok u v)
    exact magnitude (a.price u v)⟩

def source := feed (fields a) (vector S) (asEdge E) (asPrice b D)

theorem prepared_data (ok : ∀ u v, fits (D u v) b) :
    unpackData (fun i => (connect i).val (source a S E D)) = (fitted a S E D ok).packet := by
  unfold unpackData Job.packet
  congr 1
  · funext i
    apply Bool.eq_iff_iff.mpr
    rcases i with (⟨u,v,i⟩|⟨(⟨u,j⟩|⟨j,v⟩),(_|i)⟩)
    · simp only [connect,entry,inside,original,both,either,neg,Form.val,source,feed,Sum.elim_inl,
        Sum.elim_inr,asPrice,fields,vector,fitted,Job.data,Network.overlay,
        Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
        decide_eq_true_eq,pad_digit (a.price u v),pad_digit (ok u v)]
      split <;> simp only [decide_eq_true_eq] <;> tauto
    all_goals
      simp only [connect,entry,both,Form.val,source,feed,Sum.elim_inl,Sum.elim_inr,vector,
        fields,Bool.and_eq_true,decide_eq_true_eq]
      simp only [Job.data,fitted,Network.overlay]
    · exact pad_digit (a.row u j) _
    exact pad_digit (a.col j v) _
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [connect,inside,both,either,neg,Form.val,source,feed,Sum.elim_inl,Sum.elim_inr,asEdge,
    vector,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,decide_eq_true_eq]
  simp only [fitted,Network.overlay]
  tauto

theorem prepared_prices :
    unpackPrices (fun i => (connect i).val (source a S E D)) = prices b a.w := by
  funext u v i
  apply Bool.eq_iff_iff.mpr
  simp only [unpackPrices,connect,original,Form.val,source,feed,Sum.elim_inl,fields,prices,
    decide_eq_true_eq]
  exact pad_digit (a.price u v) _

end ATSPCore.Meter
