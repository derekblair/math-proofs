import MathProofs.DyadicRank.FlatClear
import MathProofs.DyadicRank.FlatReserve

/-! Test the entire reservation before touching the bank. An A-bit
frontier can name the excluded end, including the last possible end. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
open Cache.Slots.Deferred (cursorWidth)
open Slab (Bank Window)
open Arena (Word narrow)
variable {A k m c : ℕ} {b : Bank}

def wipe (k m c : ℕ) (b : Bank) :=
  let t := clear k b (m*cursorWidth c)
  let u := clear (base k m c) t.1 c
  (u.1,t.2+u.2)

theorem wipe_spec (hs : stop k m c ≤ b.size) :
    let t := wipe k m c b
    Image k (boot m c).1 t.1 ∧ Window k (stop k m c) b t.1 ∧ t.2 = m*cursorWidth c+c := by
  have hk : k ≤ base k m c := Nat.le_add_right _ _
  have hb : base k m c ≤ stop k m c := Nat.le_add_right _ _
  have ht : k+m*cursorWidth c ≤ b.size := hb.trans hs
  obtain ⟨e,he,_⟩ := clear_spec ht
  have hu : base k m c+c ≤ (clear k b (m*cursorWidth c)).1.size := by rw [e.size]; exact hs
  obtain ⟨f,hf,_⟩ := clear_spec hu
  have h := (clear_slice ht).keep f (Or.inl (by
    simp only [Slab.blank_eq,Array.size_replicate,base,le_refl]))
  exact ⟨⟨(boot_spec m c).1,h,clear_slice hu⟩,
    (e.widen le_rfl hb).trans (f.widen hk le_rfl),congrArg₂ Nat.add he hf⟩

def init (A k m c : ℕ) (b : Bank) : (Option (Word A) × Bank) × ℕ × ℕ :=
  let r := reserve A k m c
  match r.1 with
  | none => ((none,b),0,r.2)
  | some e =>
    let t := wipe k m c b
    ((some e,t.1),t.2,r.2)

theorem init_reject (b : Bank) (hs : 2^A ≤ stop k m c) :
    init A k m c b = ((none,b),0,reserveFee A k m c) := by
  unfold stop base at hs
  simp only [init,reserve_eq,ite_eq_right (not_lt.mpr hs)]

theorem init_spec (hb : b.size+1 = 2^A) (hs : stop k m c < 2^A) :
    let t := init A k m c b
    t.1.1 = some (narrow A (stop k m c)) ∧ Image k (boot m c).1 t.1.2 ∧
      Window k (stop k m c) b t.1.2 ∧ t.2 = (m*cursorWidth c+c,reserveFee A k m c) := by
  obtain ⟨hi,he,hp⟩ := wipe_spec (show stop k m c ≤ b.size by omega)
  unfold stop base at hs
  simp only [init,reserve_eq,ite_eq_left hs]
  exact ⟨rfl,hi,he,Prod.ext hp rfl⟩

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Compaction.Flat
