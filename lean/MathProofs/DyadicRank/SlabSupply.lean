import MathProofs.DyadicRank.SlabSetupFee
import MathProofs.DyadicRank.SlabRun

/-! Construct the entire fixed-capacity bank. Keep the logical cost
of the two initializers separate from the bit writes of placement. -/
noncomputable section
namespace DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
open Cache.Slots.Deferred (cursorWidth)
open Arena (narrow)

def blank (z : ℕ) := fill (narrow 1 0) (cursorWidth z) 1 z

theorem blank_eq (z : ℕ) :
    blank z = (Array.replicate z (narrow 1 0),z*(3*cursorWidth z+3)+(4*cursorWidth z+2)) := by
  rw [blank,fill_eq _ _ _ _ (Packed.vertex_fit z),fillFee_eq]

def supply (n m : ℕ) : Option (Bank × ℕ × ℕ) :=
  let a := blank (stop n m 0)
  (boot n m).map fun t =>
    let b := meterPlace 0 a.1 t.1
    (b.1,a.2+t.2,b.2)

theorem supply_spec (n m : ℕ) :
    let z := stop n m 0
    ∃ (a : Bank) (r : PageStore n m) (s : Pages n m),
      supply n m = some (a,fillFee (cursorWidth z) 1 z + startup n m,z) ∧
      a.size = z ∧ Mirror 0 (blank z).1 a r ∧ Backed r s ∧ top n m 0 a = 0 := by
  let z := stop n m 0
  have hb : blank z = (Array.replicate z (narrow 1 0),fillFee (cursorWidth z) 1 z) :=
    fill_eq _ _ _ _ (Packed.vertex_fit z)
  have hs : (blank z).1.size = z := by rw [hb]; simp
  obtain ⟨r,s,he,_,hx,hr⟩ := boot_spec n m
  have h := place_spec (k := 0) (a := (blank z).1) hr hs.ge
  have ht := hx.stack.endAt
  rw [← hr.stack,List.length_finRange] at ht
  change r.cursor.val + m = m at ht
  refine ⟨_,r,s,?_,h.frame.size.trans hs,h,hr,h.top_eq.trans (by omega)⟩
  have hz : m*(pageBits n + cursorWidth m) + cursorWidth m = z := by
    change _ = stop n m 0
    rw [stop_eq,zero_add]
  simp only [supply,he,Option.map_some,meterPlace_eq,hz]
  exact congrArg (fun c => some (place 0 (blank z).1 r,c + startup n m,z))
    (congrArg Prod.snd hb)

end DyadicRank.Sieve.Pinned.Discovery.Bitmap.Slab
