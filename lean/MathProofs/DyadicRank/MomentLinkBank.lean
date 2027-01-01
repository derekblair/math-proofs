import MathProofs.DyadicRank.MomentLinkChain
import MathProofs.DyadicRank.Packing
import MathProofs.DyadicRank.Bits

/-! A splice on four banks indexed by the original vertex type.
Both new sizes use the original width. The output counts name
writes and the columns used to form the winning size. -/
namespace DyadicRank.MomentLink
open Arena (Word narrow narrow_ok)
open Batch (bits lt_two_pow)
variable {n : ℕ}

structure Banks (n : ℕ) where
  tag : Tags n
  head : Links n
  link : Links n
  size : Fin n → Word (bits n)

structure Holds (s : Banks n) (t : Book n) : Prop where
  tags : s.tag = t.tag
  sizes : ∀ x, (s.size x).val = t.size x
  lists : ∀ x, Path s.link (s.head x) (t.bucket x)

def boot (n : ℕ) : Banks n := ⟨id,some,fun _ => none,fun _ => narrow (bits n) 1⟩

theorem boot_holds (n : ℕ) : Holds (boot n) (start n) := by
  refine ⟨rfl,fun x => ?_,fun _ => ⟨rfl,rfl⟩⟩
  have hx := x.isLt
  exact narrow_ok _ _ (lt_of_le_of_lt (by omega : 1 ≤ n) (lt_two_pow n))

abbrev Work (n : ℕ) := Banks n × ℕ × ℕ

def patch (s : Banks n) (i j : Fin n) : Work n :=
  let v := trail s.link (s.head j) j (s.size i).val (s.head i) s.tag
  let b := Function.update (Function.update s.head i none) j (s.head i)
  let a := Bits.adc (bits n) (s.size i).val (s.size j).val 0
  let d := Function.update (Function.update s.size i (narrow (bits n) 0)) j (narrow (bits n) a.1)
  (⟨v.2.1,b,v.1,d⟩,v.2.2,a.2)

variable {t : Book n} {s : Banks n} {i j : Fin n}

theorem separate (ht : Good t) (h : i ≠ j) (z : Fin n)
    (hz : z ∈ t.bucket i) : z ∉ t.bucket j :=
  fun he => h (((ht.mem i z).mp hz).symm.trans ((ht.mem j z).mp he))

theorem patch_sizes (ht : Good t) (hs : Holds s t) (h : i ≠ j) (x : Fin n) :
    ((patch s i j).1.size x).val = (splice t i j).1.size x := by
  have ha := Bits.adc_spec _ _ _ 0 (s.size i).isLt (s.size j).isLt (by decide)
  by_cases hj : x = j
  · subst x
    have hu := size_le (splice_good ht h) j
    simp only [splice,Function.update_self] at hu
    simp only [patch,splice,Function.update_self,ha,Nat.add_zero]
    rw [hs.sizes,hs.sizes,narrow_ok _ _ (hu.trans_lt (lt_two_pow n))]
  · by_cases hi : x = i
    · subst x
      simp only [patch,splice,Function.update_of_ne h,Function.update_self,
        narrow_ok _ _ ((Nat.zero_le n).trans_lt (lt_two_pow n))]
    · simp only [patch,splice,Function.update_of_ne hj,Function.update_of_ne hi,hs.sizes]

theorem patch_spec (ht : Good t) (hs : Holds s t) (h : i ≠ j) (hi : t.bucket i ≠ []) :
    Holds (patch s i j).1 (splice t i j).1 ∧
      (patch s i j).2.1 = (splice t i j).2 ∧ (patch s i j).2.2 = bits n := by
  have hv := trail_spec (hs.lists i) (hs.lists j) (ht.distinct i) (separate ht h) j s.tag
  rw [ht.length i,← hs.sizes i] at hv
  obtain ⟨hp,hk,hw⟩ := hv
  rw [hs.tags] at hp
  have ha := Bits.adc_spec _ _ _ 0 (s.size i).isLt (s.size j).isLt (by decide)
  refine ⟨⟨?_,patch_sizes ht hs h,?_⟩,?_,congrArg Prod.snd ha⟩
  · simp only [patch,splice,hs.tags,hp]
  · intro x
    by_cases hj : x = j
    · subst x
      simp only [patch,splice,Function.update_self]
      exact hw hi
    · by_cases he : x = i
      · subst x
        simp only [patch,splice,Function.update_of_ne h,Function.update_self,Path]
      · simp only [patch,splice,Function.update_of_ne hj,Function.update_of_ne he]
        exact stable (hs.lists x) (fun z hz => hk z (separate ht he z hz))
  · simp only [patch,splice,hs.tags,hp]

end DyadicRank.MomentLink
