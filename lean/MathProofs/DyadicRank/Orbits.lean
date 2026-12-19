import MathProofs.DyadicRank.Raw
import MathProofs.DyadicRank.Copies
import Mathlib.Data.Fintype.Prod

/-! Exact integer output routines. A cycle copy is an injective adjacency
preserving cyclic ordering up to change of origin and reversal. A biclique
copy has a distinguished two-vertex shore, which matters when p = 2. -/
noncomputable section
namespace DyadicRank
open Finset

section
variable {V : Type} [Fintype V] [LinearOrder V]

def bicliqueCount (o : Order V) (N : V → Finset V) (p : ℕ) :=
  (biclique o N (fun _ => 1) (fun _ => 1) (fun _ : Fin p => fun _ => 1)).num.natAbs /
    (2 * p.factorial)

theorem bicliqueCount_eq (o : Order V) (N : V → Finset V) (hN : ∀ x, x ∉ N x)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) (p : ℕ) :
    bicliqueCount o N p = copies N p := by
  have he : 2 * (p.factorial : ℚ) * copies N p =
      ((2 * p.factorial * copies N p : ℕ) : ℚ) := by push_cast; rfl
  rw [bicliqueCount, biclique_copies o N hN hs, he, Rat.num_natCast, Int.natAbs_natCast]
  exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (Nat.factorial_pos _))

end

namespace Necklace
variable {V : Type} [DecidableEq V] {k : ℕ} [NeZero k]

def turn (a : ZMod k × Bool) (i : ZMod k) :=
  if a.2 then a.1 - i else a.1 + i

def orbit (f : ZMod k → V) := univ.image fun a => f ∘ turn a

private theorem self_mem (f : ZMod k → V) : f ∈ orbit f := by
  refine mem_image.mpr ⟨(0,false), mem_univ _, ?_⟩
  funext i
  simp [turn]

private theorem closed (f : ZMod k → V) (a : ZMod k × Bool) :
    orbit (f ∘ turn a) ⊆ orbit f := by
  intro g hg
  obtain ⟨b, _, rfl⟩ := mem_image.mp hg
  refine mem_image.mpr ⟨(turn a b.1, xor a.2 b.2), mem_univ _, ?_⟩
  funext i
  simp only [Function.comp_apply]
  congr 1
  obtain ⟨x, e⟩ := a
  obtain ⟨y, d⟩ := b
  cases e <;> cases d <;> simp [turn] <;> ring

omit [DecidableEq V] [NeZero k] in
private theorem turn_injective (hk : 3 ≤ k) {f : ZMod k → V} (hf : Function.Injective f) :
    Function.Injective (fun a => f ∘ turn a) := by
  have h2 : (2 : ZMod k) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod k).val = 2 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    norm_num at h
    intro e
    rw [e, ZMod.val_zero] at h
    contradiction
  have hn : (-1 : ZMod k) ≠ 1 := fun h => h2 (by
    calc
      (2 : ZMod k) = 1 + 1 := one_add_one_eq_two.symm
      _ = 0 := (congrArg (fun x : ZMod k => x + 1) h.symm).trans (neg_add_cancel _))
  rintro ⟨x,e⟩ ⟨y,d⟩ h
  have ht (i : ZMod k) := hf (congrFun h i)
  have he := ht 0
  have hd := ht 1
  cases e <;> cases d <;> simp [turn] at he hd ⊢ <;> subst y
  all_goals simp [sub_eq_add_neg, hn, Ne.symm hn] at hd ⊢

theorem orbit_size (hk : 3 ≤ k) {f : ZMod k → V} (hf : Function.Injective f) :
    (orbit f).card = 2 * k := by
  rw [orbit, card_image_of_injective _ (turn_injective hk hf), card_univ, Fintype.card_prod,
    ZMod.card, Fintype.card_bool, mul_comm]

variable [Fintype V]

def edges (k : ℕ) [NeZero k] : Finset (ZMod k × ZMod k) :=
  univ.image (fun i => (i,i+1))

def labeled (k : ℕ) [NeZero k] (N : V → List V) := Raw.maps (edges k) N true

theorem labeled_iff (f : ZMod k → V) (N : V → List V) :
    f ∈ labeled k N ↔ Function.Injective f ∧ ∀ i, f (i+1) ∈ N (f i) := by
  simp [labeled, Raw.mem_maps, edges]

private theorem valid {N : V → List V} (hs : ∀ x y, x ∈ N y ↔ y ∈ N x)
    {f : ZMod k → V} (hf : f ∈ labeled k N) (a : ZMod k × Bool) :
    f ∘ turn a ∈ labeled k N := by
  obtain ⟨hi, he⟩ := (labeled_iff _ _).mp hf
  rw [labeled_iff]
  constructor
  · apply hi.comp
    intro i j hij
    unfold turn at hij
    split at hij <;> simpa using hij
  · intro i
    obtain ⟨x,e⟩ := a
    cases e
    · simpa [turn, add_assoc] using he (x+i)
    · apply (hs _ _).mpr
      simpa [turn, show x - (i+1) + 1 = x - i by ring] using he (x-(i+1))

def copies (k : ℕ) [NeZero k] (N : V → List V) := (labeled k N).image orbit

theorem normalization (hk : 3 ≤ k) (N : V → List V)
    (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    (labeled k N).card = 2 * k * (copies k N).card := by
  rw [card_eq_sum_card_image orbit, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro s hs'
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hs'
  have hf' := orbit_size hk ((labeled_iff _ _).mp hf).1
  have he : ((labeled k N).filter fun g => orbit g = orbit f) = orbit f := by
    ext g
    rw [mem_filter]
    constructor
    · rintro ⟨_,h⟩
      rw [← h]
      exact self_mem g
    · intro hg
      obtain ⟨a,_,rfl⟩ := mem_image.mp hg
      have h := valid hs hf a
      refine ⟨h, eq_of_subset_of_card_le (closed f a) ?_⟩
      rw [hf', orbit_size hk ((labeled_iff _ _).mp h).1]
  rw [he, hf']

def count (k : ℕ) [NeZero k] (N : V → List V) : ℕ :=
  (Raw.output (edges k) N true (fun _ => 1)).1.toNat / (2 * k)

theorem count_eq (hk : 3 ≤ k) (N : V → List V) (hs : ∀ x y, x ∈ N y ↔ y ∈ N x) :
    count k N = (copies k N).card := by
  rw [count, (Raw.output_exact _ _ _ _).1]
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one, Int.toNat_natCast]
  change (labeled k N).card / (2*k) = _
  rw [normalization hk N hs, Nat.mul_div_cancel_left _ (by omega)]

end Necklace
end DyadicRank
