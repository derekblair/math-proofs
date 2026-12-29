import MathProofs.DyadicRank.StoredQuotIdentity
import MathProofs.DyadicRank.StoredBindProgram
import MathProofs.DyadicRank.WalkFormula

/-! Scatter each endpoint once per side. Empty addresses still
receive a zero. The combined prelude always has eight gates per vertex. -/
namespace DyadicRank.StoredQuot
open Finset Tape Tape.Formula Tape.Ram
open StoredJet (Site)
open StoredBind (Aux)
open MomentTwin (Maps)
variable {n p : ℕ} {R : Type} [CommRing R]

def bins (f : Fin n → Fin n) := turn (fun x => [f x])

theorem bins_spec (f : Fin n → Fin n) (i : Fin n) :
    (bins f i).Nodup ∧ (bins f i).toFinset = univ.filter (fun x => f x = i) := by
  constructor
  · change ((MomentTwin.transpose (fun x => [f x])).1 i).Nodup
    rw [MomentTwin.transpose_eq]
    exact (List.nodup_finRange n).filter _
  · rw [bins,turn_set]
    ext x
    simp [Sieve.Pinned.sources,eq_comm]

def rowSum (p : ℕ) (b : Bool) (l : List (Fin n)) : Formula (Site n p) :=
  collect (fun x => .leaf (.inl b,x)) l

def sums (C : Maps n) (p : ℕ) : Aux n → Formula (Site n p) :=
  let u := bins C.left
  let v := bins C.right
  fun a => rowSum p a.1 (if a.1 then v a.2 else u a.2)

theorem sums_simple (C : Maps n) (p : ℕ) (a : Aux n) : SimpleFormula (sums C p a) :=
  (collect_simple_iff (fun x => (.leaf (.inl a.1,x) : Formula (Site n p)))
    (if a.1 then bins C.right a.2 else bins C.left a.2)).mpr fun _ _ => True.intro

theorem row_value (v : Site n p → R) (b : Bool) (f : Fin n → Fin n) (i : Fin n) :
    value v (rowSum p b (bins f i)) = weight v b f i := by
  obtain ⟨hd,he⟩ := bins_spec f i
  rw [rowSum,value_collect,← List.sum_toFinset _ hd,he]
  <;> rfl

theorem row_size (p : ℕ) (b : Bool) (f : Fin n → Fin n) :
    (∑ i, (rowSum p b (bins f i)).size) = 4*n := by
  have he (i : Fin n) : (rowSum p b (bins f i)).size =
      1 + ∑ _x ∈ univ.filter (fun x => f x = i), (3:ℕ) := by
    obtain ⟨hd,hs⟩ := bins_spec f i
    rw [rowSum,size_collect,← List.sum_toFinset _ hd,hs]
    <;> rfl
  have hm : ∀ x ∈ univ, f x ∈ univ := fun _ _ => mem_univ _
  simp_rw [he]
  rw [sum_add_distrib,sum_fiberwise_of_maps_to hm]
  simp only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul]
  <;> ring

theorem sums_size (C : Maps n) (p : ℕ) : (∑ a, (sums C p a).size) = 8*n := by
  have h (b : Bool) : (∑ i, (sums C p (b,i)).size) = 4*n := by
    cases b
    · exact row_size p false C.left
    · exact row_size p true C.right
  rw [Fintype.sum_prod_type]
  simp only [h,sum_const,card_univ,Fintype.card_bool,Nat.nsmul_eq_mul]
  <;> ring

end DyadicRank.StoredQuot
