import MathProofs.DyadicRank.StoredRelayRead
import MathProofs.DyadicRank.StoredPivotField

/-! Write the coefficient column and the selected row consecutively,
distinguishing the two occurrences of any common vertex by their tags.
Recover a term before allowing the next term to overwrite its slice. -/
noncomputable section
namespace DyadicRank.StoredRelay
open Sieve.Pinned.Discovery.Bitmap.Slab (Bank Window)
open Hier (Strip)
open StoredPivot (strip)
variable {n q A b c : ℕ} {m : Bank}

abbrev Term (n q : ℕ) := (Fin n → ZMod q) × (Fin n → ZMod q)

def tags (xs ys : List (Fin n)) : List (Fin n ⊕ Fin n) :=
  xs.map Sum.inl ++ ys.map Sum.inr

def Local (xs ys : List (Fin n)) (a : Term n q) :=
  ∀ i ∉ tags xs ys, Sum.elim a.1 a.2 i = 0

theorem strip_local [Fact q.Prime] (N : Route.Input n) (xs ys : List (Fin n)) :
    ∀ a ∈ strip (ZMod q) N xs.toFinset ys.toFinset, Local xs ys a := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  intro i hi
  cases i with
  | inl x =>
    have hx : x ∉ xs := fun h => hi (List.mem_append_left _ (List.mem_map_of_mem h))
    simp [hx]
  | inr y =>
    have hy : y ∉ ys := fun h => hi (List.mem_append_right _ (List.mem_map_of_mem h))
    simp [StoredPivot.mat,Sparse.support,hy]

def one (A b c : ℕ) (xs ys : List (Fin n)) (a : Term n q) (m : Bank) :
    Term n q × Bank × ℕ :=
  let z := relay A b c (tags xs ys) (Sum.elim a.1 a.2) m
  ((fun x => z.1 (.inl x),fun y => z.1 (.inr y)),z.2)

theorem one_spec [NeZero q] (hq : q ≤ 2^b) (xs ys : List (Fin n)) (a : Term n q)
    (ha : Local xs ys a) (hm : c+(xs.length+ys.length)*b ≤ m.size)
    (hc : c+(xs.length+ys.length)*b < 2^A) :
    let z := one A b c xs ys a m
    z.1 = a ∧ Window c (c+(xs.length+ys.length)*b) m z.2.1 ∧
      z.2.2 = (xs.length+ys.length)*cost A b := by
  have hl : (tags xs ys).length = xs.length+ys.length := by simp [tags]
  rw [← hl] at hm hc
  obtain ⟨he,hw,hp⟩ := relay_spec hq _ _ ha hm hc
  rw [hl] at hw hp
  refine ⟨?_,hw,hp⟩
  dsimp only [one]
  rw [he]
  rfl

def pass (A b c : ℕ) (xs ys : List (Fin n)) :
    Strip (Fin n) (ZMod q) → Bank → Strip (Fin n) (ZMod q) × Bank × ℕ
  | [], m => ([],m,0)
  | a::as, m =>
    let z := one A b c xs ys a m
    let r := pass A b c xs ys as z.2.1
    (z.1::r.1,r.2.1,z.2.2+r.2.2)

theorem pass_eq [NeZero q] (hq : q ≤ 2^b) (xs ys : List (Fin n))
    (w : Strip (Fin n) (ZMod q)) (hw : ∀ a ∈ w, Local xs ys a)
    (hm : c+(xs.length+ys.length)*b ≤ m.size) (hc : c+(xs.length+ys.length)*b < 2^A) :
    let z := pass A b c xs ys w m
    z.1 = w ∧ Window c (c+(xs.length+ys.length)*b) m z.2.1 ∧
      z.2.2 = w.length * ((xs.length+ys.length)*cost A b) := by
  induction w generalizing m with
  | nil => exact ⟨rfl,Window.refl _ _ _,by simp [pass]⟩
  | cons a as ih =>
    obtain ⟨he,hz,hp⟩ := one_spec hq xs ys a (hw a List.mem_cons_self) hm hc
    obtain ⟨ht,hr,hf⟩ := ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
      (hm.trans_eq hz.size.symm)
    simp only [pass,he,ht,hp,hf,List.length_cons,Nat.succ_mul as.length]
    exact ⟨trivial,hz.trans hr,Nat.add_comm _ _⟩

theorem pass_spec [Fact q.Prime] (hq : q ≤ 2^b) (N : Route.Input n) (xs ys : List (Fin n))
    (hm : c+(xs.length+ys.length)*b ≤ m.size) (hc : c+(xs.length+ys.length)*b < 2^A) :
    let w := strip (ZMod q) N xs.toFinset ys.toFinset
    let z := pass A b c xs ys w m
    z.1 = w ∧ Window c (c+(xs.length+ys.length)*b) m z.2.1 ∧
      z.2.2 = w.length * ((xs.length+ys.length)*cost A b) :=
  pass_eq hq xs ys _ (strip_local N xs ys) hm hc

end DyadicRank.StoredRelay
