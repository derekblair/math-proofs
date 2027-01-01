import MathProofs.HasseJump.BagSelectCapacity
import MathProofs.HasseJump.BagSelectIndex

/-! # Charging the input rows of the partition transitions

Count the local cube and both Cartesian products before compatibility
tests. Include all passes, including those with zero final multiplicity.
This charge leaves list scans and the bit cost per transition separate.
-/

namespace HasseJump.Frontier.Detour.Select.Colour
open Finset Guide Mass

variable {n a : ℕ} {G : Graph n} {U C A : Area n} {p : Query n} {t : GuideTree n}

def visits (G : Graph n) (U C : Area n) (p : Query n) : GuideTree n → ℕ
  | .tip A => (cube A).card
  | .fork A l r =>
    let s := start (clip G A) A U C p
    let x := sweep G U C p l
    let y := sweep G U C p r
    (cube A).card + s.card * x.card + (attach A l.bag s x).card * y.card +
      (visits G U C p l + visits G U C p r)

def nodes : GuideTree n → ℕ
  | .tip _ => 1
  | .fork _ l r => 1 + (nodes l + nodes r)

def perNode (n a : ℕ) := 8^a + 8^a * limit n a + (8^a * limit n a) * limit n a

theorem limit_mono {i : ℕ} (h : i ≤ a) : limit n i ≤ limit n a := by
  unfold limit
  gcongr <;> omega

theorem start_card : (start G A U C p).card ≤ 8^A.card := by
  rw [start,collect_card,← cube_card]
  exact card_image_le

theorem visits_le (sym : ∀ x y, G x y = G y x) (links : t.Linked)
    (size : ∀ B ∈ t.bags, B.card ≤ a) :
    visits G U C p t ≤ nodes t * perNode n a := by
  induction t with
  | tip A =>
    rw [visits,nodes,one_mul,perNode,cube_card]
    have le := Nat.pow_le_pow_right (by decide : 0 < 8) (size A (by simp [GuideTree.bags]))
    omega
  | fork A l r il ir =>
    have al := size A (by simp [GuideTree.bags])
    have sl : ∀ B ∈ l.bags, B.card ≤ a := fun B m =>
      size B (mem_insert_of_mem (mem_union_left _ m))
    have sr : ∀ B ∈ r.bags, B.card ≤ a := fun B m =>
      size B (mem_insert_of_mem (mem_union_right _ m))
    have ml : l.bag ∈ l.bags := by cases l <;> simp [GuideTree.bags,GuideTree.bag]
    have mr : r.bag ∈ r.bags := by cases r <;> simp [GuideTree.bags,GuideTree.bag]
    have le := Nat.pow_le_pow_right (by decide : 0 < 8) al
    have sx := (sweep_card (U := U) (C := C) (p := p) sym links.1).trans (limit_mono (sl _ ml))
    have sy := (sweep_card (U := U) (C := C) (p := p) sym links.2.1).trans (limit_mono (sr _ mr))
    have sa := (start_card (G := clip G A) (U := U) (C := C) (p := p) (A := A)).trans le
    rw [visits,nodes,add_mul,one_mul,add_mul]
    refine Nat.add_le_add ?_ (Nat.add_le_add (il links.1 sl) (ir links.2.1 sr))
    rw [perNode,cube_card]
    exact Nat.add_le_add (Nat.add_le_add le (Nat.mul_le_mul sa sx))
      (Nat.mul_le_mul ((combine_card _ _ _ _).trans (Nat.mul_le_mul sa sx)) sy)

def queryVisits (G : Graph n) (t : GuideTree n) (L : Finset (Area n)) (U : Area n)
    (p : Query n) := visits G U ∅ p t + ∑ C ∈ L, visits G U C p t

variable {L : Finset (Area n)} {b k : ℕ}

theorem queryVisits_le (sym : ∀ x y, G x y = G y x) (links : t.Linked)
    (size : ∀ B ∈ t.bags, B.card ≤ a) :
    queryVisits G t L U p ≤ (1 + L.card) * (nodes t * perNode n a) := by
  rw [queryVisits,add_mul,one_mul]
  refine Nat.add_le_add (visits_le sym links size) ?_
  simpa only [sum_const,smul_eq_mul] using
    (sum_le_sum (s := L) (fun C _ => visits_le (C := C) (U := U) (p := p) sym links size))

theorem rankVisits_le (sym : ∀ x y, G x y = G y x) (links : t.Linked)
    (size : ∀ B ∈ t.bags, B.card ≤ a) (i : ℕ) :
    ((Index.requests (count G t L b k U) i).map (queryVisits G t L U)).sum ≤
      (2*n+1) * ((1 + L.card) * (nodes t * perNode n a)) := by
  have charge (qs : List (Query n)) :
      (qs.map (queryVisits G t L U)).sum ≤ qs.length * ((1 + L.card) * (nodes t * perNode n a)) := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (_ * _)]
      exact Nat.add_le_add (queryVisits_le sym links size) ih
  refine (charge _).trans (Nat.mul_le_mul_right _ ?_)
  rw [(Index.requests_spec _ _).1]
  split <;> omega

end HasseJump.Frontier.Detour.Select.Colour
