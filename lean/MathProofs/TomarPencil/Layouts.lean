import MathProofs.TomarPencil.GridView
import Mathlib.Data.List.Sublists

/-! Unlabelled grids. Record the cells occupied by each zero occurring
twice or three times. The unused places (with multiplicity) are exactly
the singletons. We distinguish one diagonal and leave its labels free. -/
namespace TomarPencil.Tiles
open Finset

def triads : List ℕ := [98,140,161,266,84]
def dominoes : List ℕ := places.map fun a => 2^a.1.val ||| 2^a.2.val

theorem triad_mem : ∀ i j k : Cell, far i j → far i k → far j k →
    2^i.val ||| 2^j.val ||| 2^k.val ∈ (273 :: triads) := by decide +kernel

theorem main_bits : ∀ i : Cell, (273 : ℕ).testBit i.val = main i := by decide +kernel

/-- The two accumulators keep the positions used at least once and at
least twice. A third visit to a position makes the placement impossible. -/
def fits : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | once, twice, a::as =>
    (a &&& twice &&& 511 == 0) && fits (once ||| a) (twice ||| (once &&& a)) as

def uses (l : List ℕ) (i : Cell) := (l.filter (fun a => a.testBit i.val)).length

theorem fits_of_le {l : List ℕ} {a b : ℕ}
    (h : ∀ i : Cell, uses l i + (a.testBit i.val).toNat + (b.testBit i.val).toNat ≤ 2)
    (sub : ∀ i : Cell, b.testBit i.val → a.testBit i.val) : fits a b l = true := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    have t (i : Cell) : uses l i + (c.testBit i.val).toNat +
        (a.testBit i.val).toNat + (b.testBit i.val).toNat ≤ 2 := by
      have g := h i
      cases e : c.testBit i.val <;> simpa [uses,e] using g
    rw [fits,Bool.and_eq_true,beq_iff_eq]
    constructor
    · apply Nat.eq_of_testBit_eq
      intro j
      rw [show 511 = 2^9 - 1 by decide,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
        Nat.testBit_and,Nat.zero_testBit]
      by_cases k : j < 9
      · have g := t ⟨j,k⟩
        have u := sub ⟨j,k⟩
        change uses l ⟨j,k⟩ + (c.testBit j).toNat + (a.testBit j).toNat +
          (b.testBit j).toNat ≤ 2 at g
        change b.testBit j → a.testBit j at u
        cases x : c.testBit j <;> cases y : b.testBit j <;> simp
        rw [x,y,u y] at g
        simp at g
      simp [k]
    apply ih
    · intro i
      have g := t i
      have u := sub i
      rw [Nat.testBit_or,Nat.testBit_or,Nat.testBit_and]
      cases x : c.testBit i.val <;> cases y : a.testBit i.val <;> cases z : b.testBit i.val <;>
        simp [x,y,z] at g u ⊢ <;> omega
    intro i
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    exact fun u => Or.inl (u.elim (sub i) And.left)

def available (d : List ℕ) := dominoes.filter fun a => d.all fun b => a &&& b != a

/-- A layout lists the multiple zeros, starting with the distinguished
diagonal. The two-card subsets of a chosen diagonal are unavailable. -/
def layouts (h : ℕ) : List (List ℕ) :=
  (triads.sublistsLen (h-1)).flatMap fun d =>
    let t := 273 :: d
    ((available t).sublistsLen (9-2*h)).filterMap fun p =>
      if fits 0 0 (t ++ p) then some (t ++ p) else none

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

theorem one_size : (layouts 1).length = 102 := by decide +kernel
theorem two_size : (layouts 2).length = 432 := by decide +kernel
theorem three_size : (layouts 3).length = 414 := by decide +kernel

theorem ordered_subset {s : Finset ℕ} {l : List ℕ} {n : ℕ} (nd : l.Nodup)
    (sub : ∀ x ∈ s, x ∈ l) (size : s.card = n) :
    ∃ r ∈ l.sublistsLen n, r.Nodup ∧ r.toFinset = s := by
  let r := l.filter fun x => x ∈ s
  have eq : r.toFinset = s := by
    ext x
    simp only [r,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun h => ⟨sub x h,h⟩⟩
  have nr : r.Nodup := nd.filter _
  refine ⟨r,List.mem_sublistsLen.mpr ⟨List.filter_sublist,?_⟩,nr,eq⟩
  rw [← List.toFinset_card_of_nodup nr,eq,size]

theorem ordered_layout {d p : Finset ℕ} {h : ℕ}
    (main_in : 273 ∈ d) (ds : d.card = h) (ps : p.card = 9-2*h)
    (dt : ∀ x ∈ d, x ∈ (273 :: triads)) (pt : ∀ x ∈ p, x ∈ dominoes)
    (free : ∀ x ∈ p, ∀ y ∈ d, x &&& y ≠ x)
    (bound : ∀ i : Cell, ((d ∪ p).filter (fun x => x.testBit i.val)).card ≤ 2) :
    ∃ r q, (273 :: r) ++ q ∈ layouts h ∧ (273 :: r).Nodup ∧ q.Nodup ∧
      (273 :: r).toFinset = d ∧ q.toFinset = p := by
  obtain ⟨r,u,n,e⟩ := ordered_subset (s := d.erase 273) (n := h-1)
    (show triads.Nodup by decide) (fun x a =>
      (List.mem_cons.mp (dt x (mem_of_mem_erase a))).resolve_left (mem_erase.mp a).1)
    (by rw [card_erase_of_mem main_in,ds])
  have f : (273 :: r).toFinset = d := by rw [List.toFinset_cons,e,insert_erase main_in]
  obtain ⟨q,v,m,g⟩ := ordered_subset (s := p) (l := available (273 :: r))
    ((show dominoes.Nodup by decide).filter _) (fun x a =>
      List.mem_filter.mpr ⟨pt x a,List.all_eq_true.mpr fun y b =>
        bne_iff_ne.mpr (free _ a _ (by rw [← f]; exact List.mem_toFinset.mpr b))⟩) ps
  have nd : ((273 :: r) ++ q).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨?_,n⟩,m,?_⟩
    · intro k
      have t := List.mem_toFinset.mpr k
      rw [e] at t
      exact (mem_erase.mp t).1 rfl
    rintro x a _ b rfl
    exact free x (by rw [← g]; exact List.mem_toFinset.mpr b) x
      (by rw [← f]; exact List.mem_toFinset.mpr a) (Nat.and_self _)
  have z : ((273 :: r) ++ q).toFinset = d ∪ p := by rw [List.toFinset_append,f,g]
  have c : fits 0 0 ((273 :: r) ++ q) = true := by
    apply fits_of_le _ (fun _ t => t)
    intro i
    simpa only [uses,Nat.zero_testBit,Bool.toNat_false,Nat.add_zero,←
      List.toFinset_card_of_nodup (nd.filter (fun x => x.testBit i.val)),
      List.toFinset_filter,z] using bound i
  refine ⟨r,q,List.mem_flatMap.mpr ⟨r,u,List.mem_filterMap.mpr ⟨q,v,?_⟩⟩,
    (List.nodup_append.mp nd).1,m,f,g⟩
  simp only [c,ite_true]

theorem layouts_mem {d p : Finset ℕ} {h : ℕ}
    (main_in : 273 ∈ d) (ds : d.card = h) (ps : p.card = 9-2*h)
    (dt : ∀ x ∈ d, x ∈ (273 :: triads)) (pt : ∀ x ∈ p, x ∈ dominoes)
    (free : ∀ x ∈ p, ∀ y ∈ d, x &&& y ≠ x)
    (bound : ∀ i : Cell, ((d ∪ p).filter (fun x => x.testBit i.val)).card ≤ 2) :
    ∃ t ∈ layouts h, t.toFinset = d ∪ p := by
  obtain ⟨r,q,k,_,_,a,b⟩ := ordered_layout main_in ds ps dt pt free bound
  exact ⟨_,k,by rw [List.toFinset_append,a,b]⟩

end TomarPencil.Tiles
