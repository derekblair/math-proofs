import MathProofs.Erdos151.RamseyCutComplete

/-! Bound the degree of a deleted root using only maximal rows.
A pair of its neighbors cannot miss the same independent k-set.
This works at any cap k + 1 and needs no edge budget. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks

def spokeSignatures (k : ℕ) (g : List ℕ) :=
  let ts := rows g
  ts.map fun z => signatureAt k z.1 ts

def spokeCheck (k d : ℕ) (g : List ℕ) : Bool :=
  let xs := spokeSignatures k g
  (xs.all fun x => x != 0) && excludes d xs

noncomputable section
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {v : V}
    {g : List ℕ} {f : ℕ → V} {k d : ℕ}

theorem Layout.spoke_bound [Fintype V] (r : Layout G (dual G S v) g f)
    (h : Thin G S (k+1)) (m : v ∈ S) (ok : spokeCheck k d g = true) :
    (neighborsIn G S v).card < d := by
  by_contra! large
  obtain ⟨W,sub,num⟩ := exists_subset_card_eq large
  have enlarge (a) (i : a ∈ W) :
      ∃ J, neighborsIn G (dual G S v) a ⊆ J ∧ MaxRow G (dual G S v) J :=
    exists_maximal_ge_of_wellFoundedGT
      (fun I : Finset V => I ⊆ dual G S v ∧ Independent G I) _
      ⟨filter_subset _ _,(neighbors_independent h.tf (mem_neighbors.mp (sub i)).1).subset
        (filter_subset_filter _ sdiff_subset)⟩
  choose! J bigger mx using enlarge
  have encode (a) (i : a ∈ W) := r.complete (mx a i)
  choose! z mem code using encode
  let w := fun a => signatureAt k (z a).1 (rows g)
  have present (a) (i : a ∈ W) : w a ∈ spokeSignatures k g :=
    List.mem_map.mpr ⟨z a,mem a i,rfl⟩
  change ((spokeSignatures k g).all (fun x => x != 0) &&
    excludes d (spokeSignatures k g)) = true at ok
  obtain ⟨nz,safe⟩ := Bool.and_eq_true_iff.mp ok
  have apart (a) (i : a ∈ W) (b) (j : b ∈ W) (ne : a ≠ b) : w a &&& w b = 0 := by
    by_contra hit
    obtain ⟨l,p⟩ := Nat.exists_testBit_of_ne_zero hit
    rw [Nat.testBit_and,Bool.and_eq_true] at p
    obtain ⟨t,u,size,x,y⟩ := common_bit_at (k := k) (ts := rows g)
      (a := (z a).1) (b := (z b).1) p.1 p.2
    obtain ⟨T,s,ind,card,c⟩ := r.sound u
    have bound := CutSearch.missed h m s ind (W := {a,b})
      (insert_subset (sub i) (singleton_subset_iff.mpr (sub j))) (by
        intro a' p'
        rcases mem_insert.mp p' with eq|eq
        · rw [eq]
          exact Disjoint.mono_right (bigger a i) (r.disjoint s c (code a i) x)
        rw [mem_singleton.mp eq]
        exact Disjoint.mono_right (bigger b j) (r.disjoint s c (code b j) y))
    rw [card_pair_eq_two_iff.mpr ne,card,size] at bound
    omega
  have inj : Set.InjOn w ↑W := by
    intro a i b j eq
    by_contra ne
    have zero := apart a i b j ne
    rw [eq,Nat.and_self] at zero
    have nonzero : w b ≠ 0 := by simpa using List.all_eq_true.mp nz _ (present b j)
    exact nonzero zero
  apply excludes_sound (D := W.image w) safe ((card_image_of_injOn inj).trans num)
  · intro x i
    obtain ⟨a,u,rfl⟩ := mem_image.mp i
    exact present a u
  intro x i y j ne
  obtain ⟨a,u,rfl⟩ := mem_image.mp i
  obtain ⟨b,t,rfl⟩ := mem_image.mp j
  exact apart a u b t (fun eq => ne (congrArg w eq))

end
end Erdos151.ActiveCuts.RowMasks
