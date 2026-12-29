import MathProofs.Erdos151.RamseyLocalNumbering
import MathProofs.Erdos151.RamseySeven23
import MathProofs.Erdos151.RamseyScreen66

/-! Some maximal rows meet every independent seven. At order 34 two
rows at the same root cover at least nine positions, even before
enlargement. In particular the enlarged rows cannot repeat. -/
open Finset
namespace Erdos151.ActiveCuts.RowMasks

def unionBits (n a b : ℕ) :=
  (List.range n).filter fun i => a.testBit i || b.testBit i

def afterRow (n : ℕ) (x y : ℕ × ℕ) : Bool :=
  decide (x.1 ≤ y.1) && (x.2 &&& y.2 == 0) && decide (9 ≤ (unionBits n x.1 y.1).length)

def noFamily (n : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => false
  | d+1, pool => pool.all fun x => noFamily n d (pool.filter (afterRow n x))

def wideCheck (g : List ℕ) : Bool :=
  let ts := rows g
  noFamily g.length 8 (ts.map fun z => (z.1,signatureAt 7 z.1 ts))

namespace CutSearch.PackedCuts.Local.Last.Wide

def exceptional : Graph :=
  [17041440, 4227592, 1066000, 2228482, 8454276, 532545, 4229408, 535568,
   17039944, 8455426, 2228868, 1065153, 33030144, 7356576, 25700356, 26476610,
   19530256, 13698056, 6848769, 348320, 178180, 341000, 405570, 184848, 119041]

abbrev Test66 (g : Graph) := spokeCheck 7 7 g = true ∨
  (spokeCheck 7 8 g = true ∨ wideCheck g = true ∨ g = exceptional) ∧ Costly g 7 7 43

def To25 (g : Graph) := Step Test66 6 6 28 25 g

end CutSearch.PackedCuts.Local.Last.Wide

noncomputable section
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S W : Finset V} {v a b : V}
    {g : List ℕ} {f : ℕ → V}

private theorem noFamily_sound {n d : ℕ} {pool : List (ℕ × ℕ)}
    (ok : noFamily n d pool = true) (p : V → ℕ × ℕ) (size : W.card = d)
    (sub : ∀ a ∈ W, p a ∈ pool)
    (pair : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → (p a).1 ≤ (p b).1 → afterRow n (p a) (p b) = true) :
    False := by
  induction d generalizing pool W with
  | zero => simp [noFamily] at ok
  | succ d ih =>
    obtain ⟨a,i,least⟩ := exists_min_image W (fun x => (p x).1) (card_pos.mp (by omega))
    rw [noFamily] at ok
    apply ih (List.all_eq_true.mp ok _ (sub a i)) (W := W.erase a)
    · rw [card_erase_of_mem i,size]; omega
    · intro b j
      obtain ⟨ne,m⟩ := mem_erase.mp j
      exact List.mem_filter.mpr ⟨sub b m,pair a i b m ne.symm (least b m)⟩
    exact fun x u y t => pair x (mem_erase.mp u).2 y (mem_erase.mp t).2

private theorem row_union (h : Thin G S 8) (sz : S.card = 34) (m : v ∈ S)
    (i : a ∈ neighborsIn G S v) (j : b ∈ neighborsIn G S v) (ne : a ≠ b) :
    9 ≤ (neighborsIn G (dual G S v) a ∪ neighborsIn G (dual G S v) b).card := by
  have s := (mem_neighbors.mp i).1
  have t := (mem_neighbors.mp j).1
  have out : b ∈ dual G S a := mem_dual.mpr ⟨t,ne.symm,neighbors_independent h.tf m i j⟩
  have bound := h.second_bound (k := 6) s out ramsey_seven23
  have eq : neighborsIn G S a ∩ neighborsIn G S b = label G S a b := by
    ext
    simp only [mem_inter,mem_neighbors,mem_label]
    tauto
  have total := card_union_add_card_inter (neighborsIn G S a) (neighborsIn G S b)
  rw [eq] at total
  have sub : neighborsIn G S a ∪ neighborsIn G S b ⊆
      insert v (neighborsIn G (dual G S v) a ∪ neighborsIn G (dual G S v) b) := by
    rw [h.row m i,h.row m j]
    intro x u
    simp only [mem_insert,mem_union,mem_erase] at u ⊢
    by_cases e : x = v <;> tauto
  have := (card_le_card sub).trans (card_insert_le _ _)
  omega

theorem Layout.no_wide (r : Layout G (dual G S v) g f) (h : Thin G S 8)
    (sz : S.card = 34) (m : v ∈ S) (d : (neighborsIn G S v).card = 8)
    (ok : wideCheck g = true) : False := by
  let W := neighborsIn G S v
  have enlarge (a) (i : a ∈ W) :
      ∃ J, neighborsIn G (dual G S v) a ⊆ J ∧ MaxRow G (dual G S v) J :=
    exists_maximal_ge_of_wellFoundedGT
      (fun I : Finset V => I ⊆ dual G S v ∧ Independent G I) _
      ⟨filter_subset _ _,(neighbors_independent h.tf (mem_neighbors.mp i).1).subset
        (filter_subset_filter _ sdiff_subset)⟩
  choose! J bigger mx using enlarge
  have encode (a) (i : a ∈ W) := r.complete (mx a i)
  choose! z mem code using encode
  let p := fun a => ((z a).1,signatureAt 7 (z a).1 (rows g))
  unfold wideCheck at ok
  refine noFamily_sound ok p d (fun x i => List.mem_map.mpr ⟨z x,mem x i,rfl⟩) ?_
  intro a i b j ne le
  simp only [afterRow,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨le,?_⟩,?_⟩
  · by_contra hit
    obtain ⟨l,u⟩ := Nat.exists_testBit_of_ne_zero hit
    rw [Nat.testBit_and,Bool.and_eq_true] at u
    obtain ⟨t,k,size,x,y⟩ := common_bit_at (k := 7) (ts := rows g)
      (a := (z a).1) (b := (z b).1) u.1 u.2
    obtain ⟨T,s,ind,card,c⟩ := r.sound k
    have bound := CutSearch.missed h m s ind (W := {a,b})
      (insert_subset i (singleton_subset_iff.mpr j)) (by
        intro w memW
        rcases mem_insert.mp memW with eq|eq
        · rw [eq]
          exact Disjoint.mono_right (bigger a i) (r.disjoint s c (code a i) x)
        rw [mem_singleton.mp eq]
        exact Disjoint.mono_right (bigger b j) (r.disjoint s c (code b j) y))
    rw [card_pair_eq_two_iff.mpr ne,card,size] at bound
    omega
  let ids := unionBits g.length (p a).1 (p b).1
  have sub : neighborsIn G (dual G S v) a ∪ neighborsIn G (dual G S v) b ⊆
      ids.toFinset.image f := by
    intro x u
    have inside : x ∈ dual G S v := (mem_union.mp u).elim
      (fun l => (mem_neighbors.mp l).1) (fun l => (mem_neighbors.mp l).1)
    obtain ⟨l,k,rfl⟩ := r.onto x inside
    refine mem_image.mpr ⟨l,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr k,Bool.or_eq_true.mpr ?_⟩),rfl⟩
    exact (mem_union.mp u).imp (fun e => (code a i l k).mpr (bigger a i e))
      (fun e => (code b j l k).mpr (bigger b j e))
  have bound := (row_union h sz m i j ne).trans ((card_le_card sub).trans card_image_le)
  rwa [List.toFinset_card_of_nodup (show ids.Nodup from List.nodup_range.filter _)] at bound

end
end Erdos151.ActiveCuts.RowMasks
