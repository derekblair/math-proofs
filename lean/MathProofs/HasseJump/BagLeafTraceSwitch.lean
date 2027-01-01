import MathProofs.HasseJump.BagLeafTracePins

/-! # A sparse output dictionary and a uniform machine for its queries

The dictionary depends on the output alphabet, cap and prices. It has no
columns for input targets, graph rows, seen sets or the local bag. Only
the listed loads for each result mask need be considered. This module
charges lookup and rounding, leaving dictionary construction separate.
-/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior Slack Finset

variable {n : ℕ} {c : Config n} {H : List (Head n)} {h : Head n}
  {x y : Option (Head n)} {i : ℕ}

def alternatives (H : List (Head n)) := none :: H.map some

def tag (H : List (Head n)) (x : Option (Head n)) := (alternatives H).idxOf x

def amounts (c : Config n) (h : Head n) :=
  loads (c.price (mask h)) (c.cap - (mask h).card)

abbrev Switch := ℕ × ℕ × ℕ × ℕ

def entry (H : List (Head n)) (h : Head n) (i : ℕ) (x y : Option (Head n)) : Switch :=
  (tag H (some h),i,tag H x,tag H y)

def dictionary (c : Config n) (H : List (Head n)) :=
  H.flatMap fun h =>
    ((amounts c h).sort (· ≤ ·)).flatMap fun i =>
      (alternatives H).flatMap fun x =>
        ((alternatives H).filter fun y => decide (send c.price c.cap (mask h) i x y = h)).map
          (entry H h i x)

theorem dictionary_bound {μ : ℕ} (cheap : ∀ h ∈ H, c.price (mask h) ≤ μ) :
    (dictionary c H).length ≤ H.length * (2*(μ+1) * ((H.length+1) * (H.length+1))) := by
  unfold dictionary
  apply Edit.flat_bound
  intro h m
  have len : (alternatives H).length = H.length + 1 := by simp [alternatives]
  have bound : ((amounts c h).sort (· ≤ ·)).length ≤ 2*(μ+1) := by
    rw [length_sort]
    exact (loads_card _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (cheap h m) _))
  refine le_trans ?_ (Nat.mul_le_mul_right _ bound)
  apply Edit.flat_bound
  intro i _
  rw [← len]
  apply Edit.flat_bound
  intro x _
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem tag_none (H : List (Head n)) : tag H none = 0 := by simp [tag,alternatives]

theorem alt_mem (m : h ∈ H) : some h ∈ alternatives H :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem entry_mem (m : h ∈ H) (l : x ∈ alternatives H) (r : y ∈ alternatives H)
    (a : i ∈ amounts c h) :
    entry H h i x y ∈ dictionary c H ↔ h = send c.price c.cap (mask h) i x y := by
  constructor
  · intro e
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp e
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hg
    obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hj
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp hu
    have ok := of_decide_eq_true (List.mem_filter.mp hw).2
    have rev := eq.symm
    simp only [entry,Prod.mk.injEq,tag,List.idxOf_inj (alt_mem m),Option.some.injEq,
      List.idxOf_inj l,List.idxOf_inj r] at rev
    obtain ⟨rfl,rfl,rfl,rfl⟩ := rev
    exact ok.symm
  intro e
  exact List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr ⟨_,(mem_sort _).mpr a,
    List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨r,decide_eq_true e.symm⟩,rfl⟩⟩⟩⟩

def hit (D : List Switch) (z i x y : ℕ) :=
  D.any fun row => decide (row.1 = z) && (decide (row.2.1 = i) &&
    (decide (row.2.2.1 = x) && decide (row.2.2.2 = y)))

theorem hit_iff (D : List Switch) (z i x y : ℕ) :
    hit D z i x y = true ↔ (z,i,x,y) ∈ D := by
  simp [hit]

def charge (a K p q : ℕ) (B D : Mask) :=
  roundUp a (K-D.length) (B.length-D.length+p+q)

theorem charge_eq (c : Config n) (v : Cell n) (e : mask v.out = v.bag ∩ c.outgoing) :
    charge (c.price (v.bag ∩ c.outgoing)) c.cap (load v.fst) (load v.snd)
      (names v.bag) (names (mask v.out)) = amountOut c v := by
  have diff : v.bag.card - (v.bag ∩ c.outgoing).card = (v.bag \ c.outgoing).card := by
    have := card_sdiff_add_card_inter v.bag c.outgoing
    omega
  rw [charge,names_length,names_length,e,diff]
  rfl

variable {M : CostModel} {X : Type} [Code X] {a K p q : X → ℕ} {B D : X → Mask}

theorem pts_round {r : X → ℕ} (u : PTS M a) (v : PTS M r) (w : PTS M p) :
    PTS M fun z => roundUp (a z) (r z) (p z) := by
  have f : PTS M fun z => max (p z) (r z-a z) := by
    refine (PTS.ite (PTS.le' w (v.sub u)).1 (v.sub u) w).of_eq fun z => ?_
    split
    · exact max_eq_right ‹_›
    exact max_eq_left (le_of_not_ge ‹_›)
  exact PTS.ite (PTS.le' w u).1 w f

theorem pts_charge (u : PTS M a) (v : PTS M K) (l : PTS M p) (r : PTS M q)
    (b : PTS M B) (d : PTS M D) :
    PTS M fun z => charge (a z) (K z) (p z) (q z) (B z) (D z) :=
  pts_round u (v.sub (PTS.length' d)) ((((PTS.length' b).sub (PTS.length' d)).add l).add r)

theorem pts_hit {T : X → List Switch} (t : PTS M T) (u : PTS M a) (v : PTS M K)
    (l : PTS M p) (r : PTS M q) :
    PTS M fun z => hit (T z) (a z) (K z) (p z) (q z) :=
  pts_anyB t ((PTS.eq' PTS.snd.fst' (pts_up u)).and'
    ((PTS.eq' PTS.snd.snd'.fst' (pts_up v)).and'
      ((PTS.eq' PTS.snd.snd'.snd'.fst' (pts_up l)).and'
        (PTS.eq' PTS.snd.snd'.snd'.snd' (pts_up r)))))

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
