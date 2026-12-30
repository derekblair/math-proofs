import MathProofs.HasseJump.ExpressionCutLocal

/-! # A single exponential in the largest local profile count

Charge every test of the subset recurrence and all order preprocessing.
The output is two integers, including when the interval is a singleton.
-/

namespace HasseJump.Clique.Search.Cuts.Local
open HasseTreedepth Param
open Profiles (quotient width)
open Parts (part Index largestCall)
open Slots.Syntax (Within)

variable {M : CostModel} {A : Type} [Code A] {X Y : A → ℕ}

private theorem smaller (x : PTS M X) (y : PTS M Y) : PTS M fun a => min (X a) (Y a) := by
  refine (PTS.cond' (PTS.le' x y) x y).of_eq fun a => ?_
  by_cases h : X a ≤ Y a <;> simp [min_def,h]

private theorem larger (x : PTS M X) (y : PTS M Y) : PTS M fun a => max (X a) (Y a) := by
  refine (PTS.cond' (PTS.le' x y) y x).of_eq fun a => ?_
  by_cases h : X a ≤ Y a <;> simp [max_def,h]

theorem pts_span : PTS M span :=
  (pts_maxList (PTS.cons' (PTS.const 1) (PTS.map' PTS.fst))).pair
    (pts_maxList (PTS.cons' (PTS.const 1) (PTS.map' PTS.snd)))

theorem pts_restrict : PTS M fun q : (ℕ × ℕ) × ℕ => restrict q.1 q.2 :=
  (larger PTS.fst.fst' (smaller (PTS.const 3) PTS.snd)).pair
    (smaller PTS.fst.snd' PTS.snd)

def charge (p : Poset) := 2^p.code.N + p.code.N
def fee (q : Index) := csize q + charge (quotient (part q.1 q.2))
def budget (p : Poset) := 2^Two.size p + p.code.N

variable (M) (d : Bool)

theorem trial : Within M charge (Numeric.endpoints d) := by
  refine ⟨Numeric.time d M,?_⟩
  have n : PolyIn (fun p : Poset => p.code.N) charge :=
    PolyIn.self.mono fun _ => Nat.le_add_left _ _
  refine ((n.add n).add (PolyIn.const 5)).mono fun p => ?_
  obtain ⟨l,r,_⟩ := interval d p
  have u : upper d p ≤ max 1 p.code.N := by
    simpa only [Fintype.card_fin] using! paired_size (Profiles.target d p)
  rw [Numeric.endpoints,csize_prod,csize_nat,csize_nat]
  omega

theorem call_time : Within M fee (call d) := by
  have lim (q : Index) : csize q ≤ fee q := Nat.le_add_right _ _
  have h := Within.of_pts ((Parts.pts_part (M := M)).comp Profiles.pts_quotient) lim
  exact h.comp (trial M d) (PolyIn.self.mono fun _ => Nat.le_add_left _ _)

private theorem start : Within M budget (fun p => p) := by
  have n : PolyIn (fun p : Poset => p.code.N) budget := PolyIn.self.mono fun _ => Nat.le_add_left _ _
  have size := PolyIn.comp (f := fun p : Poset => p) polyIn_csize_posets n
  obtain ⟨u,h,t⟩ := (PTS.ident (M := M) (α := Poset)).1
  exact ⟨⟨u,h,PolyIn.comp (f := id) t size⟩,size⟩

theorem coarse_time : Within M budget (coarse d) := by
  let xs := fun p : Poset => List.range p.code.N
  have prep : Within M budget (fun p => (p,xs p)) :=
    (start M).pair ((start M).post (PTS.range' (pts_posetCode.comp pts_N)))
  have bound : PolyIn (fun p => largestCall fee (p,xs p)) budget := by
    refine (prep.2.add (prep.2.add PolyIn.self)).mono fun p => ?_
    apply Nat.add_le_add_left
    apply maxList_le
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    have le := (Two.size_le p (Two.size p)).mp le_rfl i (List.mem_range.mp hi)
    exact Nat.add_le_add (csize_env_le (q := (p,xs p)) hi)
      (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2) le)
        ((Profiles.size_le (part p i)).trans (Parts.size_le p i)))
  exact (prep.comp (Parts.map_time (call_time M d)) bound).post pts_span

theorem time : Within M budget (bounds d) :=
  ((coarse_time M d).pair ((start M).post (Two.pts_discover 4 0 d).fst')).post pts_restrict

end HasseJump.Clique.Search.Cuts.Local
