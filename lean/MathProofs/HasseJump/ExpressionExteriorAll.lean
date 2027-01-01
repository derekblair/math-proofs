import MathProofs.HasseJump.ExpressionExteriorTime
import MathProofs.HasseJump.ExpressionSaturateTime

/-! # Unrestricted shortest synthesis with a binary support list

Only the outer list depends exponentially on n. Its base is two,
independent of the palette, even when the shortest length is required.
-/

namespace HasseJump.Clique.Search.Exterior
open HasseTreedepth Param Slots.Syntax
open Profiles (target width)
open Cuts.Numeric (code Masks)

def mask (n : ℕ) (a : List (ℕ × ℕ)) :=
  (List.range n).filter fun x => decide (Coded.shade (a,[]) x = 1)

def allSets (n : ℕ) : Masks := (Coded.paintRows n 1).map (mask n)

theorem count (n : ℕ) : (allSets n).length = 2^n := by
  rw [allSets,List.length_map,Coded.paintRows_length]

theorem listed_all {n : ℕ} (S : Finset (Fin n)) : Listed (allSets n) S := by
  let c : Fin n → Option (Fin 1) := fun x => if x ∈ S then some 0 else none
  have hit : c ∈ (Coded.paintRows n 1).map (Coded.paintKey n 1) := by
    rw [Coded.paintRows_eq]
    exact Saturated.covered c
  obtain ⟨a,ha,e⟩ := List.mem_map.mp hit
  refine List.mem_map.mpr ⟨a,ha,?_⟩
  rw [mask,← List.map_coe_finRange_eq_range,List.filter_map,code,Frontier.Exact.row,
    Frontier.listing]
  refine congrArg (List.map Fin.val) (List.filter_congr fun x _ => ?_)
  have digit := Coded.shade_first (a := (a,[])) (k := 1) ha x
  change Coded.shade (a,[]) x.val = ((Coded.paintKey n 1 a x).map fun i => i.val+1).getD 0
    at digit
  by_cases hx : x ∈ S <;> simp [Function.comp_def,digit,e,c,hx]

def full (p : Poset) : Input := (p,allSets p.code.N)

theorem full_optimal (d : Bool) (p : Poset) :
    AdmitsOn d p (allSets p.code.N) (width d p) := by
  obtain ⟨t,h,_⟩ := (Profiles.original_spec d p).2.2
  exact ⟨t,guided_of_all listed_all t,h⟩

def discover (d : Bool) (p : Poset) := solve d (full p)

theorem discover_spec (d : Bool) (p : Poset) :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      discover d p = source t ∧ ∀ u : Term (Fin p.code.N) (Fin (width d p)),
        u.Presents d (target d p) → t.nodes ≤ u.nodes := by
  obtain ⟨_,t,h,e,z⟩ := optimal (q := full p) (full_optimal d p)
  exact ⟨t,h,e,fun u => z u (guided_of_all listed_all u)⟩

variable {M : CostModel}

theorem pts_allSets {A : Type} [Code A] {N : A → ℕ} (n : PTS M N)
    (cap : PolyIn (fun x => 2^N x) csize) : PTS M fun x => allSets (N x) := by
  have rows := Coded.pts_paintRows n (PTS.const 1) cap
  refine PTS.map₂ (F := fun x => mask (N x)) rows ?_
  refine PTS.filter₂ (P := fun q : A × List (ℕ × ℕ) => fun i =>
    decide (Coded.shade (q.2,[]) i = 1)) (pts_up (PTS.range' n)) ?_
  exact PTS.eq' (((PTS.fst.snd'.pair (PTS.const [])).pair PTS.snd).comp Coded.pts_shade)
    (PTS.const 1)

theorem sets_time (M : CostModel) :
    Within M (fun p : Poset => 2^p.code.N + csize p) (fun p => allSets p.code.N) := by
  let Q := Frontier.PowerPad (fun _ : Poset => 2) (fun p => p.code.N)
  have v : PTS M fun q : Q => q.val := PTS.ident.recode fun _ => rfl
  have padded : PTS M fun q : Q => allSets q.val.1.code.N :=
    pts_allSets ((v.fst'.comp pts_posetCode).comp pts_N)
      (v.snd'.2.mono fun q => q.property.trans (by rw [csize_nat]; exact Nat.le_succ _))
  refine ⟨Frontier.unpadPower (f := fun p : Poset => allSets p.code.N)
    (PTS.const 2) (pts_posetCode.comp pts_N) padded,?_⟩
  let pack : Poset → Q := fun p => ⟨(p,2^p.code.N),le_rfl⟩
  apply PolyIn.comp (f := pack) padded.2
  refine (PolyIn.self.add (PolyIn.const 2)).mono fun p => ?_
  change csize (p,2^p.code.N) ≤ 2^p.code.N+csize p+2
  rw [csize_prod,csize_nat]
  omega

def budget (d : Bool) (p : Poset) := 2^p.code.N + volume (width d p) + p.code.N

theorem discover_time (d : Bool) (M : CostModel) : Within M (budget d) (discover d) := by
  have start : Within M (budget d) (fun p => p) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have cost : PolyIn (fun p => 2^p.code.N) (budget d) :=
    PolyIn.self.mono fun p => by unfold budget; omega
  have tags : PolyIn (fun p => volume (winner d (full p))) (budget d) := by
    refine PolyIn.self.mono fun p => ?_
    rw [(optimal (q := full p) (full_optimal d p)).1]
    change volume (width d p) ≤ budget d p
    unfold budget
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have pack : Within M (budget d) full :=
    start.pair (start.comp (sets_time M) (cost.add start.2))
  exact pack.comp (time d M) (tags.add pack.2)

end HasseJump.Clique.Search.Exterior
