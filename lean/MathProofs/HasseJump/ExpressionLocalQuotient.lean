import MathProofs.HasseJump.ExpressionLocalCertificate

/-! # Exhaustive support search only on the remaining profiles -/

namespace HasseJump.Clique.Search.LocalSupports
open HasseTreedepth Param Slots.Syntax
open Profiles (width target quotient inflate)

variable (d : Bool) (p : Poset)

def solve : Source :=
  bif ready d p then quick d p else inflate p (Exterior.discover d (request d p))

theorem shortest (miss : ready d p = false) :
    ∃ t : Term (Fin p.code.N) (Fin (width d p)), t.Presents d (target d p) ∧
      solve d p = source t ∧ ∀ u : Term (Fin p.code.N) (Fin (width d p)),
        u.Presents d (target d p) → t.nodes ≤ u.nodes := by
  have spec := Exterior.discover_spec d (quotient p)
  rw [Profiles.width_eq] at spec
  obtain ⟨t,pres,e,best⟩ := spec
  obtain ⟨good,_,least⟩ := Profiles.shortest (Profiles.onto p) (Profiles.target_eq d p) pres best
  refine ⟨_,good,?_,least⟩
  rw [solve,miss,Bool.cond_false,request,miss,Bool.cond_false,e,Profiles.inflate_eq]

theorem solve_spec : PresentsAt d p (solve d p) (width d p) := by
  cases h : ready d p with
  | true =>
    rw [solve,h,Bool.cond_true]
    exact quick_spec d p h
  | false =>
    obtain ⟨t,ok,e,_⟩ := shortest d p h
    exact ⟨t,ok,e⟩

def cost := 2^(request d p).code.N + Exterior.volume (width d p) + p.code.N

theorem solve_time (M : CostModel) : Within M (cost d) (solve d) := by
  have start : Within M (cost d) (fun q => q) :=
    Saturated.input_time M fun _ => Nat.le_add_left _ _
  have charge : PolyIn (fun q => Exterior.budget d (request d q)) (cost d) := by
    refine PolyIn.self.mono fun q => ?_
    have size := (request_size d q).trans (Saturated.Local.request_size d q)
    exact Nat.add_le_add (Nat.add_le_add_left
      (Exterior.volume_mono (request_width d q)) _) size
  have call := (start.post (pts_request d)).comp (Exterior.discover_time d M) charge
  have merge : PTS M fun q : Poset × Source =>
      bif ready d q.1 then quick d q.1 else inflate q.1 q.2 :=
    PTS.cond' (PTS.fst.comp (pts_ready d)) (PTS.fst.comp (pts_quick d)) Profiles.pts_inflate
  exact (start.pair call).post merge

end HasseJump.Clique.Search.LocalSupports
