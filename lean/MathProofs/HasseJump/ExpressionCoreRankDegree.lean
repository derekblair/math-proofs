import MathProofs.HasseJump.ExpressionCoreRankCount
import MathProofs.HasseJump.ExpressionCoreRankTime

/-! # Polynomial fixed-threshold decisions, including negative instances

Work on the profile quotient of each component. The exponent is allowed
to depend on the trial threshold. The machine need not know the actual
minimum of any component or the order.
-/

namespace HasseJump.Clique.Search.Cores.Traces
open HasseTreedepth Param Finset
open Profiles (target quotient width)
open Parts (part)
open Exterior (wins trial)

variable (d : Bool) (j D : ℕ) (p : Poset)

def limit := (p.code.N+1)^j * 2^(j*(D*(D+1))+1)

def localBit := wins d p (bank p j (limit j D p)) j

def decideAt :=
  decide (1 ≤ j) && (List.range p.code.N).all fun i => localBit d j D (quotient (part p i))

theorem local_iff (few : mass p j ≤ limit j D p) :
    localBit d j D p = true ↔ width d p ≤ j := by
  have pos := lt_of_lt_of_le (mass_positive p j) few
  rw [localBit,Exterior.wins_iff]
  refine ⟨fun h => h.lower,fun le => ?_⟩
  obtain ⟨t,ok⟩ := ((Profiles.original_spec d p).2.1 j).mpr le
  exact ⟨t,(low ok).mono fun S m => (bank_mem p j pos S).mpr ⟨m,few⟩,ok⟩

theorem decide_iff (h : ∀ i < p.code.N, Degree (quotient (part p i)) D) :
    decideAt d j D p = true ↔ width d p ≤ j := by
  have ok (i) (hi : i < p.code.N) :
      localBit d j D (quotient (part p i)) = true ↔ width d (part p i) ≤ j := by
    rw [local_iff d j D _ (degree_bound (connected p i) (h i hi) j),Profiles.width_eq]
  rw [decideAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    ← Parts.palette_eq d p,Parts.colours_le_iff]
  exact and_congr_right fun _ => ⟨fun a i hi => (ok i hi).mp (a i (List.mem_range.mpr hi)),
    fun a i hi => (ok i (List.mem_range.mp hi)).mpr (a i (List.mem_range.mp hi))⟩

private theorem induced_degree {q : Poset} (f : Fin q.code.N → Fin p.code.N)
    (inj : Function.Injective f)
    (edges : ∀ x y, target false q x y → target false p (f x) (f y))
    (h : Degree p D) : Degree q D := by
  intro x
  have sub : (neighbors (target false q) x).image f ⊆ neighbors (target false p) (f x) := by
    intro z hz
    obtain ⟨y,m,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,edges x y (mem_filter.mp m).2⟩
  rw [← card_image_of_injective _ inj]
  exact (card_le_card sub).trans (h _)

theorem degree_part (h : Degree p D) (i : ℕ) : Degree (quotient (part p i)) D := by
  let q := part p i
  have base : Degree q D := induced_degree D p (q := q) (Parts.name p i)
    (Parts.inj p i) (fun x y => (Parts.target_iff p i false x y).mp) h
  apply induced_degree D q (Profiles.embed q) _ _ base
  · exact Function.LeftInverse.injective (Profiles.project_embed q)
  · intro x y a
    apply (Profiles.target_eq false q _ _).mp
    rw [Profiles.project_embed,Profiles.project_embed]
    exact a

theorem decide_degree (h : Degree p D) :
    decideAt d j D p = true ↔ width d p ≤ j :=
  decide_iff d j D p (fun i _ => degree_part D p h i)

variable {M : CostModel}

theorem pts_localBit : PTS M (localBit d j D) := by
  have cap : PTS M (limit j D) :=
    (((pts_posetCode.comp pts_N).add (PTS.const 1)).pow j).mul (PTS.const (2^(j*(D*(D+1))+1)))
  have masks : PTS M fun q => bank q j (limit j D q) :=
    pts_enumerate PTS.ident (PTS.const j) cap (PTS.const ([],[]))
  exact PTS.lt' (PTS.const 0) (PTS.length'
    (Exterior.pts_trial d PTS.ident masks (PTS.const j) (PolyIn.const (Exterior.volume j))))

theorem pts_decideAt : PTS M (decideAt d j D) :=
  (PTS.const (decide (1 ≤ j))).and' (pts_allB (PTS.range' (pts_posetCode.comp pts_N))
    ((Parts.pts_part.comp Profiles.pts_quotient).comp (pts_localBit d j D)))

end HasseJump.Clique.Search.Cores.Traces
