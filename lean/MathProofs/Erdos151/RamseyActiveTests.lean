import MathProofs.Erdos151.RamseyActiveFloors
import MathProofs.Erdos151.RamseyCutTests

/-! Apply the same numerical hypotheses to the existing order-63 routes. -/
open Finset
open scoped Classical
namespace Erdos151

variable {q lo hi : ℕ} {X : Fin q → Finset (Fin q)}

theorem ResidualGraph.active_floor (r : ResidualGraph lo hi X)
    (p : ActiveCuts.Inputs (Fin q)) : ResidualGraph (ActiveCuts.eight q) hi X := by
  have h : Thin r.graph univ 8 := by
    constructor
    · intro x y z _ _ _ xy xz yz
      exact disjoint_left.mp (r.edge x y xy).2 xz yz
    · intro I _ ind
      exact r.cap I (fun _ m => disjoint_left.mpr fun _ n e => ind m n e)
  have lb := p.lowerEight h
  rw [r.mass_eq,card_univ,Fintype.card_fin] at lb
  exact ⟨r.loopless,r.edge,lb,r.upper,r.cap⟩

set_option synthInstance.maxSize 2048 in
theorem ActiveCuts.unlisted {d k : ℕ}
    {C : List ((Fin q → Fin q → Bool) × ExtensionCert q d)}
    (p : ActiveCuts.Inputs (Fin q)) (h : UnlistedTest C k (ActiveCuts.eight q) hi) :
    UnlistedTest C k lo hi := by
  intro X r out needs L
  cases ok : layerTest 9 k 30 lo hi X L with
  | false => rfl
  | true =>
    have t := r.active_floor p
    have pass : layerTest 9 k 30 (ActiveCuts.eight q) hi X L = true := by
      unfold layerTest at ok ⊢
      rw [decide_eq_true_eq] at ok ⊢
      obtain ⟨a,b,c,d',e,f,_,g,i⟩ := ok
      exact ⟨a,b,c,d',e,f,t.lower,g,i⟩
    exact pass.symm.trans (h X t out needs L)

theorem critical125 (p : ActiveCuts.Inputs (Fin 34))
    (test : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 125 132 X → Critical X → Contains34 X) :
    CriticalCover132 := fun X r => test X (r.active_floor p)

theorem census125 (p : ActiveCuts.Inputs (Fin 34))
    (test : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 125 130 X → Critical X → Contains34 X) :
    Census34 := census_by_witnesses.mpr fun X r => test X (r.active_floor p)

/-- The three switched fields already start above these floors. -/
theorem remaining_from_active (p32 : ActiveCuts.Inputs (Fin 32))
    (p33 : ActiveCuts.Inputs (Fin 33)) (p34 : ActiveCuts.Inputs (Fin 34))
    (test : ∀ X : Fin 34 → Finset (Fin 34), ResidualGraph 125 130 X → Critical X → Contains34 X)
    (seven : UnlistedTest examples33 7 113 121) (eight : UnlistedTest examples32 8 101 112)
    (a : SwitchedTest examples33 6 121 121 362 362)
    (b : SwitchedTest examples32 6 112 112 362 362)
    (c : SwitchedTest examples32 7 108 112 356 364) : Remaining41 :=
  ⟨census125 p34 test,ActiveCuts.unlisted p33 seven,
    ActiveCuts.unlisted p32 eight,a,b,c⟩

theorem bound_from_125 {V : Type*} [Fintype V] (G : SimpleGraph V) (hk : G.CliqueFree 4)
    (n : 63 ≤ Fintype.card V) (h : H13 V) (p : ActiveCuts.Inputs (Fin 34))
    (short : OrientedShortFrom 125) (sparse : PartnerTestSeven 125 130)
    (first : PartnerTestSeven 131 131) (second : PartnerTestOpen 132 132) :
    ∃ T : Finset V, T.card ≤ Fintype.card V - 13 ∧ Transversal G T := by
  refine bound_from_four_triples G hk n h (fun X r => short X (r.active_floor p)) ?_ first second
  intro X r out _
  have t : ResidualGraph 125 130 X := r.active_floor p
  exact sparse X t out (fun m => absurd t.lower (by omega))

end Erdos151
