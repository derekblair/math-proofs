import MathProofs.HasseJump.AnnotationMatrixSpec
import MathProofs.HasseJump.OrientRepresentatives

/-! # Selecting the largest nonempty column automatically

At that column every bump of the returned order is required. The
numerical index still uses the word order of the supplied presentation.
-/

namespace HasseJump.Clique.Verifier.Routes
open HasseTreedepth Param Finset
open Binary (Word value)
open Sparse.Circuit (Packet columns)
open Extrema.Program (top pts_top)

abbrev BestArg := Input × PosetCode × Word

def maximum (q : Packet) (n : ℕ) := top (columns q [] (List.range (n+1)))

def optimal (q : Packet × BestArg) :=
  seek (q.1,maximum q.1 q.2.2.1.N,q.2)

theorem pts_optimal {M : CostModel} : PTS M optimal := by
  have x : PTS M fun q : Packet × BestArg => q.2 := PTS.snd
  have n := x.snd'.fst'.comp pts_N
  have js := PTS.range' (n.add (PTS.const 1))
  have bins := (PTS.fst.pair ((PTS.const []).pair js)).comp Sparse.Circuit.pts_columns
  exact (PTS.fst.pair ((bins.comp pts_top).pair x)).comp pts_seek

variable {k : ℕ} {p : Poset} {ks : List (Fin k)} {t : Term (Fin p.code.N) (Fin k)}
  {D : Fin p.code.N → Fin p.code.N → Prop}

theorem maximum_eq (colors : ∀ c, c ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) :
    maximum (Sparse.Circuit.prepare ks t) p.code.N = maxBumps (R := p.code.rel) univ := by
  have : IsStrictOrder _ p.code.rel := p.isPoset
  have eq := (Sparse.Circuit.top_eq colors t).trans (Sparse.best_eq term reach colors)
  rw [Fintype.card_fin] at eq
  exact eq

private theorem at_maximum {w : List (Fin p.code.N)}
    {S : Fin p.code.N → Fin p.code.N → Bool}
    (ok : Feasible (coversB p.code.rel) S) (sz : cardRel S = maxBumps (R := p.code.rel) univ)
    (hw : w ∈ exts p.code.rel univ)
    (sub : ∀ x y, S x y = true → selOf p.code.rel (posUnder w) x y = true) :
    w ∈ minJumpExts (R := p.code.rel) univ ∧ selOf p.code.rel (posUnder w) = S := by
  have same := Slots.Syntax.Orientation.exact_bumps (P := p) hw sz sub
  have tails : tailsOf S = bumpSet p.code.rel (posUnder w) := by
    rw [← same]
    ext x
    simp [mem_tailsOf,selOf_eq_true,bumpSet]
  refine ⟨mem_minJumpExts.mpr ⟨hw,?_⟩,same⟩
  rw [bumps_eq_card (mem_exts.mp hw).1
    (fun x => ((mem_exts.mp hw).2.1 x).mpr (mem_univ x)),← tails,
    ← cardRel_eq_card_tailsOf _ ok.2.1,sz]

theorem optimal_spec (colors : ∀ c, c ∈ ks) (term : t.Presents true D)
    (reach : ∀ x y, p.code.rel x y ↔ Relation.TransGen D x y) (i : Word)
    (hi : value i < (Counter.family ks t p.code.rel []
      (maxBumps (R := p.code.rel) univ)).card) :
    let q := Sparse.Circuit.prepare ks t
    let u := input ks t
    let out := optimal (q,u,p.code,i)
    value (rank (q,maximum q p.code.N,u,out.1)) = value i ∧
      ∃ w ∈ minJumpExts (R := p.code.rel) univ, out.2 = w.map Fin.val ∧
        Slots.Machine.relation p.code.N out.1 = selOf p.code.rel (posUnder w) := by
  classical
  obtain ⟨mem,back,w,hw,eq,sub⟩ :=
    (sizes (p := p) colors term reach (maxBumps (R := p.code.rel) univ)).2 i hi
  obtain ⟨ok,_,sz⟩ := (mem_filter.mp mem).2
  obtain ⟨best,same⟩ := at_maximum (p := p) ok sz hw sub
  dsimp only [optimal]
  rw [maximum_eq (p := p) colors term reach]
  exact ⟨back,w,best,eq,same.symm⟩

end HasseJump.Clique.Verifier.Routes
