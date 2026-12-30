import MathProofs.HasseJump.PairProjectionList
import MathProofs.HasseJump.CountingClip

/-! # Parsimonious reductions in both directions

The input contains an order and a deletion list. The choice of star
centres and the choice of orientation on each star are erased.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param
open AnchorOrder (Four fours countFour)
open WeightedCNF (Problem Parsimonious pull_count)

abbrev Uniform := {x : Modulator.Source //
  ∃ D : StarDeletion (HasseAdj x.val.1.code.rel) (deletionSet x.val.1.code.N x.val.2),
    ∃ s, D.Uniform s}

instance : Code Uniform := Code.via Subtype.val Subtype.val_injective

def stars : Parameterized where
  I := Uniform
  size x := x.val.val.1.code.N
  param x := x.val.val.2.length

noncomputable def countStars (x : Uniform) := Modulator.countSource x.val

def compress (y : Four) : Uniform := by
  let P := y.val.val.1
  let l := y.val.val.2.1
  have flat : P.code.height ≤ 2 := y.val.property.1
  have pair : KnownPairs P.code := y.val.property.2.2.2.2.2
  let Q : Poset := ⟨code P.code,(project flat pair).1⟩
  have valid := owners_valid (CountingPosition.Paired.even_size P.code P.isPoset pair)
    y.val.property.2.1
  have stars := deletion (l := l) flat pair y.val.property.2.2.1 y.property
  exact ⟨⟨(Q,owners l),valid,⟨stars.choose⟩⟩,stars⟩

theorem count_compress (y : Four) : countFour y = countStars (compress y) :=
  (project y.val.property.1 y.val.property.2.2.2.2.2).2.1

theorem size_compress (y : Four) : stars.size (compress y) = fours.size y / 2 := rfl

theorem param_compress (y : Four) : stars.param (compress y) ≤ fours.param y :=
  owners_length y.val.val.2.1

theorem pts_compress {M : CostModel} : PTS M compress := by
  have raw : PTS M fun y : Four => y.val.val := PTS.ident.recode fun _ => rfl
  exact (((raw.fst'.comp pts_posetCode).comp pts_code).pair
    (raw.snd'.fst'.comp pts_owners)).recode fun _ => rfl

noncomputable def expand (x : Uniform) : Four :=
  ⟨Modulator.query x.val,by
    obtain ⟨D,s,ok⟩ := x.property
    exact coded_four x.val.val.1.code x.val.val.2 ok⟩

theorem pts_expand {M : CostModel} : PTS M expand := by
  have raw : PTS M fun x : Uniform => x.val := PTS.ident.recode fun _ => rfl
  exact (raw.comp Modulator.pts_query).recode fun _ => rfl

noncomputable def big : Problem := ⟨fours,countFour⟩
noncomputable def small : Problem := ⟨stars,countStars⟩

noncomputable def down (M : CostModel) : Parsimonious M big small :=
  Parsimonious.ofMap (P := big) (Q := small) compress count_compress
    (FPTComputable.of_pt (pts_compress (M := M)).1 ⟨12,2,CountingPosition.Flat.four_code⟩)
    id param_compress ⟨fun _ => 1,1,fun y => by
      change stars.size (compress y) ≤ 1 * (fours.size y+1)^1
      erw [size_compress,one_mul,pow_one]
      omega⟩

noncomputable def up (M : CostModel) : Parsimonious M small big :=
  Parsimonious.ofMap (P := small) (Q := big) expand (fun x => (Modulator.query_count x.val).symm)
    (FPTComputable.of_pt (pts_expand (M := M)).1 (by
      obtain ⟨a,b,h⟩ := Modulator.source_size
      exact ⟨a,b,fun x => h x.val⟩))
    (fun k => 2*k) (fun x => (Modulator.query_param x.val).le)
    ⟨fun _ => 2,1,fun x => by
      change 2 * stars.size x ≤ 2 * (stars.size x+1)^1
      rw [pow_one]
      omega⟩

theorem equivalent {M : CostModel} :
    FPTComputable M fours countFour ↔ FPTComputable M stars countStars :=
  ⟨pull_count (up M),pull_count (down M)⟩

end HasseJump.PairProjection
