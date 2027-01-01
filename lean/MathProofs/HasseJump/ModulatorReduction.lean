import MathProofs.HasseJump.Modulator
import MathProofs.HasseJump.CodedPairs

/-! # A parsimonious reduction with a supplied deletion list

The source counts extensions after being given a modulator to stars.
The target is supplied with a modulator to a forest of component diameter
at most five and the exact jump number. Every even index is paired with
its successor in every optimum. The hardness of the source is separate.
-/

namespace HasseJump.Modulator
open Finset HasseTreedepth Param

/-- The list contains only valid indices and counts each deleted vertex once. -/
def ValidList (n : ℕ) (l : List ℕ) : Prop :=
  (∀ i ∈ l, i < n) ∧ l.length = (deletionSet n l).card

abbrev Source := {x : Poset × List ℕ //
  ValidList x.1.code.N x.2 ∧
  Nonempty (StarDeletion (HasseAdj x.1.code.rel) (deletionSet x.1.code.N x.2))}

abbrev Target := {y : Poset × List ℕ × ℕ //
  y.1.code.height ≤ 2 ∧ ValidList y.1.code.N y.2.1 ∧
  ForestAfter (HasseAdj y.1.code.rel) (deletionSet y.1.code.N y.2.1) ∧
  FiveAfter (HasseAdj y.1.code.rel) (deletionSet y.1.code.N y.2.1) ∧
  jumpNumber y.1 = y.2.2 ∧ KnownPairs y.1.code}

instance : Code Source := Code.via Subtype.val Subtype.val_injective
instance : Code Target := Code.via Subtype.val Subtype.val_injective

def stars : Parameterized where
  I := Source
  size x := x.val.1.code.N
  param x := x.val.2.length

def forests : Parameterized where
  I := Target
  size y := y.val.1.code.N
  param y := y.val.2.1.length

noncomputable def countSource (x : Source) := x.val.1.code.count
noncomputable def countTarget (y : Target) := minJumpCountCode y.val.1.code

theorem length_double (l : List ℕ) : (doubleList l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change (2*x :: (2*x+1) :: doubleList l).length = _
    rw [List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem bounds_double {l : List ℕ} {n : ℕ} (h : ValidList n l) :
    ∀ i ∈ doubleList l, i < 2*n := by
  intro i hi
  obtain ⟨v,hv,hi⟩ := List.mem_flatMap.mp hi
  have := h.1 v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

/-- The erased promises use the centres of the original stars only in the proof. -/
noncomputable def query (x : Source) : Target := by
  let p := x.val.1
  let l := x.val.2
  refine ⟨((liftPoset p).val,doubleList l,p.code.N-1),
    height_liftCode p.code,?_⟩
  have : IsStrictOrder _ p.code.rel := p.isPoset
  obtain ⟨D⟩ := x.property.2
  obtain ⟨card,forest,five⟩ := coded_modulator p.code l D
  refine ⟨⟨bounds_double x.property.1,?_⟩,forest,five,jumpNumber_lift p,
    knownPairs_lift p.code p.isPoset⟩
  change (doubleList l).length = (deletionSet (2*p.code.N) (doubleList l)).card
  rw [length_double,card]
  exact congrArg (2 * ·) x.property.1.2

theorem query_count (x : Source) : countTarget (query x) = countSource x :=
  minJumpCountCode_lift x.val.1.code x.val.1.isPoset

theorem query_param (x : Source) : forests.param (query x) = 2 * stars.param x :=
  length_double x.val.2

theorem query_size (x : Source) : forests.size (query x) = 2 * stars.size x := rfl

theorem pts_query {M : CostModel} : PTS M query := by
  have raw : PTS M (fun x : Source => x.val) := PTS.ident.recode fun _ => rfl
  have p := raw.fst'.comp pts_posetCode
  have build := (p.comp pts_liftCode).pair
    ((raw.snd'.comp pts_doubleList).pair ((p.comp pts_N).sub (PTS.const 1)))
  exact build.recode fun _ => rfl

theorem source_size : PolyIn (fun x : Source => csize x) stars.size := by
  refine ⟨12,2,fun x => ?_⟩
  have len : x.val.2.length ≤ x.val.1.code.N := by
    rw [x.property.1.2]
    simpa only [Fintype.card_fin] using card_le_univ (deletionSet x.val.1.code.N x.val.2)
  have l := csize_le_of_entries x.property.1.1
  have p := PosetCode.csize_le x.val.1.code
  change csize x.val.1.code + csize x.val.2 + 1 ≤ 12 * (x.val.1.code.N+1)^2
  nlinarith [Nat.mul_le_mul_right x.val.1.code.N len]

/-- The implication between counting algorithms does not assume either
problem hard. The parameter is the supplied list length on both sides. -/
theorem extensions_of_minJump {M : CostModel} (h : FPTComputable M forests countTarget) :
    FPTComputable M stars countSource := by
  obtain ⟨t,run,f,e,bound⟩ := h
  obtain ⟨u,make,g,b,cost⟩ :=
    FPTComputable.of_pt (P := stars) (pts_query (M := M)).1 source_size
  refine ⟨_,M.of_eq (M.comp make run) (fun x => (query_count x).symm),
    fun k => g k + f (2*k) * 2^e,b+e,fun x => ?_⟩
  have q : t (query x) ≤ f (2 * stars.param x) * 2^e * (stars.size x + 1)^e := by
    have hv := congrArg₂ (fun k n : ℕ => f k * (n+1)^e) (query_param x) (query_size x)
    refine (bound (query x)).trans (hv.le.trans ?_)
    rw [mul_assoc,← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)
  rw [add_mul]
  exact Nat.add_le_add
    ((cost x).trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_right b e))))
    (q.trans (Nat.mul_le_mul_left _ (succ_pow_le (Nat.le_add_left e b))))

end HasseJump.Modulator
