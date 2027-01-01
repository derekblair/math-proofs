import MathProofs.HasseJump.PairProjectionIntrinsic

/-! # Forgetting both witnesses at height two

The jump input consists solely of the numbered order. Its private-pair
and height conditions are promises. Minimum deletions are used in the
bounds but never searched for by either reduction.
-/

namespace HasseJump.PairProjection.Hidden
open HasseTreedepth Param Finset
open WeightedCNF (Problem Parsimonious pull_count)

abbrev Input := {P : Poset // P.code.height ≤ 2 ∧ KnownPairs P.code}

instance instCodeInput : Code Input := Code.via Subtype.val Subtype.val_injective

def Admits (P : Poset) (k : ℕ) : Prop :=
  ∃ A : Finset (Fin P.code.N), ForestAfter (HasseAdj P.code.rel) A ∧
    FourAfter (HasseAdj P.code.rel) A ∧ A.card = k

noncomputable def distance (P : Poset) := sInf {k | Admits P k}

theorem attained (P : Poset) : Admits P (distance P) := by
  have forest : ForestAfter (HasseAdj P.code.rel) univ := by
    intro s ne live
    obtain ⟨x,hx⟩ := ne
    exact (live x hx (mem_univ x)).elim
  have four : FourAfter (HasseAdj P.code.rel) univ :=
    fun x _ hx _ _ => (hx (mem_univ x)).elim
  exact csInf_mem (s := {k | Admits P k}) ⟨_,univ,forest,four,rfl⟩

private theorem listing {n : ℕ} (A : Finset (Fin n)) :
    ∃ l, Modulator.ValidList n l ∧ deletionSet n l = A := by
  let l := A.toList.map Fin.val
  have same : deletionSet n l = A := by
    ext i
    simp only [deletionSet,mem_filter,mem_univ,true_and,l,List.mem_map,mem_toList,
      Fin.val_inj,exists_eq_right]
  refine ⟨l,⟨?_,?_⟩,same⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    exact x.isLt
  · rw [same]
    change (A.toList.map Fin.val).length = A.card
    rw [List.length_map,Finset.length_toList]

def halve (x : Input) : Poset :=
  ⟨code x.val.code,(project (P := x.val) x.property.1 x.property.2).1⟩

noncomputable def double (P : Poset) : Input :=
  ⟨(liftPoset P).val,(liftPoset P).property,knownPairs_lift P.code P.isPoset⟩

theorem halve_le (x : Input) : Intrinsic.distance (halve x) ≤ distance x.val := by
  obtain ⟨A,forest,four,num⟩ := attained x.val
  obtain ⟨l,valid,same⟩ := listing A
  rw [← same] at forest four num
  have good := deletion (P := x.val) (l := l) x.property.1 x.property.2 forest four
  have even := CountingPosition.Paired.even_size x.val.code x.val.isPoset x.property.2
  have short := owners_valid even valid
  exact (Intrinsic.distance_le (halve x) (deletionSet (x.val.code.N/2) (owners l)) good).trans
    (short.2.symm.le.trans ((owners_length l).trans_eq (valid.2.trans num)))

theorem double_le (P : Poset) : distance (double P).val ≤ 2 * Intrinsic.distance P := by
  obtain ⟨A,good,num⟩ := Intrinsic.attained P
  obtain ⟨l,valid,same⟩ := listing A
  rw [← same] at good num
  let q : Uniform := ⟨⟨(P,l),valid,⟨good.choose⟩⟩,good⟩
  have len : (doubleList l).length = 2 * Intrinsic.distance P :=
    (Modulator.length_double l).trans (congrArg (2 * ·) (valid.2.trans num))
  exact Nat.sInf_le (s := {k | Admits (double P).val k})
    ⟨deletionSet (2*P.code.N) (doubleList l),(PairProjection.expand q).val.property.2.2.1,
      (PairProjection.expand q).property,(PairProjection.expand q).val.property.2.1.2.symm.trans len⟩

/-- A minimum deletion on the cover lift may split private pairs.
Pull it back to the two copies, then discard every affected owner. -/
theorem double_bounds (P : Poset) :
    Intrinsic.distance P ≤ distance (double P).val ∧
    distance (double P).val ≤ 2 * Intrinsic.distance P := by
  refine ⟨?_,double_le P⟩
  obtain ⟨B,forest,four,num⟩ := attained (double P).val
  let e := copyE P.code
  let C := B.map e.symm.toEmbedding
  have mem (x) : x ∈ C ↔ e x ∈ B := by
    obtain ⟨y,rfl⟩ := e.symm.surjective x
    rw [Equiv.apply_symm_apply]
    exact mem_map' (f := e.symm.toEmbedding)
  have adj (x y : Node (Fin P.code.N)) :
      PairGraph.lifted P.code.rel x y ↔ HasseAdj (double P).val.code.rel (e x) (e y) := by
    have h := copy_adj P.code (copyE P.code x) (copyE P.code y)
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at h
    exact h.symm
  have : IsStrictOrder _ P.code.rel := P.isPoset
  have good : Intrinsic.Fits P (C.image Prod.fst) :=
    project_stars (r := P.code.rel) (G := PairGraph.lifted P.code.rel)
      (A := C.image Prod.fst) (B := C)
      (fun _ _ edge => Or.symm edge) (fun _ _ edge => edge)
      (fun _ hx _ m => hx (mem_image_of_mem _ m))
      (ForestAfter.pull e mem adj forest) (FourAfter.pull e mem adj four)
  refine (Intrinsic.distance_le P _ good).trans (card_image_le.trans_eq ?_)
  unfold C
  erw [card_map,num]

theorem pts_halve {M : CostModel} : PTS M halve := by
  have raw : PTS M fun x : Input => x.val := PTS.ident.recode fun _ => rfl
  exact ((raw.comp pts_posetCode).comp pts_code).recode fun _ => rfl

theorem pts_double {M : CostModel} : PTS M double :=
  (pts_liftPoset M).recode fun _ => rfl

noncomputable def orders : Parameterized where
  I := Input
  size x := x.val.code.N
  param x := distance x.val

noncomputable def count (x : Input) := minJumpCountCode x.val.code

noncomputable def problem : Problem := ⟨orders,count⟩

noncomputable def toOrdinary (M : CostModel) : Parsimonious M problem Intrinsic.problem :=
  Parsimonious.ofMap (P := problem) (Q := Intrinsic.problem) halve
    (fun x => (project (P := x.val) x.property.1 x.property.2).2.1)
    (FPTComputable.of_pt (P := orders) (pts_halve (M := M)).1 (by
      obtain ⟨c,e,h⟩ := polyIn_csize_posets
      exact ⟨c,e,fun x => h x.val⟩))
    id halve_le ⟨fun _ => 1,1,fun x => by
      change x.val.code.N / 2 ≤ 1 * (x.val.code.N+1)^1
      rw [one_mul,pow_one]
      omega⟩

noncomputable def fromOrdinary (M : CostModel) : Parsimonious M Intrinsic.problem problem :=
  Parsimonious.ofMap (P := Intrinsic.problem) (Q := problem) double
    (fun P => (minJumpCountCode_lift P.code P.isPoset).symm)
    (FPTComputable.of_pt (P := Intrinsic.orders) (pts_double (M := M)).1 polyIn_csize_posets)
    (2 * ·) double_le ⟨fun _ => 2,1,fun P => by
      change 2 * P.code.N ≤ 2 * (P.code.N+1)^1
      rw [pow_one]
      omega⟩

theorem counter_iff {M : CostModel} :
    FPTComputable M orders count ↔ FPTComputable M Intrinsic.orders (fun p => p.code.count) :=
  ⟨pull_count (fromOrdinary M),pull_count (toOrdinary M)⟩

theorem four_iff {M : CostModel} :
    FPTComputable M AnchorOrder.fours AnchorOrder.countFour ↔ FPTComputable M orders count :=
  Intrinsic.four_iff.trans counter_iff.symm

end HasseJump.PairProjection.Hidden
