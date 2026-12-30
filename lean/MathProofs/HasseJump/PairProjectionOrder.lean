import MathProofs.HasseJump.PairProjection

/-! # Exact recognition and counting at height at most two

Even size, the private comparisons and acyclicity are necessary and
sufficient. In particular no optimisation oracle is used in the test.
-/

namespace HasseJump.PairProjection
open HasseTreedepth Param Finset
open CountingPosition.Paired (even_size)

variable {P : Poset}

theorem shallow (h : P.code.height ≤ 2) {x y z}
    (xy : P.code.rel x y) (yz : P.code.rel y z) : False := by
  have cap : HeightLE P.code.rel P.code.height :=
    csInf_mem (s := {n | HeightLE P.code.rel n})
      ⟨P.code.N,fun s _ => (card_le_univ s).trans_eq (Fintype.card_fin _)⟩
  have xz := P.isPoset.trans x y z xy yz
  have ne (u v) (uv : P.code.rel u v) : u ≠ v := by
    rintro rfl
    exact P.isPoset.irrefl u uv
  have size : ({x,y,z} : Finset _).card = 3 := by
    simp [ne x y xy,ne y z yz,ne x z xz]
  have bound : ({x,y,z} : Finset _).card ≤ 2 := by
    refine (cap {x,y,z} ?_).trans h
    intro u hu v hv diff
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | exact (diff rfl).elim | exact .inl xy | exact .inl xz | exact .inl yz |
        exact .inr xy | exact .inr xz | exact .inr yz
  omega

theorem relabel (h : P.code.height ≤ 2) {hn : EvenSize P.code} (pr : Private hn)
    (a b : Node (Half P.code)) :
    LiftRel (arc P.code) a b ↔ P.code.rel (label hn a) (label hn b) := by
  rcases a with ⟨i,u⟩
  rcases b with ⟨j,v⟩
  constructor
  · rintro ⟨(lo : u = false),(hi : v = true),(same : i = j) | edge⟩
    · subst u; subst v; subst j
      exact pr i
    · subst u; subst v
      exact ((arc_iff hn i j).mp edge).2
  · intro edge
    have lo : u = false := by
      cases u
      · rfl
      · exact (shallow h (pr i) edge).elim
    have hi : v = true := by
      cases v
      · exact (shallow h edge (pr j)).elim
      · rfl
    subst u; subst v
    refine ⟨rfl,rfl,?_⟩
    by_cases eq : i = j
    · exact .inl eq
    exact .inr ((arc_iff hn i j).mpr ⟨eq,edge⟩)

theorem recognize (h : P.code.height ≤ 2) :
    KnownPairs P.code ↔ ∃ hn : EvenSize P.code, Private hn ∧ (code P.code).IsPoset := by
  constructor
  · intro pairs
    have hn := even_size P.code P.isPoset pairs
    exact ⟨hn,ranked P.isPoset pairs hn⟩
  rintro ⟨hn,pr,strict⟩ w hw i hi
  letI : IsStrictOrder (Half P.code) (code P.code).rel := strict
  let e := label hn
  obtain ⟨l,hl,rfl⟩ := minJumpExts_equiv (R := LiftRel (arc P.code))
    (S := P.code.rel) e (relabel h pr) hw
  obtain ⟨⟨v,b⟩,rfl⟩ := e.surjective i
  change (2 * v.val + b.toNat) % 2 = 0 at hi
  have lo : b = false := by
    cases b
    · rfl
    · rw [Bool.toNat_true] at hi
      omega
  subst b
  refine ⟨e (v,true),rfl,pr v,?_⟩
  exact (next_map e l (v,false)).trans
    (congrArg (Option.map e) (consecutive (reach P.code) hl v))

theorem project (h : P.code.height ≤ 2) (pairs : KnownPairs P.code) :
    (code P.code).IsPoset ∧ minJumpCountCode P.code = (code P.code).count ∧
      jumpNumber P = P.code.N / 2 - 1 := by
  obtain ⟨hn,pr,strict⟩ := (recognize h).mp pairs
  letI : IsStrictOrder (Half P.code) (code P.code).rel := strict
  let e := label hn
  obtain ⟨best,size⟩ := lift_count (reach P.code)
  have mapped := minJumpCount_map (ltX := LiftRel (arc P.code)) (ltY := P.code.rel)
    e.toEmbedding univ (fun a _ b _ => relabel h pr a b)
  have full : (univ : Finset (Node (Half P.code))).map e.toEmbedding = univ :=
    eq_univ_of_forall fun y => mem_map.mpr ⟨e.symm y,mem_univ _,e.apply_symm_apply y⟩
  rw [full] at mapped
  refine ⟨strict,mapped.trans size,?_⟩
  rw [jumpNumber,maxBumps_equiv (R := LiftRel (arc P.code)) (S := P.code.rel)
    e (relabel h pr),best]
  change P.code.N - 1 - Fintype.card (Fin (P.code.N / 2)) = _
  rw [Fintype.card_fin]
  unfold EvenSize at hn
  omega

end HasseJump.PairProjection
