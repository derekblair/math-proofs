import Sound
import SlitRealizedProfile
import IntegerWitnessSound
import Mathlib.Tactic.Abel

namespace SlitDagReadout
open SignedSlitRows

variable {M J : Type} [AddCommGroup M] [AddCommGroup J]
variable {T : M ≃+ M} {x a b : M}

theorem smallStep_site (R : Restricted T x a b J) (v : Cell (Row J)) (lab : Nat) :
    SlitRealizedProfile.site (R.smallStep v lab) =
      NineDag.advance (SlitRealizedProfile.site v) lab := by
  rcases v with ⟨s,r,q⟩
  cases lab with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n <;> rfl

theorem beforeSites_length (w : List Nat) (s : NineDag.Site) :
    (NineDag.beforeSites s w).length = w.length := by
  induction w generalizing s with
  | nil => rfl
  | cons l w ih => simp [NineDag.beforeSites, ih]

theorem beforeSites_trace (R : Restricted T x a b J) (w : List Nat) (v : Cell (Row J))
    (i : Nat) (hi : i < w.length) :
    (NineDag.beforeSites (SlitRealizedProfile.site v) w)[i]'(by rwa [beforeSites_length]) =
    SlitRealizedProfile.site (SlitRealizedProfile.trace R w v i) := by
  induction w generalizing v i with
  | nil => simp at hi
  | cons l w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < w.length := by simpa using hi
      simp only [NineDag.beforeSites,List.getElem_cons_succ,
        SlitRealizedProfile.trace,List.take_succ_cons,List.foldl_cons]
      simpa only [smallStep_site] using ih (R.smallStep v l) i hi'


open IntegerWitnessChecker in
theorem vec_diff (n : Nat) (xs ys : NineDag.Row)
    (hx : xs.length = n) (hy : ys.length = n) :
    vec n (NineDag.rowDiff xs ys) = vec n xs - vec n ys := by
  funext i
  have ix : i.val < xs.length := hx ▸ i.isLt
  have iy : i.val < ys.length := hy ▸ i.isLt
  have iz : i.val < (NineDag.rowDiff xs ys).length := by
    simpa [NineDag.rowDiff, hx, hy] using i.isLt
  simp only [vec, Pi.sub_apply, List.getD, List.getElem?_eq_getElem ix, List.getElem?_eq_getElem iy, List.getElem?_eq_getElem iz, Option.getD_some]
  exact List.getElem_zipWith

open IntegerWitnessChecker in
theorem vec_neg (n : Nat) (xs : NineDag.Row) (hx : xs.length = n) :
    vec n (NineDag.rowNeg xs) = -vec n xs := by
  funext i
  have ix : i.val < xs.length := hx ▸ i.isLt
  have iz : i.val < (NineDag.rowNeg xs).length := by
    simpa [NineDag.rowNeg, hx] using i.isLt
  simp only [vec, Pi.neg_apply, List.getD, List.getElem?_eq_getElem ix, List.getElem?_eq_getElem iz, Option.getD_some]
  exact List.getElem_map (fun x : Int => -x)

open IntegerWitnessChecker in
theorem canon_eval_zero {n : Nat} (E : (Fin n → Int) →+ M)
    (xs ys : NineDag.Row) (hx : xs.length = n) (hy : ys.length = n)
    (hz : E (vec n xs) = E (vec n ys)) :
    E (vec n (NineDag.canon (NineDag.rowDiff xs ys))) = 0 := by
  have hd : E (vec n (NineDag.rowDiff xs ys)) = 0 := by
    rw [vec_diff n xs ys hx hy, map_sub, hz, sub_self]
  rcases NineDag.canon_sign (NineDag.rowDiff xs ys) with h | h
  · rwa [h]
  · rw [h, vec_neg, map_neg, hd, neg_zero]
    simp [NineDag.rowDiff, hx, hy]



theorem prefixes_length (P : NineDag.Profile) (n : List Nat) (h : P.word = n)
    (hp : P.preRows.length = P.word.length) :
    (NineDag.prefixes P).length = n.length := by
  simp [NineDag.prefixes, beforeSites_length, hp, h]

theorem prefixes_site (R : Restricted T x a b J) (P : NineDag.Profile)
    (v : Cell (Row J)) (hv : SlitRealizedProfile.site v = (false, P.origin == 1))
    (hp : P.preRows.length = P.word.length) (i : Nat) (hi : i < P.word.length) :
    ((NineDag.prefixes P)[i]'(by rwa [prefixes_length P P.word rfl hp])).1 =
      SlitRealizedProfile.site (SlitRealizedProfile.vertex R P.word v i) := by
  rw [SlitRealizedProfile.vertex_site]
  have h := beforeSites_trace R P.word v i hi
  unfold NineDag.prefixes
  rw [List.getElem_zip]
  simpa only [hv] using h

theorem prefixes_row (P : NineDag.Profile) (hp : P.preRows.length = P.word.length)
    (i : Nat) (hi : i < P.word.length) :
    ((NineDag.prefixes P)[i]'(by rwa [prefixes_length P P.word rfl hp])).2 =
    P.preRows[i]'(by rwa [hp]) := by
  unfold NineDag.prefixes
  rw [List.getElem_zip]

open IntegerWitnessChecker in
theorem prefix_eval_eq {n : Nat} (E : (Fin n → Int) →+ M)
    (R : Restricted T x a b J) (w : List Nat) (v : Cell (Row J))
    (i j : Nat) (ri rj : List Int)
    (hsᵢ : E (vec n ri) = relationEval a b (embedRow R.inc
      (SlitRealizedProfile.trace R w v i).2.2))
    (hsⱼ : E (vec n rj) = relationEval a b (embedRow R.inc
      (SlitRealizedProfile.trace R w v j).2.2))
    (h : SlitRealizedProfile.holds R.inc a b (SlitRealizedProfile.difference
      (SlitRealizedProfile.trace R w v i).2.2 (SlitRealizedProfile.trace R w v j).2.2)) :
    E (vec n ri) = E (vec n rj) := by
  rw [hsᵢ, hsⱼ]
  have h' := (SlitRealizedProfile.difference_iff R.inc x a b _ _).mp h
  simp only [eval] at h'
  unfold relationEval
  calc
    _ = (x + (SlitRealizedProfile.trace R w v i).2.2.first • a +
      (SlitRealizedProfile.trace R w v i).2.2.second • b +
      R.inc (SlitRealizedProfile.trace R w v i).2.2.carry) - x := by
        simp [embedRow] <;> abel
    _ = (x + (SlitRealizedProfile.trace R w v j).2.2.first • a +
      (SlitRealizedProfile.trace R w v j).2.2.second • b +
      R.inc (SlitRealizedProfile.trace R w v j).2.2.carry) - x := by
        simpa [embedRow] using congrArg (fun y : M => y - x) h'
    _ = _ := by simp [embedRow] <;> abel


open IntegerWitnessChecker in
/-- The canonical raw branch key produced by any equal-site true relation of
two actual signed prefixes. Both row semantics and the target DAG slot refer
to the same indexed prefixes; the sign-normalized difference is not guessed. -/
theorem true_collision_slot {n : Nat} {D : NineDag.Dag}
    (hD : NineDag.checkDag D = true) {atNode : Nat} {node : NineDag.Node}
    (hn : D[atNode]? = some node) {P : NineDag.Profile}
    (hP : node.profile = some P) (E : (Fin n → Int) →+ M)
    (R : Restricted T x a b J) (v : Cell (Row J))
    (hv : SlitRealizedProfile.site v = (false, P.origin == 1))
    (hp : P.preRows.length = P.word.length)
    (width : ∀ i (hi : i < P.word.length), (P.preRows[i]'(by rwa [hp])).length = n)
    (readout : ∀ i (hi : i < P.word.length),
      E (vec n (P.preRows[i]'(by rwa [hp]))) =
        relationEval a b (embedRow R.inc (SlitRealizedProfile.trace R P.word v i).2.2))
    (i j : Nat) (hij : i < j) (hj : j < P.word.length)
    (hs : SlitRealizedProfile.site (SlitRealizedProfile.vertex R P.word v i) =
      SlitRealizedProfile.site (SlitRealizedProfile.vertex R P.word v j))
    (hc : SlitRealizedProfile.holds R.inc a b (SlitRealizedProfile.difference
      (SlitRealizedProfile.trace R P.word v i).2.2 (SlitRealizedProfile.trace R P.word v j).2.2)) :
    ∃ (key : NineDag.Row) (slot child : Nat) (target : NineDag.Node),
      E (vec n key) = 0 ∧ P.keys[slot]? = some key ∧ node.kids[slot]? = some child ∧
        D[child]? = some target ∧ node.rank < target.rank := by
  have hi : i < P.word.length := Nat.lt_trans hij hj
  have li : i < (NineDag.prefixes P).length := by rwa [prefixes_length P P.word rfl hp]
  have lj : j < (NineDag.prefixes P).length := by rwa [prefixes_length P P.word rfl hp]
  have site := (prefixes_site R P v hv hp i hi).trans (hs.trans
    (prefixes_site R P v hv hp j hj).symm)
  have sound := (NineDag.profilesSound hD hn).1 P hP
  have hk := NineDag.every_collision_key sound i j li lj hij site
  let key := NineDag.canon (NineDag.rowDiff ((NineDag.prefixes P)[i]).2 ((NineDag.prefixes P)[j]).2)
  have hm : key ∈ NineDag.sameSiteRows P := by
    apply (NineDag.mem_computedKeys P key).mp
    rwa [← (NineDag.checked_keys sound).1]
  obtain ⟨slot,child,target,hslot,hchild,ht,hlt⟩ := (NineDag.branchSound hD hn hP key).mp hm
  refine ⟨key,slot,child,target,?_,hslot,hchild,ht,hlt⟩
  simp only [key,prefixes_row P hp i hi,prefixes_row P hp j hj]
  apply canon_eval_zero E _ _ (width i hi) (width j hj)
  exact prefix_eval_eq E R P.word v i j _ _ (readout i hi) (readout j hj) hc

#print axioms beforeSites_trace
#print axioms true_collision_slot
end SlitDagReadout
