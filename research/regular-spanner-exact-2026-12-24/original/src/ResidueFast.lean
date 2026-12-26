import Compose
open GraphClassRows
namespace ResidueFast
inductive Key where
  | direct (i : ℕ)
  | cycle (lo h : ℕ)
  | eq (pos : ℕ) (neg : Bool)
def rowVal (d p m ρ : ℕ) : Key→NumericRow
  | .direct i => (packetSelectedDirect d p m ρ [i]).2.headD ([],0)
  | .cycle lo h => packetCycleCanonical d p m ρ lo h
  | .eq pos neg => packetEqDirect d p m ρ pos neg
def keyCheck (d p m ρ : ℕ) : Key→Bool
  | .direct i => decide (i<(packetSelectedFast d p m ρ []).1)
  | .cycle lo h =>
    if hh : h<max (m+ρ) (p+ρ-1)+1 then
      decide (lo∈[2,3,4,m+ρ] ∧ (⟨h,hh⟩ : Fin (max (m+ρ) (p+ρ-1)+1))∈
        degreeLabels (classIndexDegree (m+ρ) (p+ρ-1)))
    else false
  | .eq pos _ => decide (pos<packetEqCount d p m ρ)
def indexOk (d p m ρ : ℕ) : Prop :=
  let k:=classIndexCount (m+ρ) (p+ρ-1)
  let q:=max (m+ρ) (p+ρ-1)+1
  let need:=d+p-1
  (columnRoster k q need).map (fastColIndex need)=List.range (columnRoster k q need).length
instance (d p m ρ : ℕ) : Decidable (indexOk d p m ρ) := by unfold indexOk; infer_instance
def selected (d p m ρ : ℕ) (I : List (Key×ℤ)) : List WeightedRow :=
  I.map fun iw => (iw.2,rowVal d p m ρ iw.1)
def check (d p m ρ : ℕ) (I : List (Key×ℤ)) : Bool :=
  let B:=packetBox d p m ρ
  let W:=selected d p m ρ I
  decide (0<classIndexCount (m+ρ) (p+ρ-1) ∧ indexOk d p m ρ) &&
    I.all (fun iw=>keyCheck d p m ρ iw.1) &&
    weightedCheck B.length W &&
    decide (weightedRhs W < (List.zipWith (fun c b=>min c 0*b) (weightedDense 0 B.length W) B).sum)
theorem keySat {d p m ρ : ℕ} (k : Key) (hk : keyCheck d p m ρ k=true)
    (hcl : 0<classIndexCount (m+ρ) (p+ρ-1)) (hIndex : indexOk d p m ρ)
    (f : ℕ→ℤ) (hf : ∀ r∈packetRows d p m ρ,sparseEval f r.1≤r.2) :
    sparseEval f (rowVal d p m ρ k).1≤(rowVal d p m ρ k).2 := by
  cases k with
  | direct i =>
    have hi : i<(packetSelectedFast d p m ρ []).1 := of_decide_eq_true hk
    have hks : ∀ j∈([i] : List ℕ),j<(packetSelectedFast d p m ρ [i]).1 := by
      intro j hj
      simp only [List.mem_singleton] at hj
      subst j
      rw [packetSelectedFastCountIndependent d p m ρ [i] []]
      exact hi
    have hh := packetSelectedDirectFromAll d p m ρ [i] hcl hks hIndex f hf
    simp only [rowVal]
    cases h : (packetSelectedDirect d p m ρ [i]).2 with
    | nil => simp [sparseEval]
    | cons r rs => exact hh r (by simp [h])
  | cycle lo h =>
    simp only [keyCheck] at hk
    by_cases hh : h<max (m+ρ) (p+ρ-1)+1
    · simp only [dite_eq_left hh,decide_eq_true_eq] at hk
      exact packetCycleCanonicalSat d p m ρ lo ⟨h,hh⟩ f hcl hk.1 hk.2 hIndex hf
    · simp [hh] at hk
  | eq pos neg =>
    exact packetEqDirectSat d p m ρ pos neg f hcl (of_decide_eq_true hk) hIndex hf
theorem selected_sat (d p m ρ : ℕ) (I : List (Key×ℤ)) (f : ℕ→ℤ)
    (hI : I.all (fun iw=>keyCheck d p m ρ iw.1)=true)
    (hcl : 0<classIndexCount (m+ρ) (p+ρ-1)) (hIndex : indexOk d p m ρ)
    (h : ∀ r∈packetRows d p m ρ,sparseEval f r.1≤r.2) :
    ∀ w∈selected d p m ρ I,sparseEval f w.2.1≤w.2.2 := by
  intro w hw
  obtain ⟨iw,hi,rfl⟩ := List.mem_map.mp hw
  exact keySat iw.1 (List.all_eq_true.mp hI iw hi) hcl hIndex f h
theorem numeric_no (d p m ρ : ℕ) (I : List (Key×ℤ))
    (hc : check d p m ρ I=true)
    (f : ℕ→ℤ) (hb : ∀ j,0≤f j ∧ f j≤((packetBox d p m ρ)[j]?).getD 0)
    (hr : ∀ r∈packetRows d p m ρ,sparseEval f r.1≤r.2) : False := by
  unfold check at hc
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  exact weightedDenseNoFeasibleZip _ _ _ f hc.1.2 rfl
    (selected_sat _ _ _ _ _ f hc.1.1.2 hc.1.1.1.1 hc.1.1.1.2 hr) (fun j=>hb j.val) hc.2
theorem actual_no {n d p m ρ : ℕ} (I : List (Key×ℤ)) (hc : check d p m ρ I=true)
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool) (hMax : 2≤m+ρ)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b, Relation.ReflTransGen (fun a b => edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card=d+p+ρ+m-2) (hm : d+p+ρ+m-2+2=n+m) (hmpos : 1≤m)
    (hD : ∑ x,indicator (isD x=true)=d) (hL : ∑ x,indicator (isD x=false)=p+ρ)
    (hdpos : 0<d)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  obtain ⟨f,hb,hr⟩ := packetAllFeasible A isD d p m ρ hMax hl hs hconn he hm hmpos hD hL hdpos hDeg hNeed
  exact numeric_no d p m ρ I hc f hb hr
#print axioms keySat
#print axioms selected_sat
#print axioms numeric_no
#print axioms actual_no
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem case0 : check 4 2 1 2 [(.direct 10,2),(.cycle 3 2,6),(.cycle 3 3,2),(.eq 2 false,6),(.eq 4 false,2),(.eq 7 false,1),(.eq 10 false,4),(.eq 11 false,6),(.eq 0 true,14),(.eq 1 true,6),(.eq 8 true,10)]=true := by decide +kernel
#print axioms case0
end ResidueFast
