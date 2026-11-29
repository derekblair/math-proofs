import ActualSlitImage
import SlitCodeCoordinates
import Chart002
import SampleSites

namespace SlitChart002
open SignedSlitRows SlitRealizedProfile IntegerWitnessChecker

abbrev Grid := ZMod 3 × ZMod 3
def swap (v : Grid) : Grid := (v.2,v.1)
def left : Grid := (0,1)
def right : Grid := (2,2)

def step (v : Cell (Row Grid)) (label : Nat) : Cell (Row Grid) :=
  match label with
  | 1 =>
    let (s,r,p) := v
    if s then
      let u := p.first - (if r then 0 else 1)
      let w := p.second - (if r then 1 else 0)
      (!s,r,⟨u,w,swap (p.carry - 0 - u • left - w • right)⟩)
    else
      (!s,r,⟨p.first + (if r then 0 else 1),p.second + (if r then 1 else 0),
               0 + p.first • left + p.second • right + swap p.carry⟩)
  | 2 => (!v.1,!v.2.1,v.2.2)
  | _ => (!v.1,v.2.1,v.2.2)

def init : Cell (Row Grid) := (false,false,⟨0,0,0⟩)
def model (w : List Nat) (i : Nat) : Cell (Row Grid) := (w.take i).foldl step init

variable {M : Type} [AddCommGroup M] {T : M ≃+ M} {x a b : M}

theorem actual_step (R : Restricted T x a b Grid)
    (hx : R.start = 0) (ha : R.left = left) (hb : R.right = right)
    (hE : ∀ v, R.e v = swap v) : R.smallStep = step := by
  have hInv (v : Grid) : R.e.symm v = swap v := by
    apply R.e.injective
    rw [R.e.apply_symm_apply,hE]
    rfl
  funext v label
  rcases v with ⟨s,r,p⟩
  cases label with
  | zero => rfl
  | succ label =>
    cases label with
    | succ label => cases label <;> rfl
    | zero =>
      cases s <;> simp [Restricted.smallStep, Restricted.smallFwd,
        Restricted.smallRev, step, hx, ha, hb, hE, hInv]

theorem actual_trace (R : Restricted T x a b Grid)
    (hx : R.start = 0) (ha : R.left = left) (hb : R.right = right)
    (hE : ∀ v, R.e v = swap v) (w : List Nat) (i : Nat) :
    trace R w init i = model w i := by
  unfold trace model
  rw [actual_step R hx ha hb hE]

def forks : List NineDag.Profile :=
  (NineDag.data002.toList.filterMap NineDag.Node.profile)

def encode (v : Cell (Row Grid)) : NineDag.Row :=
  [v.2.2.first,v.2.2.second,Int.ofNat v.2.2.carry.1.val,Int.ofNat v.2.2.carry.2.val]

def legality (P : NineDag.Profile) : Bool :=
  (List.range P.word.length).all fun i =>
    let v := model P.word i
    let l := P.word.getD i 3
    l ≤ 2 && (l != 2 || v.1 == v.2.1)

def modelCheck (P : NineDag.Profile) : Bool :=
  P.origin == 0 && P.preRows == ((List.range P.word.length).map (fun i => encode (model P.word i))) &&
  legality P && SlitRealizedProfile.site (model P.word P.word.length) == (false,false)

set_option maxHeartbeats 0 in
theorem both_model_checks : forks.all modelCheck = true := by decide


def evaluator (R : Restricted T x a b Grid) : (Fin 4 → Int) →+ M :=
  SlitCodeCoordinates.linear4 a b (R.inc (1,0)) (R.inc (0,1))

theorem encoded_eval (R : Restricted T x a b Grid) (v : Cell (Row Grid)) :
    evaluator R (vec 4 (encode v)) = relationEval a b (embedRow R.inc v.2.2) := by
  apply SlitCodeCoordinates.linear4_readout
  all_goals simp

theorem checkFields (P : NineDag.Profile) (h : modelCheck P = true) :
    P.origin = 0 ∧ P.preRows = (List.range P.word.length).map (fun i => encode (model P.word i))
      ∧ legality P = true ∧ site (model P.word P.word.length) = (false,false) := by
  simp only [modelCheck,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem getD_of_lt {α : Type} (p : List α) (i : Nat) (d : α) (h : i < p.length) :
    p.getD i d = p[i] := by simp [List.getD,List.getElem?_eq_getElem h]

theorem modelLegal (P : NineDag.Profile) (h : legality P = true) (i : Nat)
    (hi : i < P.word.length) :
    legal (model P.word i).1 (model P.word i).2.1 P.word[i] := by
  have hi' : i ∈ List.range P.word.length := List.mem_range.mpr hi
  have H := (List.all_eq_true.mp h) i hi'
  simp only [getD_of_lt P.word i 3 hi,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne,beq_iff_eq] at H
  exact ⟨H.1, fun e => H.2.elim (fun f => (f e).elim) id⟩

theorem modelPrefix (P : NineDag.Profile) (C : modelCheck P = true) (i : Nat) (hi : i < P.word.length)
    (hp : P.preRows.length = P.word.length) :
    P.preRows[i]'(by rwa [hp]) = encode (model P.word i) := by
  have H := congrArg (fun l : List NineDag.Row => l.getD i []) (checkFields P C).2.1
  change P.preRows.getD i [] = ((List.range P.word.length).map (fun j => encode (model P.word j))).getD i [] at H
  rw [getD_of_lt _ _ _ (by rwa [hp]),getD_of_lt _ _ _ (by simpa using hi),
    List.getElem_map,List.getElem_range] at H
  exact H

theorem realization (R : Restricted T x a b Grid)
    (hx : R.start = 0) (ha : R.left = left) (hb : R.right = right)
    (hE : ∀ v, R.e v = swap v)
    (P : NineDag.Profile) (w : Witness) (C : modelCheck P = true) (k : Nat)
    (hLen : P.word.length = 2^(k+2)) (hReturn : w.target = encode (model P.word P.word.length)) :
    Nonempty (NineAdapter.Realization (evaluator R) (adjacency T a b) (holds R.inc a b) P w) := by
  obtain ⟨hOrigin,hRows,hLegal,hEnd⟩ := checkFields P C
  have hp : P.preRows.length = P.word.length := by simp [hRows]
  have hSite : site (trace R P.word init P.word.length) = site (trace R P.word init 0) := by
    rw [actual_trace R hx ha hb hE, actual_trace R hx ha hb hE, hEnd]
    rfl
  have pLegal (i : Nat) (hi : i < P.word.length) :
      legal (trace R P.word init i).1 (trace R P.word init i).2.1 P.word[i] := by
    rw [actual_trace R hx ha hb hE]
    exact modelLegal P hLegal i hi
  let p := realProfile R P.word init k hLen pLegal hSite
  have hInit : site init = (false,P.origin == 1) := by simp [site,init,hOrigin]
  refine ⟨⟨p, (SlitDagReadout.prefixes_length P P.word rfl hp).trans hLen, ?_, ?_, ?_⟩⟩
  · intro hAnn
    change holds R.inc a b (difference (trace R P.word init P.word.length).2.2
      (trace R P.word init 0).2.2)
    rw [actual_trace R hx ha hb hE, actual_trace R hx ha hb hE]
    have hz : (model P.word 0).2.2 = (⟨0,0,0⟩ : Row Grid) := rfl
    have z := hAnn
    change evaluator R (vec 4 w.target) = 0 at z
    rw [hReturn,encoded_eval] at z
    simpa [holds,difference,hz] using z
  · intro i hi
    have hi' : i < P.word.length := by rwa [SlitDagReadout.prefixes_length P P.word rfl hp] at hi
    exact SlitDagReadout.prefixes_site R P init hInit hp i hi'
  · intro i j hi hj H
    have hi' : i < P.word.length := by rwa [SlitDagReadout.prefixes_length P P.word rfl hp] at hi
    have hj' : j < P.word.length := by rwa [SlitDagReadout.prefixes_length P P.word rfl hp] at hj
    have Ri := modelPrefix P C i hi' hp
    have Rj := modelPrefix P C j hj' hp
    change evaluator R (vec 4 (NineDag.canon (NineDag.rowDiff _ _))) = 0
    simp only [SlitDagReadout.prefixes_row P hp i hi', SlitDagReadout.prefixes_row P hp j hj']
    apply SlitDagReadout.canon_eval_zero
    · simp [Ri, encode]
    · simp [Rj, encode]
    · apply SlitDagReadout.prefix_eval_eq (evaluator R) R P.word init i j
      · rw [Ri,actual_trace R hx ha hb hE,encoded_eval]
      · rw [Rj,actual_trace R hx ha hb hE,encoded_eval]
      · exact H

theorem forward_fork (R : Restricted T x a b Grid)
    (hx : R.start = 0) (ha : R.left = left) (hb : R.right = right)
    (hE : ∀ v, R.e v = swap v) :
    Nonempty (NineAdapter.Realization (evaluator R) (adjacency T a b) (holds R.inc a b)
      NineAdapter.P0 NineAdapter.W0) :=
  realization R hx ha hb hE _ _ (by decide) 2 (by decide) (by decide)

theorem reverse_fork (R : Restricted T x a b Grid)
    (hx : R.start = 0) (ha : R.left = left) (hb : R.right = right)
    (hE : ∀ v, R.e v = swap v) :
    Nonempty (NineAdapter.Realization (evaluator R) (adjacency T a b) (holds R.inc a b)
      NineAdapter.P15 NineAdapter.W15) :=
  realization R hx ha hb hE _ _ (by decide) 1 (by decide) (by decide)

#print axioms actual_trace
#print axioms both_model_checks
#print axioms forward_fork
#print axioms reverse_fork
end SlitChart002
