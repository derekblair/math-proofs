import SlitCodeCoordinates
import Compose

namespace SlitModelTrace
open SignedSlitRows SlitRealizedProfile IntegerWitnessChecker

variable {M J : Type} [AddCommGroup M] [AddCommGroup J]
variable {T : M ≃+ M} {x a b : M}

structure Parameters (J : Type) where
  forward : J → J
  backward : J → J
  start : J
  left : J
  right : J

def step (Q : Parameters J) (v : Cell (Row J)) (label : Nat) : Cell (Row J) :=
  match label with
  | 1 =>
    let (s,r,p) := v
    if s then
      let u := p.first - (if r then 0 else 1)
      let w := p.second - (if r then 1 else 0)
      (!s,r,⟨u,w,Q.backward (p.carry - Q.start - u • Q.left - w • Q.right)⟩)
    else
      (!s,r,⟨p.first + (if r then 0 else 1),p.second + (if r then 1 else 0),
               Q.start + p.first • Q.left + p.second • Q.right + Q.forward p.carry⟩)
  | 2 => (!v.1,!v.2.1,v.2.2)
  | _ => (!v.1,v.2.1,v.2.2)

def init (origin : Nat) : Cell (Row J) := (false,origin==1,⟨0,0,0⟩)

def model (Q : Parameters J) (P : NineDag.Profile) (i : Nat) : Cell (Row J) :=
  (P.word.take i).foldl (step Q) (init P.origin)

structure Matches (R : Restricted T x a b J) (Q : Parameters J) : Prop where
  start : R.start = Q.start
  left : R.left = Q.left
  right : R.right = Q.right
  forward : ∀ z, R.e z = Q.forward z
  backward : ∀ z, R.e.symm z = Q.backward z

theorem realizedStep (Q : Parameters J) (R : Restricted T x a b J)
    (h : Matches R Q) : R.smallStep = step Q := by
  funext v label
  rcases v with ⟨s,r,p⟩
  cases label with
  | zero => rfl
  | succ label =>
    cases label with
    | succ label => cases label <;> rfl
    | zero =>
      cases s <;> simp [Restricted.smallStep, Restricted.smallFwd, Restricted.smallRev,
        step, h.start, h.left, h.right, h.forward, h.backward]

theorem realizedTrace (Q : Parameters J) (R : Restricted T x a b J) (h : Matches R Q)
    (P : NineDag.Profile) (i : Nat) :
    trace R P.word (init P.origin) i = model Q P i := by
  unfold trace model
  rw [realizedStep Q R h]

def modelLegal (Q : Parameters J) (P : NineDag.Profile) : Bool :=
  (List.range P.word.length).all fun i =>
    let v := model Q P i
    let l := P.word.getD i 3
    l ≤ 2 && (l != 2 || v.1 == v.2.1)

def checked (Q : Parameters J) (encode : Row J → NineDag.Row)
    (P : NineDag.Profile) (returnRow : NineDag.Row) : Bool :=
  P.preRows == ((List.range P.word.length).map (fun i => encode (model Q P i).2.2)) &&
  modelLegal Q P &&
  site (model Q P P.word.length) == site (init (J := J) P.origin) &&
  encode (model Q P P.word.length).2.2 == returnRow

theorem getD_of_lt {α : Type} (p : List α) (i : Nat) (d : α) (h : i < p.length) :
    p.getD i d = p[i] := by simp [List.getD,List.getElem?_eq_getElem h]

theorem modelLegal_sound (Q : Parameters J) (P : NineDag.Profile)
    (h : modelLegal Q P = true) (i : Nat) (hi : i < P.word.length) :
    legal (model Q P i).1 (model Q P i).2.1 P.word[i] := by
  have H := (List.all_eq_true.mp h) i (List.mem_range.mpr hi)
  simp only [getD_of_lt P.word i 3 hi,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne,beq_iff_eq] at H
  exact ⟨H.1, fun e => H.2.elim (fun f => (f e).elim) id⟩

theorem modelPrefix (Q : Parameters J) (encode : Row J → NineDag.Row)
    (P : NineDag.Profile)
    (C : P.preRows = (List.range P.word.length).map (fun i => encode (model Q P i).2.2))
    (i : Nat) (hi : i < P.word.length) (hp : P.preRows.length = P.word.length) :
    P.preRows[i]'(by rwa [hp]) = encode (model Q P i).2.2 := by
  have H := congrArg (fun l : List NineDag.Row => l.getD i []) C
  change P.preRows.getD i [] = ((List.range P.word.length).map
    (fun j => encode (model Q P j).2.2)).getD i [] at H
  rw [getD_of_lt _ _ _ (by rwa [hp]),getD_of_lt _ _ _ (by simpa using hi),
    List.getElem_map,List.getElem_range] at H
  exact H

/-- Exact finite signed recurrence and data checks discharge all geometric
    premises of the general witness-carrying DAG realization. -/
theorem realizes {n : Nat}
    (Q : Parameters J) (encode : Row J → NineDag.Row) (Ev : (Fin n → Int) →+ M)
    (R : Restricted T x a b J) (h : Matches R Q)
    (width : ∀ r, (encode r).length = n)
    (encodeSpec : ∀ r, Ev (vec n (encode r)) = relationEval a b (embedRow R.inc r))
    (P : NineDag.Profile) (w : Witness) (C : checked Q encode P w.target = true)
    (k : Nat) (hLen : P.word.length = 2^(k+2)) :
    Nonempty (NineAdapter.Realization Ev (adjacency T a b) (holds R.inc a b) P w) := by
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at C
  obtain ⟨⟨⟨hRows,hLegal⟩,hEnd⟩,hReturn⟩ := C
  have hp : P.preRows.length = P.word.length := by simp [hRows]
  have hSite : site (trace R P.word (init P.origin) P.word.length) =
      site (trace R P.word (init P.origin) 0) := by
    rw [realizedTrace Q R h, realizedTrace Q R h, hEnd]
    rfl
  have pLegal (i : Nat) (hi : i < P.word.length) :
      legal (trace R P.word (init P.origin) i).1 (trace R P.word (init P.origin) i).2.1
        P.word[i] := by
    rw [realizedTrace Q R h]
    exact modelLegal_sound Q P hLegal i hi
  let p := realProfile R P.word (init P.origin) k hLen pLegal hSite
  have hInit : site (init (J := J) P.origin) = (false,P.origin==1) := rfl
  refine ⟨⟨p, (SlitDagReadout.prefixes_length P P.word rfl hp).trans hLen, ?_, ?_, ?_⟩⟩
  · intro hAnn
    change holds R.inc a b (difference
      (trace R P.word (init P.origin) P.word.length).2.2 (trace R P.word (init P.origin) 0).2.2)
    rw [realizedTrace Q R h, realizedTrace Q R h]
    have hz : (model Q P 0).2.2 = (⟨0,0,0⟩ : Row J) := rfl
    have z := hAnn
    change Ev (vec n w.target) = 0 at z
    rw [← hReturn,encodeSpec] at z
    simpa [holds,difference,hz] using z
  · intro i hi
    have hi' : i < P.word.length := by rwa [SlitDagReadout.prefixes_length P P.word rfl hp] at hi
    exact SlitDagReadout.prefixes_site R P (init P.origin) hInit hp i hi'
  · intro i j hi hj H
    have hi' : i < P.word.length := by rwa [SlitDagReadout.prefixes_length P P.word rfl hp] at hi
    have hj' : j < P.word.length := by rwa [SlitDagReadout.prefixes_length P P.word rfl hp] at hj
    have Ri := modelPrefix Q encode P hRows i hi' hp
    have Rj := modelPrefix Q encode P hRows j hj' hp
    change Ev (vec n (NineDag.canon (NineDag.rowDiff _ _))) = 0
    simp only [SlitDagReadout.prefixes_row P hp i hi', SlitDagReadout.prefixes_row P hp j hj']
    apply SlitDagReadout.canon_eval_zero
    · rw [Ri,width]
    · rw [Rj,width]
    · apply SlitDagReadout.prefix_eval_eq Ev R P.word (init P.origin) i j
      · rw [Ri,realizedTrace Q R h,encodeSpec]
      · rw [Rj,realizedTrace Q R h,encodeSpec]
      · exact H

#print axioms realizes
end SlitModelTrace
