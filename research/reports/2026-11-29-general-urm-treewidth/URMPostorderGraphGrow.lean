import URMPostorderGraphDescent

/-!
Single-guess correctness with physical child lists, a waiting stack,
scratch reclamation, failure propagation and a reversed bag stream.
The proof uses interior size as fuel. The machine never reads it.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Descent
open URMSeparator
open Agenda Traversal
open Reply (ids)
open Frame (item)
variable {p w d k fuel : Nat} {X I : List (BitVec p)}

def Goal (es : List (Row p w)) (d k fuel : Nat) (X I : List (BitVec p)) :=
  ∀ m, Trip p (room p es.length d k) (unitTime p es.length d k)
    (context es k) m (item (X++I)) (2*I.length+1)
    (Build.grow (Build.graph names es) k fuel (ids X) (ids I)).2

private theorem small (es : List (Row p w)) (nd : (ids (X++I)).Nodup)
    (size : (X++I).length ≤ d) (h : (X++I).length ≤ 3*k+1) :
    Goal es d k fuel X I := by
  have e : Build.grow (Build.graph names es) k fuel (ids X) (ids I) =
      Build.leaf (ids (X++I)) := by
    have eq : ids X ++ ids I = ids (X++I) := List.map_append.symm
    have le : (ids (X++I)).length ≤ 3*k+1 := by simpa [ids] using h
    cases fuel <;> simp only [Build.grow,eq,ite_eq_left le]
  intro m
  obtain ⟨o,run,space,ok⟩ := enter es k m nd size
  rw [Expand.Correct,ite_eq_left h] at ok
  subst o
  rw [e]
  exact Traversal.leaf run space (by omega)

private theorem child {D : List Nat} {f : Nat → Bool} {u : List Nat} {adj : Adj}
    (nd : u.Nodup) (v : TerminalSearch.Valid adj u (u.take (3*k+1)) k D f)
    (b : Bool) (l : ids X = Build.border D f b (u.take (3*k+1)))
    (r : ids I = Build.slice D f b (u.drop (3*k+1))) :
    (ids (X++I)).Nodup ∧ X.length ≤ 3*k ∧ (X++I).length ≤ u.length := by
  obtain ⟨valid,sub,sz⟩ := Build.child nd v b
  have eq : ids (X++I) = Build.border D f b u := by
    rw [show ids (X++I) = ids X ++ ids I from List.map_append,l,r,
      Build.border_append,List.take_append_drop]
  rw [← l,ids,List.length_map] at sz
  have count := valid.length_le_of_subset sub
  rw [← eq,ids,List.length_map] at count
  exact ⟨eq.symm ▸ valid,sz,count⟩

set_option maxHeartbeats 1200000 in
theorem grow (es : List (Row p w)) (nd : (ids (X++I)).Nodup)
    (size : (X++I).length ≤ d) (border : X.length ≤ 3*k) (suff : I.length ≤ fuel) :
    Goal es d k fuel X I := by
  induction fuel generalizing X I with
  | zero => exact small es nd size (by rw [List.length_append]; omega)
  | succ fuel ih =>
    by_cases h : (X++I).length ≤ 3*k+1
    · exact small es nd size h
    let U := X++I
    let u := ids U
    let q := 3*k+1
    let W := u.take q
    let R := u.drop q
    let adj := Build.graph names es
    have len : u.length = (X++I).length := List.length_map _
    have big : ¬ u.length ≤ q := by unfold q; omega
    have short : R.length < I.length := by
      rw [List.length_append] at h len
      rw [List.length_drop]
      unfold q; omega
    intro m
    obtain ⟨o,pre,space,ok⟩ := enter es k m nd size
    rw [Expand.Correct,ite_eq_right h] at ok
    rw [Build.grow]
    dsimp only
    rw [show ids X ++ ids I = u from List.map_append.symm,ite_eq_right big]
    cases e : (TerminalSearch.run adj u W k).2 with
    | none =>
      rw [show (Expand.answer es U k).2 = none from e] at ok
      change o = .failed at ok
      subst o
      exact Traversal.failure pre (by omega)
    | some pair =>
      obtain ⟨D,f⟩ := pair
      rw [show (Expand.answer es U k).2 = some (D,f) from e] at ok
      obtain ⟨a,eq,rfl⟩ := ok
      have v := TerminalSearch.found nd (List.take_subset q u)
        (show TerminalSearch.search adj u W k = some (D,f) from e)
      obtain ⟨bag,lb,li,rb,ri⟩ := First.Fork.mk.inj eq
      have count := Build.consume D R f (nd.sublist (List.drop_sublist q u))
      have total : a.li.length+a.ri.length < I.length := by
        have c : (ids a.li).length+(ids a.ri).length ≤ R.length := by rw [li,ri]; exact count
        rw [ids,ids,List.length_map,List.length_map] at c
        omega
      obtain ⟨ln,ls,ld⟩ := child nd v true lb li
      obtain ⟨rn,rs,rd⟩ := child nd v false rb ri
      have cap : (ids (X++I)).length ≤ d := Nat.le_trans (Nat.le_of_eq len) size
      have left := ih ln (Nat.le_trans ld cap) ls (by omega)
      have right := ih rn (Nat.le_trans rd cap) rs (by omega)
      have sp : (item a.bag).size+(item (a.rb++a.ri)).size+2 ≤ room p es.length d k := by
        simpa only [Enough,Children.Jobs.bank,Children.file,Frame.take,List.append_nil,item] using space
      dsimp only
      rw [← bag,← lb,← li,← rb,← ri]
      exact Traversal.fork a _ _ _ pre sp (by omega) left right

def fresh : Memory := ⟨[],[],false⟩
def time (p m d k : Nat) := (2*d+1)*unitTime p m d k
def space (p m d k : Nat) := k+p+m+2*(m*p)+3+(2*d+1)*room p m d k

/-- No external fuel or stack contents. The guess is accepted exactly
when Build.grow returns a tree. Every prefix, including during recovery
and during a right-child reload, fits the stated allowance. -/
theorem pass (es : List (Row p w)) (U : List (BitVec p)) (nd : (ids U).Nodup) (k : Nat) :
    let c := context es k
    let s := start c fresh (item U)
    let answer := (Build.grow (Build.graph names es) k U.length [] (ids U)).2
    ∃ n y, n ≤ time p es.length U.length k ∧ Run step s n (.back c y) ∧
      step (.back c y) = none ∧ y.wait = [] ∧ y.bad = answer.isNone ∧
      (∀ t, answer = some t → Written p t [] y.out) ∧
      ∀ i z, Run step s i z → i ≤ n ∧ Fits (space p es.length U.length k) z := by
  intro c s answer
  have run := grow (X := []) (I := U) (d := U.length) (k := k) (fuel := U.length)
    es nd (Nat.le_refl _) (Nat.zero_le _) (Nat.le_refl _)
  obtain ⟨n,y,l,sz,⟨back,bad,written⟩,r⟩ := run fresh
  have stop : step (.back c y) = none := by rw [step,back]; rfl
  refine ⟨n,y,l,r.run,stop,back,?_,written,?_⟩
  · exact bad
  · intro i z a
    have le := (r.run.split stop a).1
    have fits := r.prefixBound (by rw [Fits]; omega) a le
    refine ⟨le,more ?_ _ fits⟩
    simp only [context,Context.size,Weave.endpoints,Query.tape_length,fresh,
      Memory.size,List.length_nil,space]
    omega

end URMBitRun.Graph.Descent

#print axioms URMBitRun.Graph.Descent.grow
#print axioms URMBitRun.Graph.Descent.pass
