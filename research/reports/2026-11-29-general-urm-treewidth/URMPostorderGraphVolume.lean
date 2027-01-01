import URMPostorderGraphGroups

/-!
Bound the actual successful file independently of the planner's
scratch reserve. Each split consumes at least one interior name.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Volume
open URMSeparator
open URMSeparator.Build
variable {p w : Nat}

private theorem grow_count (adj : Adj) (k fuel : Nat) (X I : List Nat)
    (hu : (X++I).Nodup) (bound : X.length ≤ 3*k) (t : Bags)
    (ok : (grow adj k fuel X I).2 = some t) : Claim.count t ≤ 2*I.length+1 := by
  induction fuel generalizing X I t with
  | zero =>
    cases ok
    simp [Claim.count]
  | succ fuel ih =>
    let U := X++I
    let W := U.take (3*k+1)
    let R := U.drop (3*k+1)
    rw [grow] at ok
    dsimp only at ok
    split at ok
    · cases ok; simp [Claim.count]
    rename_i large
    have short : R.length < I.length := by
      unfold R U
      rw [List.length_append] at large
      rw [List.length_drop,List.length_append]; omega
    split at ok
    · contradiction
    rename_i D f e
    have v := TerminalSearch.found hu (show W ⊆ U from List.take_subset _ _)
      (show TerminalSearch.search adj U W k = some (D,f) from e)
    have sm := consume D R f (hu.sublist (List.drop_sublist _ _))
    let side := fun b => grow adj k fuel (border D f b W) (slice D f b R)
    have sub (b : Bool) (d : Bags) (h : (side b).2 = some d) :
        Claim.count d ≤ 2*(slice D f b R).length+1 := by
      obtain ⟨nd,_,l⟩ := child hu v b
      have eq : border D f b W ++ slice D f b R = border D f b U := by
        rw [border_append]; unfold W R; rw [List.take_append_drop]
      rw [← eq] at nd
      exact ih _ _ nd l _ h
    change (merge _ _ (side true) (side false)).2 = some t at ok
    simp only [merge] at ok
    cases a : (side true).2 with
    | none => rw [a] at ok; contradiction
    | some l =>
      rw [a] at ok
      cases b : (side false).2 with
      | none => rw [b] at ok; contradiction
      | some r =>
        rw [b] at ok
        cases ok
        have left := sub true _ a
        have right := sub false _ b
        rw [Claim.count]
        omega

theorem visits (adj : Adj) (u : List Nat) (nd : u.Nodup) (n k : Nat) :
    Claim.count (scan adj u n k).2.2 ≤ 2*u.length+1 := by
  induction n generalizing k with
  | zero => simp [scan,Claim.count]
  | succ n ih =>
    rw [scan]
    dsimp only
    split
    · rename_i d e
      exact grow_count adj k u.length [] u nd (Nat.zero_le _) d e
    · exact ih _

def size (p b : Nat) := b+b*p+1

theorem length {d : Bags} {s t : Frame.Stack} (h : Traversal.Written p d s t)
    {b : Nat} (ok : d.Good b) : t.length ≤ s.length+Claim.count d*size p b := by
  have one (u : List (BitVec p)) (le : (Reply.ids u).length ≤ b) :
      (Frame.item u).size+1 ≤ size p b := by
    rw [Reply.ids,List.length_map] at le
    have := Nat.mul_le_mul_right p le
    simp only [Frame.Item.size,Frame.item,Dict.length_file,size]; omega
  induction h with
  | leaf u s =>
    have := one u ok.1
    rw [Frame.length,Claim.count,Claim.count,Nat.add_zero,Nat.add_zero,Nat.one_mul]; omega
  | fork u j _ _ il ir =>
    have a := il ok.2.1
    have c := ir ok.2.2.1
    have := one u ok.1
    rw [Frame.length] at a
    rw [Claim.count,Nat.add_mul,Nat.add_mul,Nat.one_mul]; omega

def cap (p d j : Nat) := (2*d+1)*size p (4*j+1)

theorem boundFile (es : List (Row p w)) {o : Frame.Stack}
    (h : Traversal.Written p (Owners.bags es) [] o) :
    let u := labels names es
    let j := (search (graph names es) u).2.1
    o.length ≤ cap p u.length j := by
  intro u j
  obtain ⟨_,w⟩ := (treewidth_spec names es).1
  obtain ⟨_,_,_,good⟩ := bound (Shape.distinct_nodup _) w.binary
  have a := length h good.tree.good
  rw [List.length_nil,Nat.zero_add] at a
  exact Nat.le_trans a (Nat.mul_le_mul_right _
    (visits (graph names es) u (Shape.distinct_nodup _) u.length 1))

end URMBitRun.Graph.Volume

#print axioms URMBitRun.Graph.Volume.visits
#print axioms URMBitRun.Graph.Volume.length
#print axioms URMBitRun.Graph.Volume.boundFile
