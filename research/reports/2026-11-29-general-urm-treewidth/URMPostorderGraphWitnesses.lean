import URMPostorderGraphProfiles

/-!
Recover actual choices from the local rival entries. Two glued
witnesses must not demand different bits on the same record. The
disjointness hypothesis comes from the simple packet promise.
-/
set_option autoImplicit false
namespace URMBitRun.Graph.Profiles
open Degree Rival
open Simple (records)
variable {p w t : Nat} {d : Script.Code p w t} {g h : Choice p w}

private theorem conjTrue {x y : Bool} : (x && y) = true ↔ x = true ∧ y = true := by
  rw [Bool.and_eq_true]

def Fresh (d : Script.Code p w t) := ((records d).map Simple.key).Nodup

theorem glue {xs ys : List (Row p w)} (nd : ((xs ++ ys).map Simple.key).Nodup)
    (g h : Choice p w) : ∃ k : Choice p w, (∀ e ∈ xs, k e = g e) ∧ ∀ e ∈ ys, k e = h e := by
  rw [List.map_append,List.nodup_append] at nd
  refine ⟨fun e => if e ∈ xs then g e else h e,fun e m => ite_eq_left m,?_⟩
  intro e m
  exact ite_eq_right (fun a => nd.2.2 _ (List.mem_map.mpr ⟨e,a,rfl⟩)
    _ (List.mem_map.mpr ⟨e,m,rfl⟩) rfl)

theorem local_eq (f : Choice p w) (eq : ∀ e ∈ records d, g e = h e) :
    run g d = run h d ∧ raw g d = raw h d ∧
    same f g d = same f h d ∧ agree f g d = agree f h d := by
  induction d with
  | leaf => exact ⟨rfl,rfl,rfl,rfl⟩
  | add _ _ _ ih => exact ih eq
  | drop x i d ih =>
    obtain ⟨a,b,c,u⟩ := ih eq
    simp only [run,raw,same,agree,a,b,c,u,and_self]
  | edge e i j d ih =>
    rw [records,List.forall_mem_append] at eq
    obtain ⟨a,b,c,u⟩ := ih eq.1
    have bit := eq.2 e List.mem_cons_self
    simp only [run,raw,same,agree,a,b,c,u,bit,and_self]
  | join l r il ir =>
    rw [records,List.forall_mem_append] at eq
    obtain ⟨a,b,c,u⟩ := il eq.1
    obtain ⟨a',b',c',u'⟩ := ir eq.2
    simp only [run,raw,same,agree,a,b,c,u,a',b',c',u',and_self]

def witness (f g : Choice p w) (d : Script.Code p w t) : Entry t :=
  ((run g d).load,agree f g d)

theorem sound (f : Choice p w) (nd : Fresh d) (x : Entry t) (m : x ∈ raw f d) :
    ∃ g, same f g d = true ∧ witness f g d = x := by
  induction d generalizing x with
  | leaf =>
    rw [raw,List.mem_singleton] at m
    exact ⟨f,rfl,m.symm⟩
  | add _ _ _ ih => exact ih nd _ m
  | drop a i d ih =>
    rw [raw,trim,List.mem_map] at m
    obtain ⟨y,my,rfl⟩ := m
    rw [List.mem_filter,normal_iff,decide_eq_true_eq] at my
    obtain ⟨g,pass,rfl⟩ := ih nd y my.1.2
    exact ⟨g,conjTrue.mpr ⟨pass,decide_eq_true my.2⟩,rfl⟩
  | edge e i j d ih =>
    rw [raw,alternatives,List.mem_flatMap] at m
    obtain ⟨y,my,m⟩ := m
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    rw [Fresh,records] at nd
    have sub := nd
    rw [List.map_append,List.nodup_append] at sub
    obtain ⟨g,pass,rfl⟩ := ih sub.1 y ((normal_iff _ _).mp my).2
    obtain ⟨k,l,r⟩ := glue nd g (fun _ => b)
    obtain ⟨a,_,c,u⟩ := local_eq f l
    have bit : k e = b := r e List.mem_cons_self
    refine ⟨k,c.trans pass,?_⟩
    simp only [witness,run,agree,a,u,bit]
    rfl
  | join l r il ir =>
    rw [raw,product,List.mem_flatMap] at m
    obtain ⟨y,my,m⟩ := m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rw [Fresh,records] at nd
    have sub := nd
    rw [List.map_append,List.nodup_append] at sub
    obtain ⟨g,a,rfl⟩ := il sub.1 y ((normal_iff _ _).mp my).2
    obtain ⟨h,b,rfl⟩ := ir sub.2.1 z ((normal_iff _ _).mp mz).2
    obtain ⟨k,el,er⟩ := glue nd g h
    obtain ⟨al,_,cl,ul⟩ := local_eq f el
    obtain ⟨ar,_,cr,ur⟩ := local_eq f er
    refine ⟨k,conjTrue.mpr ⟨cl.trans a,cr.trans b⟩,?_⟩
    simp only [witness,run,agree,al,ar,ul,ur]
    rfl

theorem bit (f : Choice p w) (ok : (run f d).ok = true) (i : Fin (t+1)) :
    (run f d).load i ≤ 1 := by
  induction d with
  | leaf => exact Nat.zero_le _
  | add _ _ _ ih => exact ih ok
  | drop x j d ih =>
    change (if j = i then 0 else (run f d).load i) ≤ 1
    split
    · exact Nat.zero_le _
    exact ih ok
  | edge | join =>
    exact of_decide_eq_true (List.all_eq_true.mp (conjTrue.mp ok).2 i (List.mem_finRange _))

/-- For a matching candidate, no bounded rival that has passed the
drop tests can have overflowed at an earlier stage. -/
theorem complete (f g : Choice p w) (ok : (run f d).ok = true) (pass : same f g d = true)
    (le : ∀ i, (run g d).load i ≤ 1) : witness f g d ∈ normal (raw f d) := by
  induction d with
  | leaf => exact (normal_iff _ _).mpr ⟨le,List.mem_cons_self⟩
  | add _ _ _ ih => exact ih ok pass le
  | drop x i d ih =>
    rw [same,Bool.and_eq_true,decide_eq_true_eq] at pass
    have old (k : Fin (t+1)) : (run g d).load k ≤ 1 := by
      by_cases e : i = k
      · subst k
        rw [← pass.2]
        exact bit f (d := d) ok i
      simpa only [run,forget,e,ite_false] using le k
    apply (normal_iff _ _).mpr
    exact ⟨le,List.mem_map.mpr ⟨_,List.mem_filter.mpr
      ⟨ih ok pass.1 old,decide_eq_true pass.2⟩,rfl⟩⟩
  | edge e i j d ih =>
    have old (k : Fin (t+1)) : (run g d).load k ≤ 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (le k)
    have yes := (conjTrue.mp (conjTrue.mp ok).1).1
    have m : g e ∈ [false,true] := by cases g e <;> simp
    exact (normal_iff _ _).mpr ⟨le,List.mem_flatMap.mpr
      ⟨_,ih yes pass old,List.mem_map.mpr ⟨_,m,rfl⟩⟩⟩
  | join l r il ir =>
    have a := conjTrue.mp (conjTrue.mp ok).1
    have b := conjTrue.mp pass
    have left := il a.1 b.1 (fun k => Nat.le_trans (Nat.le_add_right _ _) (le k))
    have right := ir a.2 b.2 (fun k => Nat.le_trans (Nat.le_add_left _ _) (le k))
    exact (normal_iff _ _).mpr ⟨le,List.mem_flatMap.mpr
      ⟨_,left,List.mem_map.mpr ⟨_,right,rfl⟩⟩⟩

end URMBitRun.Graph.Profiles

#print axioms URMBitRun.Graph.Profiles.glue
#print axioms URMBitRun.Graph.Profiles.local_eq
#print axioms URMBitRun.Graph.Profiles.sound
#print axioms URMBitRun.Graph.Profiles.bit
#print axioms URMBitRun.Graph.Profiles.complete
