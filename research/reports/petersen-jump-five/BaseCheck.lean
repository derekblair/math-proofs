import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Nat.Bitwise
import Lean.Elab.Tactic.Omega

namespace PetersenFiveBase

structure Witness where
  spread : Nat
  firstLayer : Nat
  lastLayer : Nat
  bits : String

def nbr (n : Nat) (a : Array Nat) (u : Nat) : List Nat :=
  let j := u/2
  let h := if u%2=0 then 1 else 5
  let p := (j+n-h)%n
  let q := (j+h)%n
  (if a[p]!.testBit (u%2) then [2*p+u%2] else []) ++
  (if a[j]!.testBit (u%2) then [2*q+u%2] else []) ++
  (if a[j]!.testBit 2 then [if u%2=0 then u+1 else u-1] else [])

def walk (n : Nat) (a : Array Nat) (goal : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, u, seen => decide (u=goal) && !(seen.testBit u)
  | f+1, prev, u, seen =>
    if u≥2*n || seen.testBit u then false
    else match (nbr n a u).filter (· != prev) with
    | [v] => walk n a goal f u v (seen ||| 2^u)
    | _ => false

def valid (n : Nat) (w : Witness) : Bool :=
  let raw := w.bits.toList.map Char.toNat
  decide (raw.length=n) &&
    raw.all (fun x => decide (48≤x ∧ x≤55)) &&
    walk n (raw.map (·-48)).toArray (2*w.spread+w.lastLayer) (2*n-1) (2*n) w.firstLayer 0

def wanted (n : Nat) : List (Nat×Nat×Nat) :=
  (List.range (n/2+1)).flatMap fun s =>
    ([(0,1),(0,0),(1,1)] : List (Nat×Nat)).filterMap fun (a,b) =>
      if (s=0 ∧ a=b) ∨ (n%2=0 ∧ (s+b+a)%2=0) then none else some (s,a,b)

def verifyOrder (n : Nat) (table : List Witness) : Bool :=
  decide (table.map (fun w => (w.spread,w.firstLayer,w.lastLayer)) = wanted n) &&
    table.all (valid n)

end PetersenFiveBase
namespace PetersenFiveBase

theorem walk_sound {n : Nat} {a : Array Nat} {goal : Nat} (lastLt : goal < 2*n)
    (fuel prev u seen : Nat) (ok : walk n a goal fuel prev u seen = true) :
    ∃ tail : List Nat,
      (u::tail).length = fuel+1 ∧ (u::tail).getLast? = some goal ∧
      (u::tail).Nodup ∧ (u::tail).IsChain (fun x y => x < 2*n ∧ y ∈ nbr n a x) ∧
      (∀ x ∈ (u::tail), x < 2*n ∧ seen.testBit x = false) := by
  induction fuel generalizing prev u seen with
  | zero =>
    have hh : u=goal ∧ seen.testBit u=false := by simpa [walk] using ok
    obtain ⟨rfl,h⟩ := hh
    exact ⟨[], by simp [lastLt,h]⟩
  | succ f ih =>
    by_cases hu : 2*n ≤ u
    · simp [walk,hu] at ok
    by_cases hb : seen.testBit u=true
    · simp [walk,hb] at ok
    have hb' : seen.testBit u=false := by
      cases h : seen.testBit u <;> simp_all
    simp only [walk, hu, hb'] at ok
    generalize hz : (nbr n a u).filter (· != prev) = xs at ok
    cases xs with
    | nil => simp at ok
    | cons v xs =>
      cases xs with
      | cons w xs => simp at ok
      | nil =>
        simp only at ok
        obtain ⟨tail,he,hg,hnd,hchain,hfresh⟩ := ih u v (seen ||| 2^u) ok
        have nv : v ∈ nbr n a u := by
          have hh : v ∈ (nbr n a u).filter (· != prev) := by rw [hz]; simp
          exact (List.mem_filter.1 hh).1
        have hu' : u ∉ v::tail := by
          intro hm
          have hf := (hfresh u hm).2
          simp [Nat.testBit_or] at hf
        refine ⟨v::tail, ?_, ?_, List.nodup_cons.2 ⟨hu',hnd⟩,
          List.IsChain.cons_cons ⟨by omega,nv⟩ hchain, ?_⟩
        · simp only [List.length_cons] at he ⊢
          omega
        · simpa using hg
        · intro x hm
          rcases List.mem_cons.1 hm with rfl|hm
          · exact ⟨by omega,hb'⟩
          · obtain ⟨h1,h2⟩ := hfresh x hm
            exact ⟨h1, by simpa [Nat.testBit_or] using (Bool.or_eq_false_iff.mp
              (by simpa only [Nat.testBit_or] using h2)).1⟩

#print axioms walk_sound
end PetersenFiveBase
namespace PetersenFiveBase

def allowed (n u v : Nat) : Prop :=
  (u/2=v/2 ∧ u%2≠v%2) ∨
  (u%2=v%2 ∧
    let h := if u%2=0 then 1 else 5
    ((u/2+h)%n=v/2 ∨ (v/2+h)%n=u/2))

private theorem pred_ok {n j h : Nat} (hj:j<n) (hh:h<n) :
    (((j+n-h)%n)+h)%n=j := by
  by_cases h0 : h≤j
  · have hx : (j+n-h)%n=j-h := by
      rw [Nat.mod_eq_sub_mod (by omega : n≤j+n-h),
        Nat.mod_eq_of_lt (by omega : j+n-h-n<n)]
      omega
    rw [hx, show j-h+h=j by omega, Nat.mod_eq_of_lt hj]
  · rw [Nat.mod_eq_of_lt (by omega : j+n-h<n), show j+n-h+h=n+j by omega,
        Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]

private theorem one_of_optional {a v : Nat} {P : Prop} [Decidable P]
    (h : v ∈ if P then [a] else []) : v=a := by
  split at h <;> simp_all

theorem nbr_is_allowed {n u v : Nat} (hn:12≤n) (hu:u<2*n) {a:Array Nat}
    (hv : v∈nbr n a u) : allowed n u v := by
  let j := u/2
  let h := if u%2=0 then 1 else 5
  let p := (j+n-h)%n
  let q := (j+h)%n
  have hj : j<n := by dsimp [j]; omega
  have hh : h<n := by dsimp [h]; split <;> omega
  have hs : v=2*p+u%2 ∨ v=2*q+u%2 ∨ v=(if u%2=0 then u+1 else u-1) := by
    simp only [nbr, List.mem_append] at hv
    rcases hv with (hv|hv)|hv
    · exact Or.inl (one_of_optional hv)
    · exact Or.inr (Or.inl (one_of_optional hv))
    · exact Or.inr (Or.inr (one_of_optional hv))
  rcases hs with rfl|rfl|rfl
  · have m : (2*p+u%2)%2=u%2 := by omega
    have mv : (2*p+u%2)/2=p := by omega
    exact Or.inr ⟨m.symm, Or.inr (by simpa only [mv] using pred_ok hj hh)⟩
  · have m : (2*q+u%2)%2=u%2 := by omega
    have mv : (2*q+u%2)/2=q := by omega
    exact Or.inr ⟨m.symm, Or.inl (by rw [mv])⟩
  · refine Or.inl ?_
    split <;> omega

theorem verified_word_path {n : Nat} (hn:12≤n) (w:Witness)
    (ht:2*w.spread+w.lastLayer<2*n) (h:valid n w=true):
    ∃ tail : List Nat,
      (w.firstLayer::tail).length = 2*n ∧
      (w.firstLayer::tail).getLast? = some (2*w.spread+w.lastLayer) ∧
      (w.firstLayer::tail).Nodup ∧
      (w.firstLayer::tail).IsChain (allowed n) ∧
      (∀ x ∈ (w.firstLayer::tail), x<2*n) := by
  have hw : walk n ((w.bits.toList.map Char.toNat).map (·-48)).toArray
      (2*w.spread+w.lastLayer) (2*n-1) (2*n) w.firstLayer 0 = true := by
    simp only [valid,Bool.and_eq_true] at h
    exact h.2
  obtain ⟨tail,hle,hlast,hnod,hchain,hub⟩ := walk_sound ht (2*n-1) (2*n) w.firstLayer 0 hw
  exact ⟨tail,by omega,hlast,hnod,hchain.imp (fun _ _ h => nbr_is_allowed hn h.1 h.2),
    fun x hx => (hub x hx).1⟩

#print axioms nbr_is_allowed
#print axioms verified_word_path
end PetersenFiveBase


namespace PetersenFiveBase

def HamiltonList (n first last : Nat) : Prop :=
  ∃ path : List Nat,
    path.head?=some first ∧ path.getLast?=some last ∧
    path.Nodup ∧ path.IsChain (allowed n) ∧ path.toFinset = Finset.range (2*n)

private theorem orbitBound {n q a b : Nat} (h:(q,a,b)∈wanted n) :
    q≤n/2 ∧ a≤1 ∧ b≤1 := by
  unfold wanted at h
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  obtain ⟨ab,ha,hb⟩ := List.mem_filterMap.mp h
  obtain ⟨aa,bb⟩ := ab
  have hq : x≤n/2 := by
    have := List.mem_range.mp hx
    omega
  change (if (x=0 ∧ aa=bb) ∨ (n%2=0 ∧ (x+bb+aa)%2=0)
      then none else some (x,aa,bb)) = some (q,a,b) at hb
  have e : (x,aa,bb)=(q,a,b) := by
    split at hb
    · cases hb
    · exact Option.some.inj hb
  have eq : x=q := congrArg Prod.fst e
  have ea : aa=a := congrArg (fun p => p.2.1) e
  have eb : bb=b := congrArg (fun p => p.2.2) e
  have haB : aa≤1 ∧ bb≤1 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with h|h|h
    all_goals
      have hi := congrArg Prod.fst h
      have hj := congrArg Prod.snd h
      simp at hi hj
      omega
  omega

theorem checked_order_produces_hamilton_list {n q a b : Nat}
    (hn : 12≤n) (rows : List Witness) (check : verifyOrder n rows = true)
    (key : (q,a,b)∈wanted n) : HamiltonList n a (2*q+b) := by
  have h := orbitBound key
  have hgoal : 2*q+b<2*n := by omega
  unfold verifyOrder at check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at check
  have htag : (q,a,b) ∈ rows.map (fun w => (w.spread,w.firstLayer,w.lastLayer)) :=
    check.1.symm ▸ key
  obtain ⟨record,hr,he⟩ := List.mem_map.1 htag
  have hs : record.spread=q := congrArg Prod.fst he
  have ha : record.firstLayer=a := congrArg (fun x => x.2.1) he
  have hb : record.lastLayer=b := congrArg (fun x => x.2.2) he
  have vh := List.all_eq_true.mp check.2 record hr
  obtain ⟨rest,plen,ptail,uniq,walkable,inside⟩ :=
    verified_word_path hn record (by simpa only [hs,hb] using hgoal) vh
  refine ⟨record.firstLayer::rest,by simp [ha],by simpa [hs,hb] using ptail,uniq,walkable,?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    exact Finset.mem_range.2 (inside _ (List.mem_toFinset.1 hi))
  · rw [List.toFinset_card_of_nodup uniq,plen,Finset.card_range]

#print axioms checked_order_produces_hamilton_list
end PetersenFiveBase


namespace PetersenFiveBase

private theorem ring_no_loop {n j h : Nat} (hj:j<n) (hh:0<h) (hn:h<n) :
    (j+h)%n≠j := by
  by_cases H : j+h<n
  · rw [Nat.mod_eq_of_lt H]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n≤j+h), Nat.mod_eq_of_lt (by omega : j+h-n<n)]
    omega

def graph (n : Nat) (hn:12≤n) : SimpleGraph (Fin (2*n)) where
  Adj u v := allowed n u.1 v.1
  symm := by
    constructor
    intro u v h
    unfold allowed at *
    rcases h with ⟨h,hn⟩|⟨h,t⟩
    · exact Or.inl ⟨h.symm,Ne.symm hn⟩
    · refine Or.inr ⟨h.symm,?_⟩
      rw [← h]
      exact Or.comm.1 t
  loopless := by
    constructor
    intro u h
    unfold allowed at h
    rcases h with ⟨_,h⟩|⟨_,h⟩
    · exact h rfl
    · have hj : u.1/2<n := by have := u.2; omega
      let r := if u.1%2=0 then 1 else 5
      have hp : 0<r := by dsimp [r]; split <;> omega
      have hr : r<n := by dsimp [r]; split <;> omega
      exact ring_no_loop hj hp hr (by exact h.elim id id)

private theorem from_chain {V : Type*} (G:SimpleGraph V) (xs : List V) (u : V)
    (h : (u::xs).IsChain G.Adj) :
    ∃ v, ∃ p : G.Walk u v, p.support = u::xs := by
  induction xs generalizing u with
  | nil => exact ⟨u,SimpleGraph.Walk.nil,rfl⟩
  | cons a as ih =>
    obtain ⟨edge,tail⟩ := List.isChain_cons_cons.1 h
    obtain ⟨b,p,sp⟩ := ih a tail
    exact ⟨b,SimpleGraph.Walk.cons edge p,by simp [sp]⟩

theorem hamiltonList_to_walk {n : Nat} (hn:12≤n)
    (s t : Fin (2*n)) (source : HamiltonList n s.1 t.1) :
    ∃ p : (graph n hn).Walk s t, p.IsHamiltonian := by
  obtain ⟨rs,hh,ht,nd,rawCh,univ⟩ := source
  have bound : ∀ x∈rs, x<2*n := by
    intro x hx
    have hm := List.mem_toFinset.mpr hx
    rw [univ] at hm
    exact Finset.mem_range.1 hm
  let ll : List (Fin (2*n)) := rs.pmap (fun a h => ⟨a,h⟩) bound
  have vll : ll.map Fin.val = rs := by
    dsimp [ll]
    rw [List.map_pmap, List.pmap_eq_map]
    simp
  have hch0 : (ll.map Fin.val).IsChain (allowed n) := vll.symm ▸ rawCh
  have hch : ll.IsChain (graph n hn).Adj := List.isChain_map Fin.val |>.1 hch0
  have hnd : ll.Nodup := List.Nodup.of_map Fin.val (vll.symm▸nd)
  have hhd : Option.map Fin.val ll.head? = some s.val := by
    rw [←List.head?_map,vll,hh]
  have htmap : Option.map Fin.val ll.getLast? = some t.val := by
    rw [←List.getLast?_map,vll,ht]
  have every : ∀ x : Fin (2*n), x∈ll := by
    intro x
    have hx : x.1∈rs := List.mem_toFinset.1 (univ.symm▸Finset.mem_range.2 x.2)
    obtain ⟨y,hy,he⟩ := List.mem_map.1 (vll.symm▸hx)
    have e : y=x := Fin.ext he
    simpa [e] using hy
  cases mis : ll with
  | nil => simp [mis] at hhd
  | cons a xs =>
    have e : a=s := Fin.ext (by simpa [mis] using hhd)
    subst a
    have ch : (s::xs).IsChain (graph n hn).Adj := mis ▸ hch
    obtain ⟨b,p,hp⟩ := from_chain (graph n hn) xs s ch
    have sup : p.support=ll := hp.trans mis.symm
    have last : ll.getLast?=some b := by
      rw [←sup,List.getLast?_eq_some_getLast p.support_ne_nil,SimpleGraph.Walk.getLast_support]
    have hb : b=t := Fin.ext (by simpa [last] using htmap)
    subst b
    have hpath : p.IsPath := SimpleGraph.Walk.IsPath.mk' (sup.symm▸hnd)
    exact ⟨p,hpath.isHamiltonian_of_mem (fun x => sup.symm ▸ every x)⟩

#print axioms hamiltonList_to_walk
end PetersenFiveBase

namespace PetersenFiveBase

def verifyWindow (table : List (Nat × List Witness)) : Bool :=
  decide (table.map Prod.fst = (List.range 59).map (·+12)) &&
  table.all (fun row => verifyOrder row.1 row.2)

theorem checked_window_produces_hamilton_walk (table : List (Nat × List Witness))
    (cert : verifyWindow table = true) {n q a b : Nat}
    (hn : 12 ≤ n) (hn' : n ≤ 70) (key : (q,a,b) ∈ wanted n)
    (hs : a < 2*n) (ht : 2*q+b < 2*n) :
    ∃ p : (graph n hn).Walk ⟨a,hs⟩ ⟨2*q+b,ht⟩, p.IsHamiltonian := by
  unfold verifyWindow at cert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
  have hnmem : n ∈ (List.range 59).map (·+12) := by
    exact List.mem_map.2 ⟨n-12,List.mem_range.2 (by omega),by omega⟩
  obtain ⟨⟨order,rows⟩,hr,he⟩ := List.mem_map.1 (cert.1.symm ▸ hnmem)
  change order = n at he
  subst order
  have check := List.all_eq_true.mp cert.2 (n,rows) hr
  exact hamiltonList_to_walk hn _ _ (checked_order_produces_hamilton_list hn rows check key)

#print axioms checked_window_produces_hamilton_walk
end PetersenFiveBase
