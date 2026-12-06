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


namespace PetersenFiveBase

def spin (n r u : Nat) : Nat := 2*((u/2+r)%n)+u%2

theorem spin_col (n r u : Nat) : spin n r u / 2 = (u/2+r)%n := by
  unfold spin
  omega

theorem spin_layer (n r u : Nat) : spin n r u % 2 = u%2 := by
  unfold spin
  omega

theorem spin_bound {n : Nat} (hn : 0<n) (r u : Nat) : spin n r u < 2*n := by
  have hm := Nat.mod_lt (u/2+r) hn
  unfold spin
  omega

theorem spin_inverse {n r u : Nat} (hr : r≤n) (hu : u<2*n) :
    spin n (n-r) (spin n r u)=u := by
  unfold spin at ⊢
  change 2*((spin n r u/2+(n-r))%n) + spin n r u%2=u
  rw [spin_col,spin_layer,Nat.mod_add_mod]
  have c : u/2+r+(n-r)=u/2+n := by omega
  rw [c,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : u/2<n)]
  omega

theorem spin_allowed (n r u v : Nat) (h : allowed n u v) :
    allowed n (spin n r u) (spin n r v) := by
  unfold allowed at *
  simp only [spin_col,spin_layer,Nat.mod_add_mod]
  rcases h with ⟨cols,layers⟩|⟨layers,steps⟩
  · exact Or.inl ⟨by rw [cols],layers⟩
  · refine Or.inr ⟨layers,?_⟩
    let p := if u%2=0 then 1 else 5
    change ((u/2+r+p)%n=(v/2+r)%n ∨ (v/2+r+p)%n=(u/2+r)%n)
    change ((u/2+p)%n=v/2 ∨ (v/2+p)%n=u/2) at steps
    rcases steps with forward|backward
    · left
      rw [show u/2+r+p=u/2+p+r by omega,←Nat.mod_add_mod,forward]
    · right
      rw [show v/2+r+p=v/2+p+r by omega,←Nat.mod_add_mod,backward]

def mirror (n j : Nat) : Nat := if j=0 then 0 else n-j

theorem mirror_bound {n j : Nat} (hj:j<n) : mirror n j<n := by
  unfold mirror
  split <;> omega

theorem mirror_inverse {n j : Nat} (hj:j<n) : mirror n (mirror n j)=j := by
  by_cases h : j=0
  · simp [mirror,h]
  · have hp : n-j≠0 := by omega
    simp [mirror,h,hp]
    omega

private theorem mirror_step {n j k p : Nat} (hj:j<n) (hk:k<n) (hp:0<p) (hpn : p<n)
    (h : (j+p)%n=k) : (mirror n k+p)%n=mirror n j := by
  by_cases j0 : j=0
  · subst j
    have eq : k=p := by simpa [Nat.mod_eq_of_lt hpn] using h.symm
    rw [eq]
    simp [mirror,show p≠0 by omega,show n-p+p=n by omega]
  by_cases noWrap : j+p<n
  · rw [Nat.mod_eq_of_lt noWrap] at h
    have k0 : k≠0 := by omega
    simp only [mirror,if_neg j0,if_neg k0]
    have arithmetic : n-k+p=n-j := by omega
    rw [arithmetic,Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega : n≤j+p),Nat.mod_eq_of_lt (by omega : j+p-n<n)] at h
    by_cases k0 : k=0
    · rw [k0]
      simp [mirror,j0,Nat.mod_eq_of_lt hpn]
      omega
    · simp only [mirror,if_neg j0,if_neg k0]
      have arithmetic : n-k+p=n-j+n := by omega
      rw [arithmetic,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]

def reflect (n u : Nat) : Nat := 2*mirror n (u/2)+u%2

theorem reflect_col (n u : Nat) : reflect n u/2=mirror n (u/2) := by
  unfold reflect
  omega

theorem reflect_layer (n u : Nat) : reflect n u%2=u%2 := by
  unfold reflect
  omega

theorem reflect_bound {n u : Nat} (h : u<2*n) : reflect n u<2*n := by
  have hb := mirror_bound (n:=n) (j:=u/2) (by omega)
  unfold reflect
  omega

theorem reflect_inverse {n u : Nat} (h : u<2*n) : reflect n (reflect n u)=u := by
  change 2*mirror n (reflect n u/2)+reflect n u%2=u
  rw [reflect_col,reflect_layer,mirror_inverse (by omega : u/2<n)]
  omega

theorem reflect_allowed {n u v : Nat} (hn : 12≤n) (hu:u<2*n) (hv:v<2*n)
    (h : allowed n u v) : allowed n (reflect n u) (reflect n v) := by
  unfold allowed at *
  simp only [reflect_col,reflect_layer]
  rcases h with ⟨columns,layers⟩|⟨layers,steps⟩
  · exact Or.inl ⟨by rw [columns],layers⟩
  · refine Or.inr ⟨layers,?_⟩
    let p := if u%2=0 then 1 else 5
    change ((mirror n (u/2)+p)%n=mirror n (v/2) ∨
      (mirror n (v/2)+p)%n=mirror n (u/2))
    change ((u/2+p)%n=v/2 ∨ (v/2+p)%n=u/2) at steps
    have ph : 0<p ∧ p<n := by dsimp [p]; split <;> omega
    rcases steps with f|b
    · exact Or.inr (mirror_step (by omega) (by omega) ph.1 ph.2 f)
    · exact Or.inl (mirror_step (by omega) (by omega) ph.1 ph.2 b)

#print axioms spin_allowed
#print axioms reflect_allowed
end PetersenFiveBase


namespace PetersenFiveBase

def spinHom {n : Nat} (hn : 12≤n) (r : Nat) : graph n hn →g graph n hn where
  toFun u := ⟨spin n r u.1,spin_bound (by omega) r u.1⟩
  map_rel' h := spin_allowed n r _ _ h

def reflectHom {n : Nat} (hn : 12≤n) : graph n hn →g graph n hn where
  toFun u := ⟨reflect n u.1,reflect_bound u.2⟩
  map_rel' := by
    intro u v h
    exact reflect_allowed hn u.2 v.2 h

private theorem reflect_value {n : Nat} (hn : 12≤n) (u : Fin (2*n)) :
    (reflectHom hn u).1=reflect n u.1 := rfl

private theorem spin_value {n : Nat} (hn : 12≤n) (r : Nat) (u : Fin (2*n)) :
    (spinHom hn r u).1=spin n r u.1 := rfl

private theorem spinHom_inj {n r : Nat} (hn : 12≤n) (hr : r≤n) :
    Function.Injective (spinHom hn r) := by
  intro a b h
  have hval : spin n r a.1 = spin n r b.1 := congrArg Fin.val h
  have he := congrArg (spin n (n-r)) hval
  rw [spin_inverse hr a.2,spin_inverse hr b.2] at he
  exact Fin.ext he

private theorem reflectHom_inj {n : Nat} (hn : 12≤n) :
    Function.Injective (reflectHom hn) := by
  intro a b h
  have hval : reflect n a.1=reflect n b.1 := congrArg Fin.val h
  have he := congrArg (reflect n) hval
  rw [reflect_inverse a.2,reflect_inverse b.2] at he
  exact Fin.ext he

private theorem preserves_hamilton {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (f : G→g G) (inj : Function.Injective f) {a b : V}
    {p : G.Walk a b} (h : p.IsHamiltonian) : (p.map f).IsHamiltonian := by
  have v := SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp h
  exact SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨(SimpleGraph.Walk.isPath_map_iff_of_injective inj).mpr v.1,by simpa using v.2⟩

private theorem reverse_hamilton {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} {a b : V} {p : G.Walk a b} (h : p.IsHamiltonian) :
    p.reverse.IsHamiltonian := by
  have v := SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mp h
  exact SimpleGraph.Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨v.1.reverse,by simpa using v.2⟩

theorem key_of_normalized {n q a b : Nat} (hq:q≤n/2) (ordered:a≤b) (hb:b≤1)
    (distinct : q≠0 ∨ a≠b) (parity : n%2=0 → (q+b+a)%2=1) :
    (q,a,b)∈wanted n := by
  unfold wanted
  refine List.mem_flatMap.mpr ⟨q,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨(a,b),?_,?_⟩
  · have h : (a=0 ∧ b=1) ∨ (a=0 ∧ b=0) ∨ (a=1 ∧ b=1) := by omega
    simpa using h
  · have h : ¬((q=0 ∧ a=b) ∨ (n%2=0 ∧ (q+b+a)%2=0)) := by
      rintro (h|h)
      · rcases distinct with x|x
        · exact x h.1
        · exact x h.2
      · have := parity h.1
        omega
    simp [h]

#print axioms spinHom_inj
#print axioms reflectHom_inj
#print axioms key_of_normalized
end PetersenFiveBase


namespace PetersenFiveBase

def admissible (n s t : Nat) : Prop :=
  n%2=0 → (s/2+s%2+t/2+t%2)%2=1

private theorem spin_admissible {n s t : Nat} (r : Nat) (h:admissible n s t) :
    admissible n (spin n r s) (spin n r t) := by
  intro even
  have two : 2∣n := ⟨n/2,by omega⟩
  have sh := Nat.mod_mod_of_dvd (s/2+r) two
  have th := Nat.mod_mod_of_dvd (t/2+r) two
  simp only [spin_col,spin_layer]
  have old := h even
  omega

def HasNormalizedPaths (n : Nat) (hn : 12≤n) : Prop :=
  ∀ (q a b : Nat) (ha:a<2*n) (hb:2*q+b<2*n), (q,a,b)∈wanted n →
    ∃ p : (graph n hn).Walk ⟨a,ha⟩ ⟨2*q+b,hb⟩, p.IsHamiltonian

private theorem ordered_case {n : Nat} (hn : 12≤n) (complete : HasNormalizedPaths n hn)
    (s t : Fin (2*n)) (hne : s≠t) (adm : admissible n s.1 t.1)
    (order : s.1%2≤t.1%2) :
    ∃ p : (graph n hn).Walk s t, p.IsHamiltonian := by
  let r := n-s.1/2
  let a := s.1%2
  let b := t.1%2
  let d := (t.1/2+r)%n
  let s' := spinHom hn r s
  let t' := spinHom hn r t
  have st := s.2
  have hr : r≤n := by dsimp [r]; omega
  have hd : d<n := Nat.mod_lt _ (by omega)
  have sa : s'.1=a := by
    change 2*((s.1/2+r)%n)+s.1%2=a
    rw [show s.1/2+r=n by dsimp [r]; omega, Nat.mod_self]
    simp [a]
  have tb : t'.1=2*d+b := rfl
  have ale : a≤b := order
  have a1 : a≤1 := by dsimp [a]; omega
  have b1 : b≤1 := by dsimp [b]; omega
  have nd : d≠0 ∨ a≠b := by
    by_cases z : d=0
    · right
      intro ab
      have h : s'=t' := Fin.ext (by rw [sa,tb,z]; simpa using ab)
      exact hne (spinHom_inj hn hr h)
    · exact Or.inl z
  have tc : n%2=0 → (d+b+a)%2=1 := by
    intro even
    have col := spin_admissible r adm even
    change (s'.1/2+s'.1%2+t'.1/2+t'.1%2)%2=1 at col
    rw [sa,tb] at col
    omega
  have oldRun : ∃ p : (graph n hn).Walk s' t', p.IsHamiltonian := by
    by_cases near : d≤n/2
    · have e1 : s'=⟨a,by omega⟩ := Fin.ext sa
      have e2 : t'=⟨2*d+b,by omega⟩ := Fin.ext tb
      rw [e1,e2]
      exact complete _ _ _ _ _ (key_of_normalized near ale b1 nd tc)
    · let q := n-d
      have q0 : q≠0 := by dsimp [q]; omega
      have qnear : q≤n/2 := by dsimp [q]; omega
      have qc : n%2=0 → (q+b+a)%2=1 := by
        intro even
        have h := tc even
        dsimp [q]
        omega
      have first : reflectHom hn s'=⟨a,by omega⟩ := Fin.ext (by
        rw [reflect_value,sa]
        have j0 : a/2=0 := by omega
        rw [reflect,j0]
        simp [mirror]
        omega)
      have last : reflectHom hn t'=⟨2*q+b,by omega⟩ := Fin.ext (by
        rw [reflect_value,tb,reflect]
        have j : (2*d+b)/2=d := by omega
        have layer : (2*d+b)%2=b := by omega
        have d0 : d≠0 := by omega
        rw [j,layer]
        simp [mirror,d0,q])
      have nearRun : ∃ p : (graph n hn).Walk (reflectHom hn s') (reflectHom hn t'), p.IsHamiltonian := by
        rw [first,last]
        exact complete _ _ _ _ _ (key_of_normalized qnear ale b1 (Or.inl q0) qc)
      obtain ⟨p,hp⟩ := nearRun
      have ans : ∃ p : (graph n hn).Walk (reflectHom hn (reflectHom hn s'))
          (reflectHom hn (reflectHom hn t')), p.IsHamiltonian :=
        ⟨p.map (reflectHom hn),preserves_hamilton (reflectHom hn) (reflectHom_inj hn) hp⟩
      have back (u : Fin (2*n)) : reflectHom hn (reflectHom hn u)=u :=
        Fin.ext (reflect_inverse u.2)
      rw [back s',back t'] at ans
      exact ans
  obtain ⟨p,hp⟩ := oldRun
  have out : ∃ p : (graph n hn).Walk (spinHom hn (n-r) s') (spinHom hn (n-r) t'),
      p.IsHamiltonian :=
    ⟨p.map (spinHom hn (n-r)),preserves_hamilton (spinHom hn (n-r))
      (spinHom_inj hn (by omega)) hp⟩
  have back (u : Fin (2*n)) : spinHom hn (n-r) (spinHom hn r u)=u :=
    Fin.ext (spin_inverse hr u.2)
  dsimp only [s',t'] at out
  rw [back s,back t] at out
  exact out

theorem all_endpoints_of_normalized {n : Nat} (hn : 12≤n) (complete : HasNormalizedPaths n hn)
    (s t : Fin (2*n)) (hne:s≠t) (adm : admissible n s.1 t.1) :
    ∃ p : (graph n hn).Walk s t, p.IsHamiltonian := by
  by_cases orient : s.1%2≤t.1%2
  · exact ordered_case hn complete s t hne adm orient
  · have flipped : admissible n t.1 s.1 := by
      intro even
      have h := adm even
      omega
    obtain ⟨p,hp⟩ := ordered_case hn complete t s (Ne.symm hne) flipped (by omega)
    exact ⟨p.reverse,reverse_hamilton hp⟩

#print axioms all_endpoints_of_normalized
end PetersenFiveBase


namespace PetersenFiveBase

theorem allowed_crosses_even_coloring {n u v : Nat} (even : n%2=0) (h : allowed n u v) :
    (u/2+u%2)%2 ≠ (v/2+v%2)%2 := by
  unfold allowed at h
  rcases h with ⟨col,layers⟩ | ⟨layers,edges⟩
  · omega
  · let d := if u%2=0 then 1 else 5
    change ((u/2+d)%n=v/2 ∨ (v/2+d)%n=u/2) at edges
    have dodd : d%2=1 := by dsimp [d]; split <;> decide
    have two : 2∣n := ⟨n/2,by omega⟩
    rcases edges with f|b
    · have hf := Nat.mod_mod_of_dvd (u/2+d) two
      rw [f] at hf
      omega
    · have hb := Nat.mod_mod_of_dvd (v/2+d) two
      rw [b] at hb
      omega

theorem checked_base_window_arbitrary_endpoints (table : List (Nat × List Witness))
    (cert : verifyWindow table=true) {n : Nat} (hn:12≤n) (hu:n≤70)
    (s t : Fin (2*n)) (ne:s≠t) (color:admissible n s.1 t.1) :
    ∃ p : (graph n hn).Walk s t, p.IsHamiltonian := by
  apply all_endpoints_of_normalized hn _ s t ne color
  intro q a b ha hb key
  exact checked_window_produces_hamilton_walk table cert hn hu key ha hb

#print axioms allowed_crosses_even_coloring
#print axioms checked_base_window_arbitrary_endpoints
end PetersenFiveBase
