import Mathproofs.Combinatorics.TournamentDiameterFourAlignedLeaves
import Mathlib.Logic.Equiv.Fin.Basic

/-! Actual median-order core and signed regions when the center sends to every arm. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders
open Sumner.SignedWing (Frame exists_frame WingVertex WingArc AttachmentWitness)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem list_out_card (c : V) (l : List V) (nd : l.Nodup) :
    (outPool A l.toFinset c).card = fromCount A c l := by
  rw [outPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A c z)) nd)

/-- The center and r-th distinct successor can be chosen with that
    successor at a middle offset at most 2r+1. It is stated using
    actual list decompositions instead of relying on sorted offsets. -/
theorem pure_successor_deadlines (T : Tournament A) {L R b : ℕ}
    (F : Frame A (2*b) L R) (hb : 0 < b) :
    ∃ c : V, ∃ r : Fin b ↪ V,
      (∃ rest, F.middle = c :: rest) ∧
      (∀ i, r i ∈ F.middle ∧ A c (r i)) ∧
      (∀ i, ∃ p q : List V, F.middle = p ++ r i :: q ∧ p.length ≤ 2*i.val+1) := by
  have nonempty : F.middle ≠ [] := by
    intro he
    have h := F.mLength
    simp [he] at h
    omega
  cases hSplit : F.middle with
  | nil => exact (nonempty hSplit).elim
  | cons c rest =>
    have len : rest.length+1 = 2*b := by
      have h := F.mLength
      rwa [hSplit,List.length_cons] at h
    have midd : (c :: rest).Nodup := hSplit ▸ F.simple.of_append_right.of_append_left
    let P (i : Fin b) := outPool A (rest.take (2*i.val+1)).toFinset c
    have rooms (i : Fin b) : i.val+1 ≤ (P i).card := by
      let p := rest.take (2*i.val+1)
      let q := rest.drop (2*i.val+1)
      have hpq : p ++ q = rest := List.take_append_drop _ _
      have hcP : c ∉ p := by
        intro hz
        apply midd.notMem
        rw [← hpq]
        exact List.mem_append.mpr (Or.inl hz)
      have pN : p.Nodup := by
        have hh := midd.of_cons
        rw [← hpq] at hh
        exact hh.of_append_left
      have pLen : p.length = 2*i.val+1 := by
        have ilt := i.isLt
        change (rest.take (2*i.val+1)).length = _
        rw [List.length_take,min_eq_left (by omega)]
      have sm : F.middle = (c::p) ++ q := by
        rw [hSplit,List.cons_append,hpq]
      have mo : MaxForward A (F.left ++ ((c::p) ++ (q ++ F.right))) := by
        simpa only [sm,List.append_assoc] using F.optimal
      have mf := maxForward_interval A F.left (c::p) (q++F.right) mo
      have count := maxForward_first A T c p hcP mf
      rw [pLen,← list_out_card A c p pN] at count
      change 2*i.val+1 ≤ 2*(P i).card at count
      omega
    obtain ⟨r,hr⟩ := choose_ranked_representatives b P rooms
    have mr (i : Fin b) :
        r i ∈ rest.take (2*i.val+1) ∧ A c (r i) := by
      have h := Finset.mem_filter.mp (hr i)
      exact ⟨List.mem_toFinset.mp h.1,h.2⟩
    refine ⟨c,r,⟨rest,rfl⟩,?_,?_⟩
    · intro i
      have hm := (mr i).1
      refine ⟨?_,(mr i).2⟩
      rw [List.mem_cons]
      apply Or.inr
      rw [← List.take_append_drop (2*i.val+1) rest]
      exact List.mem_append.mpr (Or.inl hm)
    · intro i
      obtain ⟨p,q,hp⟩ := List.mem_iff_append.mp (mr i).1
      have hpq := List.take_append_drop (2*i.val+1) rest
      rw [hp] at hpq
      refine ⟨c::p,q ++ rest.drop (2*i.val+1),?_,?_⟩
      · calc
          c::rest = c::((p ++ r i :: q) ++ rest.drop (2*i.val+1)) :=
            congrArg (List.cons c) hpq.symm
          _ = _ := by simp only [List.cons_append,List.append_assoc]
      · have lenP : (rest.take (2*i.val+1)).length ≤ 2*i.val+1 := by
          rw [List.length_take]
          exact min_le_left _ _
        rw [hp,List.length_append,List.length_cons] at lenP
        simp only [List.length_cons]
        omega

private theorem list_in_card (c : V) (l : List V) (nd : l.Nodup) :
    (inPool A l.toFinset c).card = toCount A c l := by
  rw [inPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A z c)) nd)

private theorem early_in_prefix {U : Type*} (p q p' q' : List U) (x y : U)
    (eq : p ++ x :: q = p' ++ y :: q') (early : p'.length < p.length) : y ∈ p := by
  induction p generalizing p' with
  | nil => simp at early
  | cons a p ih =>
    cases p' with
    | nil =>
      have h : a = y := (List.cons.inj eq).1
      exact List.mem_cons.mpr (Or.inl h.symm)
    | cons a' p' =>
      exact List.mem_cons.mpr (Or.inr
        (ih p' (List.cons.inj eq).2 (by simpa using early)))

/-- The arm with deadline at most 2i+1 need not be the ith in order.
    At offset p, however, every rank < floor(p/2) is strictly earlier.
    This is the only rank fact needed to bound outgoing suffix loss. -/
theorem deadline_forces_early_seats (p q : List V) (x : V)
    (r : ℕ) (p' q' : List V) (y : V)
    (eq : p ++ x :: q = p' ++ y :: q')
    (deadline : p'.length ≤ 2*r+1) (before : r < p.length/2)
    (simple : (p ++ x :: q).Nodup) : y ∉ q := by
  have hy : y ∈ p := early_in_prefix p q p' q' x y eq (by omega)
  intro hq
  exact simple.disjoint hy (List.mem_cons.mpr (Or.inr hq))

/-- Actual usable pools from maximum-forward geometry. Incoming arm
    rank i gets total I minus at most i; all outgoing pools retain the
    full total O even after the actual occupied core is removed. -/
theorem pure_core_median_pools (T : Tournament A) (host : Finset V) (I O b : ℕ)
    (pos : 0 < b) (size : host.card = 2*I+2*b+2*O) :
    ∃ c : V, ∃ r : Fin b ↪ V, ∃ L R : Finset V,
      c ∈ host ∧ (∀ i, r i ∈ host ∧ A c (r i)) ∧
      L ⊆ host ∧ R ⊆ host ∧ Disjoint L R ∧
      c ∉ L ∧ c ∉ R ∧ (∀ i, r i ∉ L ∧ r i ∉ R) ∧
      I ≤ (inPool A L c).card ∧ O ≤ (outPool A R c).card ∧
      (∀ i, I ≤ (inPool A L (r i)).card+i.val) ∧
      (∀ i, O ≤ (outPool A R (r i)).card) := by
  classical
  obtain ⟨F,perm⟩ := exists_frame A host (2*b) (2*I) (2*O) size
  obtain ⟨c,r,⟨rest,hrest⟩,arcs,deadline⟩ := pure_successor_deadlines A T F pos
  have hc : c ∈ F.middle := by simp [hrest]
  have hm (z : V) (hz : z ∈ F.middle) : z ∈ host :=
    Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inl hz)))))
  have hl (z : V) (hz : z ∈ F.left) : z ∈ host :=
    Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_append.mpr (Or.inl hz)))
  have hr (z : V) (hz : z ∈ F.right) : z ∈ host :=
    Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inr hz)))))
  have md : F.middle.Nodup := F.simple.of_append_right.of_append_left
  have tl : (F.middle ++ F.right).Nodup := F.simple.of_append_right
  have hcr (i : Fin b) : r i ≠ c := fun he => T.irrefl c (he ▸ (arcs i).2)
  let S := (Finset.univ : Finset (Fin b)).image r
  have cardS : S.card = b := by
    rw [Finset.card_image_of_injective _ r.injective,Finset.card_univ,Fintype.card_fin]
  have cs : c ∉ S := by
    intro hz
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz
    exact hcr i hi
  let L := F.left.toFinset
  let R := (F.middle ++ F.right).toFinset \ insert c S
  have lhs (i : Fin b) : I ≤ (inPool A L (r i)).card+i.val := by
    obtain ⟨p,q,hSplit,hLen⟩ := deadline i
    have hopt : MaxForward A ([] ++ (((F.left ++ p) ++ [r i]) ++ (q ++ F.right))) := by
      simpa only [hSplit,List.nil_append,List.cons_append,List.append_assoc,
        List.singleton_append] using F.optimal
    have hsimple : ((F.left ++ p) ++ r i :: (q ++ F.right)).Nodup := by
      simpa only [hSplit,List.cons_append,List.append_assoc] using F.simple
    have hNot : r i ∉ F.left ++ p := by
      intro h
      exact (List.nodup_middle.mp hsimple).notMem (List.mem_append.mpr (Or.inl h))
    have hFeedback := left_exterior_finset_feedback A T [] F.left p (q ++ F.right)
      (r i) hopt hNot F.simple.of_append_left
    rw [F.lLength] at hFeedback
    change (↑(2*I) : ℤ) - (2*(toCount A (r i) p : ℤ)-(p.length : ℤ)) ≤
      2*(((inPool A L (r i)).card : ℕ) : ℤ) at hFeedback
    have hd : toCount A (r i) p ≤ p.length := List.length_filter_le _ _
    omega
  have lin : I ≤ (inPool A L c).card := by
    have mo : MaxForward A ([] ++ ((F.left ++ [c]) ++ (rest++F.right))) := by
      simpa only [hrest,List.nil_append,List.cons_append,List.append_assoc,
        List.singleton_append] using F.optimal
    have mf := maxForward_interval A [] (F.left ++ [c]) (rest++F.right) mo
    have hn : c ∉ F.left := fun h => F.simple.disjoint h
      (List.mem_append.mpr (Or.inl hc))
    have rr := maxForward_last A T c F.left hn mf
    rw [F.lLength,← list_in_card A c F.left F.simple.of_append_left] at rr
    change I ≤ (inPool A F.left.toFinset c).card
    omega
  have pool_restrict (w : V) (suf : List V)
      (inc : ∀ z ∈ suf, z ∈ F.middle ++ F.right) (noC : c ∉ suf) :
      outPool A suf.toFinset w \ S ⊆ outPool A R w := by
    intro z hz
    obtain ⟨hz,notS⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hz,az⟩ := Finset.mem_filter.mp hz
    have hz' := List.mem_toFinset.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (inc z hz'),?_⟩,az⟩
    exact fun hh => (Finset.mem_insert.mp hh).elim (fun e => noC (e ▸ hz')) notS
  have rout : O ≤ (outPool A R c).card := by
    let tail := rest++F.right
    have eql : F.middle ++ F.right = c :: tail := by
      rw [hrest,List.cons_append]
    have ord : (c :: tail).Nodup := eql ▸ tl
    have opt : MaxForward A (F.left ++ ((c::tail) ++ [])) := by
      simpa only [List.append_nil,eql] using F.optimal
    have mf := maxForward_interval A F.left (c::tail) [] opt
    have feed := maxForward_first A T c tail ord.notMem mf
    rw [← list_out_card A c tail ord.of_cons] at feed
    have len : tail.length + 1 = 2*b+2*O := by
      have h := F.mLength
      rw [hrest,List.length_cons] at h
      change (rest++F.right).length+1 = _
      rw [List.length_append,F.rLength]
      omega
    have sub := pool_restrict c tail (fun z hz => by
      rw [eql]
      exact List.mem_cons.mpr (Or.inr hz)) ord.notMem
    have cSub := Finset.card_le_card sub
    have loss : (outPool A tail.toFinset c).card ≤
        (outPool A tail.toFinset c \ S).card+S.card :=
      Finset.card_le_card_sdiff_add_card
    omega
  have rhs (i : Fin b) : O ≤ (outPool A R (r i)).card := by
    obtain ⟨p,q,split,bound⟩ := deadline i
    let tail := q ++ F.right
    have se : F.middle ++ F.right = p ++ r i :: tail := by
      rw [split,List.append_assoc,List.cons_append]
    have nd : (p ++ r i :: tail).Nodup := se ▸ tl
    have nr : r i ∉ tail := by
      have h := nd.of_append_right
      exact h.notMem
    have nC : c ∉ tail := by
      intro h
      have h₁ : c ∈ q ∨ c ∈ F.right := List.mem_append.mp h
      rcases h₁ with hq | hq
      · cases p with
        | nil =>
          have ceq : c = r i := (List.cons.inj (hrest.symm.trans split)).1
          exact hcr i ceq.symm
        | cons x p' =>
          have ceq : c = x := (List.cons.inj (hrest.symm.trans split)).1
          have h' : c ∈ x::p' := List.mem_cons.mpr (Or.inl ceq)
          have nd' := split ▸ md
          exact nd'.disjoint h' (List.mem_cons.mpr (Or.inr hq))
      · exact tl.disjoint hc hq
    have inc (z : V) (hz : z ∈ tail) : z ∈ F.middle++F.right := by
      rw [se]
      exact List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hz)))
    have early (j : Fin b) (hj : j.val < p.length/2) : r j ∉ tail := by
      obtain ⟨p',q',split',bound'⟩ := deadline j
      have out := deadline_forces_early_seats p q (r i) j.val p' q' (r j)
        (split.symm.trans split') bound' hj (split ▸ md)
      intro hz
      rcases List.mem_append.mp hz with hz | hz
      · exact out hz
      · exact tl.disjoint (arcs j).1 hz
    let k := p.length/2
    have ki : k ≤ i.val := by dsimp [k]; omega
    let subRank (j : Fin k) : Fin b := ⟨j.val,lt_of_lt_of_le j.isLt
      (le_trans ki (Nat.le_of_lt i.isLt))⟩
    let E := (Finset.univ : Finset (Fin k)).image (fun j => r (subRank j))
    have Ecard : E.card = k := by
      have inj : Function.Injective (fun j : Fin k => r (subRank j)) := by
        intro j l h
        exact Fin.ext (congrArg (fun z : Fin b => z.val) (r.injective h))
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
    have self : r i ∉ E := by
      intro hh
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
      have e : j.val = i.val := congrArg Fin.val (r.injective hj)
      have := j.isLt
      omega
    let prior := insert (r i) E
    have pcard : prior.card = k+1 := by rw [Finset.card_insert_of_notMem self,Ecard]
    have psub : prior ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with h | h
      · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨subRank j,Finset.mem_univ _,rfl⟩
    have pOutside (z : V) (hz : z ∈ prior) : z ∉ tail := by
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact nr
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact early (subRank j) j.isLt
    let D := outPool A tail.toFinset (r i)
    have leavingPrior : D ∩ S ⊆ S \ prior := by
      intro z hz
      obtain ⟨hz,hS⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_sdiff.mpr ⟨hS,fun he => pOutside z he
        (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)⟩
    have remain : (D ∩ S).card + (k+1) ≤ b := by
      have h := Finset.card_le_card leavingPrior
      rw [Finset.card_sdiff_of_subset psub,cardS,pcard] at h
      have h' := Finset.card_le_card psub
      rw [cardS,pcard] at h'
      omega
    have opt : MaxForward A ((F.left++p) ++ ((r i::tail) ++ [])) := by
      simpa only [se,List.append_nil,List.append_assoc] using F.optimal
    have mf := maxForward_interval A (F.left++p) (r i::tail) [] opt
    have feed := maxForward_first A T (r i) tail nr mf
    rw [← list_out_card A (r i) tail nd.of_append_right.of_cons] at feed
    change tail.length ≤ 2*D.card at feed
    have len : p.length+1+tail.length = 2*b+2*O := by
      have h := congrArg List.length se
      simp only [List.length_append,List.length_cons,F.mLength,F.rLength] at h
      omega
    have sub := pool_restrict (r i) tail inc nC
    have subc := Finset.card_le_card sub
    change (D \ S).card ≤ (outPool A R (r i)).card at subc
    have sum : (D \ S).card + (D ∩ S).card = D.card := Finset.card_sdiff_add_card_inter D S
    dsimp [k] at remain
    omega
  refine ⟨c,r,L,R,hm _ hc,(fun i => ⟨hm _ (arcs i).1,(arcs i).2⟩),
    ?_,?_,?_,?_,?_,?_,lin,rout,lhs,rhs⟩
  · intro z hz
    exact hl z (List.mem_toFinset.mp hz)
  · intro z hz
    rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1) with h | h
    · exact hm z h
    · exact hr z h
  · refine Finset.disjoint_left.mpr ?_
    intro z hl hz
    exact F.simple.disjoint (List.mem_toFinset.mp hl)
      (List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1)
  · intro hz
    exact F.simple.disjoint (List.mem_toFinset.mp hz)
      (List.mem_append.mpr (Or.inl hc))
  · intro hz
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_self _ _)
  · intro i
    constructor
    · intro hz
      exact F.simple.disjoint (List.mem_toFinset.mp hz)
        (List.mem_append.mpr (Or.inl (arcs i).1))
    · intro hz
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

/-- Positive incoming arm bundles precede zero incoming bundles.
    Outgoing demands are entirely unrestricted on these same labels. -/
abbrev PureCore (s t : ℕ) := Option (Fin s ⊕ Fin t)

def pureOutArc {K : Type*} : Option K → Option K → Prop
  | none, some _ => True
  | _, _ => False

/-- The actual all-out-center embedding with both arbitrary leaf signs,
    including positive center leaf demands of either sign. -/
theorem pure_out_host_embedding (T : Tournament A) (host : Finset V)
    (s t : ℕ) (dIn dOut : PureCore s t → ℕ)
    (armsPositive : 0 < s+t)
    (supported : ∀ i, 0 < dIn (some (.inl i)))
    (unsupported : ∀ i, dIn (some (.inr i)) = 0)
    (size : host.card = 2*(∑ k, dIn k)+2*(s+t)+2*(∑ k, dOut k)) :
    ∃ e : WingVertex dIn dOut ↪ ↥host,
      ∀ u v, WingArc pureOutArc dIn dOut u v → A (e u).val (e v).val := by
  classical
  let K := PureCore s t
  let I := ∑ k, dIn k
  let O := ∑ k, dOut k
  obtain ⟨c,r,L,R,hc,hr,hL,hR,apart,cl,cr,arFree,ci,co,ai,ao⟩ :=
    pure_core_median_pools A T host I O (s+t) armsPositive size
  let h : Fin s ⊕ Fin t ≃ Fin (s+t) := finSumFinEquiv
  have hn (i : Fin (s+t)) : r i ≠ c := fun e => T.irrefl c (e ▸ (hr i).2)
  let f₀ : K → V
    | none => c
    | some j => r (h j)
  have fi : Function.Injective f₀ := by
    intro j k e
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k => exact (hn (h k) e.symm).elim
    | some j =>
      cases k with
      | none => exact (hn (h j) e).elim
      | some k => exact congrArg some (h.injective (r.injective e))
  let f : K ↪ V := ⟨f₀,fi⟩
  let ip (k : K) := inPool A L (f k)
  let op (k : K) := outPool A R (f k)
  let dinC (i : Fin s) := dIn (some (.inl i))
  let dinA (_ : Fin 1) := dIn none
  have total : (∑ i, dinC i)+(∑ i, dinA i) = I := by
    simp [I,dinC,dinA,PureCore,Fintype.sum_option,Fintype.sum_sum_type,unsupported,
      Nat.add_comm]
  have rooms (i : Fin s) :
      (∑ j, dinC j)+(∑ j, dinA j) ≤ (ip (some (.inl i))).card+i.val+0 := by
    rw [total]
    have h' := ai (h (.inl i))
    change I ≤ (ip (some (.inl i))).card + (h (Sum.inl i)).val at h'
    simpa [h,finSumFinEquiv_apply_left] using h'
  have rooma (i : Fin 1) :
      (∑ j, dinC j)+(∑ j, dinA j) ≤ (ip none).card := by
    rw [total]
    exact ci
  obtain ⟨C,U,hC,hU,dC,dU,dCU⟩ := allocate_crossings_then_aligned s 1
    dinC dinA (fun i => ip (some (.inl i))) (fun _ => ip none) 0
    (Nat.zero_le _) supported rooms rooma
  let X : K → Finset V
    | none => U 0
    | some (.inl i) => C i
    | some (.inr _) => ∅
  have xinfo (k : K) : X k ⊆ ip k ∧ (X k).card = dIn k := by
    cases k with
    | none => exact hU 0
    | some k =>
      cases k with
      | inl i => exact hC i
      | inr i => simp [X,unsupported]
  have Xdis : Pairwise (fun j k => Disjoint (X j) (X k)) := by
    intro j k ne
    cases j with
    | none =>
      cases k with
      | none => exact (ne rfl).elim
      | some k =>
        cases k with
        | inl i => exact (dCU i 0).symm
        | inr i => simp [X]
    | some j =>
      cases j with
      | inr i => simp [X]
      | inl i =>
        cases k with
        | none => exact dCU i 0
        | some k =>
          cases k with
          | inl j => exact dC (fun h => ne (congrArg (fun l => some (Sum.inl l)) h))
          | inr j => simp [X]
  have oRoom (k : K) (_ : k ∈ (Finset.univ : Finset K)) (_ : 0 < dOut k) :
      (∑ j ∈ (Finset.univ : Finset K), dOut j) ≤ (op k).card := by
    cases k with
    | none => exact co
    | some a => exact ao (h a)
  obtain ⟨Y,hY,Ydis⟩ := allocate_uniform_pools Finset.univ dOut op oRoom
  have yinfo (k : K) : Y k ⊆ op k ∧ (Y k).card = dOut k :=
    hY k (Finset.mem_univ k)
  have inMem (k : K) (z : V) (hz : z ∈ X k) : z ∈ L ∧ A z (f k) :=
    Finset.mem_filter.mp ((xinfo k).1 hz)
  have outMem (k : K) (z : V) (hz : z ∈ Y k) : z ∈ R ∧ A (f k) z :=
    Finset.mem_filter.mp ((yinfo k).1 hz)
  have fHost (k : K) : f k ∈ host := by
    cases k with
    | none => exact hc
    | some k => exact (hr (h k)).1
  have fCore (j k : K) (hk : pureOutArc j k) : A (f j) (f k) := by
    cases j with
    | some _ => exact False.elim hk
    | none =>
      cases k with
      | none => exact False.elim hk
      | some k => exact (hr (h k)).2
  have fAway (k : K) : f k ∉ L ∧ f k ∉ R := by
    cases k with
    | none => exact ⟨cl,cr⟩
    | some k => exact arFree (h k)
  let W : AttachmentWitness A pureOutArc host dIn dOut :=
    ⟨f,X,Y,fHost,fCore,(fun k => (xinfo k).2),(fun k => (yinfo k).2),
      (fun k z hz => ⟨hL (inMem k z hz).1,(inMem k z hz).2⟩),
      (fun k z hz => ⟨hR (outMem k z hz).1,(outMem k z hz).2⟩),
      Xdis,(fun i j ne => Ydis i (Finset.mem_univ i) j (Finset.mem_univ j) ne),
      (fun i j => Finset.disjoint_left.mpr (fun z hz hw =>
        Finset.disjoint_left.mp apart (inMem i z hz).1 (outMem j z hw).1)),
      (fun i j h => (fAway i).1 (inMem j (f i) h).1),
      (fun i j h => (fAway i).2 (outMem j (f i) h).1)⟩
  exact W.toEmbedding

private def swapPureVertex {K : Type*} {dIn dOut : K → ℕ} :
    WingVertex dIn dOut ≃ WingVertex dOut dIn where
  toFun
    | .heart k => .heart k
    | .incoming k i => .outgoing k i
    | .outgoing k i => .incoming k i
  invFun
    | .heart k => .heart k
    | .incoming k i => .outgoing k i
    | .outgoing k i => .incoming k i
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl

/-- The all-in-center dual has the same exact host bound. The only ordered
    support is now that of the outgoing arm bundles. -/
theorem pure_in_host_embedding (T : Tournament A) (host : Finset V)
    (s t : ℕ) (dIn dOut : PureCore s t → ℕ)
    (armsPositive : 0 < s+t)
    (supported : ∀ i, 0 < dOut (some (.inl i)))
    (unsupported : ∀ i, dOut (some (.inr i)) = 0)
    (size : host.card = 2*(∑ k, dIn k)+2*(s+t)+2*(∑ k, dOut k)) :
    ∃ e : WingVertex dIn dOut ↪ ↥host,
      ∀ u v, WingArc (fun j k => pureOutArc k j) dIn dOut u v →
        A (e u).val (e v).val := by
  let B := oppositeArc A
  letI : DecidableRel B := oppositeArc_decidable A
  have TB : Tournament B := oppositeTournament T
  have size' : host.card = 2*(∑ k, dOut k)+2*(s+t)+2*(∑ k, dIn k) := by omega
  obtain ⟨f,hf⟩ := pure_out_host_embedding B TB host s t dOut dIn armsPositive
    supported unsupported size'
  let E : WingVertex dIn dOut ≃ WingVertex dOut dIn := swapPureVertex
  let g := E.toEmbedding.trans f
  refine ⟨g,?_⟩
  intro u v edge
  change B (f (E v)).val (f (E u)).val
  apply hf
  cases edge with
  | heart e => exact .heart e
  | incoming k i =>
    exact @WingArc.outgoing (PureCore s t) pureOutArc dOut dIn k i
  | outgoing k i =>
    exact @WingArc.incoming (PureCore s t) pureOutArc dOut dIn k i

#print axioms Sumner.DiameterFour.pure_successor_deadlines
#print axioms Sumner.DiameterFour.deadline_forces_early_seats
#print axioms Sumner.DiameterFour.pure_core_median_pools
#print axioms Sumner.DiameterFour.pure_out_host_embedding
#print axioms Sumner.DiameterFour.pure_in_host_embedding

end Sumner.DiameterFour
