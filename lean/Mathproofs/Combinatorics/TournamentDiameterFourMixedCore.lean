import Mathproofs.Combinatorics.TournamentDiameterFourMixedDeadlines
import Mathproofs.Combinatorics.TournamentDiameterFourAlignedLeaves

/-! Actual mixed-arm midpoint placement and six signed pool quotas. -/
namespace Sumner.DiameterFour

open Sumner.MedianOrders
open Sumner.SignedWing (Frame exists_frame)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

private theorem inCard (c : V) (l : List V) (nd : l.Nodup) :
    (inPool A l.toFinset c).card = toCount A c l := by
  rw [inPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A z c)) nd)

private theorem outCard (c : V) (l : List V) (nd : l.Nodup) :
    (outPool A l.toFinset c).card = fromCount A c l := by
  rw [outPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A c z)) nd)

private theorem earlyPrefix {U : Type*} (p q p' q' : List U) (x y : U)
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

private theorem takeSplit (W : List V) (r : V) (j : ℕ)
    (hm : r ∈ W.take (2*j+1)) :
    ∃ p q, W = p ++ r :: q ∧ p.length ≤ 2*j := by
  obtain ⟨p,q,h⟩ := List.mem_iff_append.mp hm
  have hW := List.take_append_drop (2*j+1) W
  rw [h] at hW
  refine ⟨p,q++W.drop (2*j+1),?_,?_⟩
  · simpa only [List.append_assoc,List.cons_append] using hW.symm
  · have hlen : (W.take (2*j+1)).length ≤ 2*j+1 := by
      rw [List.length_take]
      exact min_le_left _ _
    rw [h,List.length_append,List.length_cons] at hlen
    omega

private theorem dropSplit (W : List V) (r : V) (j : ℕ)
    (hm : r ∈ W.drop (W.length-(2*j+1))) :
    ∃ p q, W = p ++ r :: q ∧ q.length ≤ 2*j := by
  let k := W.length-(2*j+1)
  obtain ⟨p,q,h⟩ := List.mem_iff_append.mp hm
  have hW := List.take_append_drop k W
  change W.drop k = p ++ r :: q at h
  rw [h] at hW
  refine ⟨W.take k++p,q,?_,?_⟩
  · simpa only [List.append_assoc] using hW.symm
  · have hlen := congrArg List.length h
    rw [List.length_drop,List.length_append,List.length_cons] at hlen
    dsimp [k] at hlen
    omega

private def images {m : ℕ} (r : Fin m ↪ V) : Finset V :=
  (Finset.univ : Finset (Fin m)).image r

private theorem imageCard {m : ℕ} (r : Fin m ↪ V) :
    (images r).card = m := by
  rw [images,Finset.card_image_of_injective _ r.injective,Finset.card_univ,Fintype.card_fin]

private theorem rankMem {m : ℕ} (r : Fin m ↪ V) (i : Fin m) : r i ∈ images r :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- Actual suffix occupancy bound from distinct deadline assignments.
    Unlike a sorted order, the rank assignment can prioritize crossing bundles. -/
theorem mixed_ranked_tail_loss {m : ℕ} (r : Fin m ↪ V) (W : List V)
    (nd : W.Nodup)
    (dl : ∀ j, ∃ p q, W = p ++ r j :: q ∧ p.length ≤ 2*j.val)
    (i : Fin m) (p q : List V) (split : W = p ++ r i :: q)
    (bound : p.length ≤ 2*i.val) :
    (q.toFinset ∩ images r).card+(p.length/2+1) ≤ m := by
  classical
  let k := p.length/2
  have ki : k ≤ i.val := by dsimp [k]; omega
  let subRank (j : Fin k) : Fin m :=
    ⟨j.val,lt_of_lt_of_le j.isLt (le_trans ki (Nat.le_of_lt i.isLt))⟩
  let E := (Finset.univ : Finset (Fin k)).image (fun j => r (subRank j))
  have Ecard : E.card = k := by
    have inj : Function.Injective (fun j : Fin k => r (subRank j)) := by
      intro j l h
      exact Fin.ext (congrArg (fun z : Fin m => z.val) (r.injective h))
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have self : r i ∉ E := by
    intro hh
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
    have e : j.val = i.val := congrArg Fin.val (r.injective hj)
    have := j.isLt
    omega
  let prior := insert (r i) E
  have pcard : prior.card = k+1 := by rw [Finset.card_insert_of_notMem self,Ecard]
  have pd : (p ++ r i :: q).Nodup := split ▸ nd
  have psub : prior ⊆ images r := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact rankMem r i
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact rankMem r (subRank j)
  have pOutside (z : V) (hz : z ∈ prior) : z ∉ q := by
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact pd.of_append_right.notMem
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨p',q',s',h'⟩ := dl (subRank j)
      have earlier : p'.length < p.length := by
        have hj := j.isLt
        change p'.length ≤ 2*j.val at h'
        dsimp [k] at hj
        omega
      have hm := earlyPrefix p q p' q' (r i) (r (subRank j)) (split.symm.trans s') earlier
      intro hq
      exact pd.disjoint hm (List.mem_cons.mpr (Or.inr hq))
  have included : q.toFinset ∩ images r ⊆ images r \ prior := by
    intro z hz
    obtain ⟨hz,hS⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_sdiff.mpr ⟨hS,fun he => pOutside z he (List.mem_toFinset.mp hz)⟩
  have h := Finset.card_le_card included
  rw [Finset.card_sdiff_of_subset psub,imageCard,pcard] at h
  have h' := Finset.card_le_card psub
  rw [imageCard,pcard] at h'
  change _ + (k+1) ≤ m
  omega

private theorem listCardLE (s : List V) : s.toFinset.card ≤ s.length := by
  exact List.toFinset_card_le s

private theorem trim {D P S : Finset V}
    (h : ∀ z ∈ D, z ∈ P ∨ z ∈ S) : D.card ≤ P.card+S.card := by
  calc
    D.card ≤ (P ∪ S).card := Finset.card_le_card (fun z hz => Finset.mem_union.mpr (h z hz))
    _ ≤ P.card+S.card := Finset.card_union_le _ _

private theorem appendMemLeft {U : Type*} {x : U} {l r : List U} (h : x ∈ l) :
    x ∈ l++r := List.mem_append.mpr (Or.inl h)

private theorem appendMemRight {U : Type*} {x : U} {l r : List U} (h : x ∈ r) :
    x ∈ l++r := List.mem_append.mpr (Or.inr h)

/-- Actual mixed-core seats and available signed pools in disjoint regions.
    With an aligned incoming unit, these are precisely the allocator quotas. -/
theorem mixed_core_median_pools (T : Tournament A) (host : Finset V) (I O a b : ℕ)
    (ha : 0 < a) (size : host.card = 2*I+2*(a+b)+2*O) :
    ∃ c : V, ∃ s : Fin a ↪ V, ∃ t : Fin b ↪ V, ∃ L R : Finset V,
      c ∈ host ∧ (∀ i, s i ∈ host ∧ A (s i) c) ∧
      (∀ i, t i ∈ host ∧ A c (t i)) ∧
      (∀ i j, s i ≠ t j) ∧ L ⊆ host ∧ R ⊆ host ∧ Disjoint L R ∧
      c ∉ L ∧ c ∉ R ∧ (∀ i, s i ∉ L ∧ s i ∉ R) ∧
      (∀ i, t i ∉ L ∧ t i ∉ R) ∧
      I ≤ (inPool A L c).card ∧ O ≤ (outPool A R c).card ∧
      (∀ i, I ≤ (inPool A L (s i)).card) ∧
      (∀ i, O ≤ (outPool A R (t i)).card) ∧
      (∀ i, O ≤ (outPool A R (s i)).card+i.val) ∧
      (∀ i, I ≤ (inPool A L (t i)).card+i.val+1) := by
  classical
  obtain ⟨F,perm⟩ := exists_frame A host (2*(a+b)) (2*I) (2*O) size
  obtain ⟨c,bef,aft,s,t,ms,bl,al,sm,tm⟩ := median_middle_both_deadlines A T F ha
  let l := F.left ++ bef
  let r := aft ++ F.right
  have whole : F.left ++ (F.middle ++ F.right) = l ++ c :: r := by
    simp only [ms,l,r,List.append_assoc,List.cons_append]
  have md : (bef ++ c :: aft).Nodup := ms ▸ F.simple.of_append_right.of_append_left
  have bnd := md.of_append_left
  have and' := md.of_append_right.of_cons
  have allNd : (l ++ c :: r).Nodup := whole ▸ F.simple
  have lNd := allNd.of_append_left
  have rNd := allNd.of_append_right.of_cons
  have allOpt : MaxForward A (l ++ c :: r) := whole ▸ F.optimal
  have cAway := (List.nodup_middle.mp allNd).notMem
  have szL : l.length = 2*I+(2*a-1) := by simp [l,F.lLength,bl]
  have szR : r.length = 2*b+2*O := by simp [r,F.rLength,al]
  have toHost (z : V) (hz : z ∈ l ++ c :: r) : z ∈ host :=
    Finset.mem_toList.mp (perm.mem_iff.mp (whole.symm ▸ hz))
  have sl (i : Fin a) : ∃ p q, bef = p ++ s i :: q ∧ q.length ≤ 2*i.val :=
    dropSplit bef (s i) i.val (sm i).1
  have tr (i : Fin b) : ∃ p q, aft = p ++ t i :: q ∧ p.length ≤ 2*i.val :=
    takeSplit aft (t i) i.val (tm i).1
  have sb (i : Fin a) : s i ∈ bef := by
    obtain ⟨p,q,eq,_⟩ := sl i
    rw [eq]
    exact appendMemRight (List.mem_cons.mpr (Or.inl rfl))
  have ta (i : Fin b) : t i ∈ aft := by
    obtain ⟨p,q,eq,_⟩ := tr i
    rw [eq]
    exact appendMemRight (List.mem_cons.mpr (Or.inl rfl))
  let S := images s
  let U := images t
  let L := l.toFinset \ S
  let R := r.toFinset \ U
  have Scard : S.card = a := imageCard s
  have Ucard : U.card = b := imageCard t
  have smem (z : V) (hz : z ∈ S) : z ∈ bef := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact sb i
  have tmem (z : V) (hz : z ∈ U) : z ∈ aft := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact ta i
  have leftMem (x z : V) (hz : z ∈ l) (arc : A z x) :
      z ∈ inPool A L x ∨ z ∈ S := by
    by_cases hs : z ∈ S
    · exact Or.inr hs
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr hz,hs⟩,arc⟩)
  have rightMem (x z : V) (hz : z ∈ r) (arc : A x z) :
      z ∈ outPool A R x ∨ z ∈ U := by
    by_cases hu : z ∈ U
    · exact Or.inr hu
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr hz,hu⟩,arc⟩)
  have inC : I ≤ (inPool A L c).card := by
    have opt : MaxForward A ([] ++ ((l++[c])++r)) := by
      simpa only [List.nil_append,List.append_assoc,List.singleton_append] using allOpt
    have hnc : c ∉ l := fun he => cAway (appendMemLeft he)
    have feedback := maxForward_last A T c l hnc
      (maxForward_interval A [] (l++[c]) r opt)
    rw [← inCard A c l lNd,szL] at feedback
    have h := trim (D := inPool A l.toFinset c) (P := inPool A L c) (S := S)
      (fun z hz => leftMem c z (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
        (Finset.mem_filter.mp hz).2)
    rw [Scard] at h
    omega
  have outC : O ≤ (outPool A R c).card := by
    have opt : MaxForward A (l++((c::r)++[])) := by
      simpa only [List.append_nil] using allOpt
    have hnc : c ∉ r := fun he => cAway (appendMemRight he)
    have feedback := maxForward_first A T c r hnc
      (maxForward_interval A l (c::r) [] opt)
    rw [← outCard A c r rNd,szR] at feedback
    have h := trim (D := outPool A r.toFinset c) (P := outPool A R c) (S := U)
      (fun z hz => rightMem c z (List.mem_toFinset.mp (Finset.mem_filter.mp hz).1)
        (Finset.mem_filter.mp hz).2)
    rw [Ucard] at h
    omega
  have inS (i : Fin a) : I ≤ (inPool A L (s i)).card := by
    obtain ⟨p,q,hs,hq⟩ := sl i
    have revEq : bef.reverse = q.reverse ++ s i :: p.reverse := by
      simp [hs,List.reverse_append,List.reverse_cons,List.append_assoc]
    have revDl (j : Fin a) : ∃ p q, bef.reverse = p ++ s j :: q ∧ p.length ≤ 2*j.val := by
      obtain ⟨p',q',hs',hq'⟩ := sl j
      refine ⟨q'.reverse,p'.reverse,?_,by simpa using hq'⟩
      simp [hs',List.reverse_append,List.reverse_cons,List.append_assoc]
    have loss := mixed_ranked_tail_loss s bef.reverse (List.nodup_reverse.mpr bnd) revDl i
      q.reverse p.reverse revEq (by simpa using hq)
    have same : p.reverse.toFinset = p.toFinset := by
      ext z
      simp
    rw [same,List.length_reverse] at loss
    change (p.toFinset ∩ S).card + (q.length / 2 + 1) ≤ a at loss
    let pre := F.left ++ p
    have leq : l = pre ++ s i :: q := by
      simp only [l,pre,hs,List.append_assoc]
    have opt : MaxForward A ([] ++ ((pre++[s i])++(q++c::r))) := by
      simpa only [leq,List.nil_append,List.append_assoc,List.cons_append,
        List.singleton_append] using allOpt
    have nd := leq ▸ lNd
    have no : s i ∉ pre := fun e =>
      nd.disjoint e (List.mem_cons.mpr (Or.inl rfl))
    have feedback := maxForward_last A T (s i) pre no
      (maxForward_interval A [] (pre++[s i]) (q++c::r) opt)
    rw [← inCard A (s i) pre nd.of_append_left] at feedback
    have preLen : pre.length = 2*I+p.length := by simp [pre,F.lLength]
    rw [preLen] at feedback
    have h := trim (D := inPool A pre.toFinset (s i)) (P := inPool A L (s i))
      (S := p.toFinset ∩ S) (by
        intro z hz
        obtain ⟨hm,hA⟩ := Finset.mem_filter.mp hz
        have hpre := List.mem_toFinset.mp hm
        have hl : z ∈ l := by
          rw [leq]
          exact appendMemLeft hpre
        rcases leftMem (s i) z hl hA with hh | hh
        · exact Or.inl hh
        · apply Or.inr
          refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ?_,hh⟩
          rcases List.mem_append.mp hpre with le | hp
          · exact (F.simple.disjoint le
              (appendMemLeft (ms.symm ▸ appendMemLeft (smem z hh)))).elim
          · exact hp)
    have lens := congrArg List.length hs
    rw [bl,List.length_append,List.length_cons] at lens
    omega
  have outT (i : Fin b) : O ≤ (outPool A R (t i)).card := by
    obtain ⟨p,q,hs,hp⟩ := tr i
    have loss := mixed_ranked_tail_loss t aft and' tr i p q hs hp
    change (q.toFinset ∩ U).card + (p.length / 2 + 1) ≤ b at loss
    let tail := q++F.right
    have req : r = p ++ t i :: tail := by
      simp only [r,tail,hs,List.append_assoc,List.cons_append]
    have opt : MaxForward A ((l++c::p) ++ ((t i::tail)++[])) := by
      simpa only [req,List.append_nil,List.append_assoc,List.cons_append] using allOpt
    have nd := req ▸ rNd
    have feedback := maxForward_first A T (t i) tail nd.of_append_right.notMem
      (maxForward_interval A (l++c::p) (t i::tail) [] opt)
    rw [← outCard A (t i) tail nd.of_append_right.of_cons] at feedback
    have tailLen : tail.length = q.length+2*O := by simp [tail,F.rLength]
    rw [tailLen] at feedback
    have h := trim (D := outPool A tail.toFinset (t i)) (P := outPool A R (t i))
      (S := q.toFinset ∩ U) (by
        intro z hz
        obtain ⟨hm,hA⟩ := Finset.mem_filter.mp hz
        have ht := List.mem_toFinset.mp hm
        have hr : z ∈ r := by
          rw [req]
          exact appendMemRight (List.mem_cons.mpr (Or.inr ht))
        rcases rightMem (t i) z hr hA with hh | hh
        · exact Or.inl hh
        · apply Or.inr
          refine Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ?_,hh⟩
          rcases List.mem_append.mp ht with hq | rz
          · exact hq
          · exact (F.simple.of_append_right.disjoint
              (ms.symm ▸ appendMemRight (List.mem_cons.mpr (Or.inr (tmem z hh)))) rz).elim)
    have lens := congrArg List.length hs
    rw [al,List.length_append,List.length_cons] at lens
    omega
  have outS (i : Fin a) : O ≤ (outPool A R (s i)).card+i.val := by
    obtain ⟨p,q,hs,hq⟩ := sl i
    let pre := F.left ++ p
    let lost := q++[c]
    let tail := lost++r
    have split : l ++ c :: r = pre ++ s i :: tail := by
      simp only [l,pre,tail,lost,hs,List.append_assoc,List.cons_append,List.singleton_append,
        List.nil_append]
    have nd := split ▸ allNd
    have opt : MaxForward A (pre++((s i::tail)++[])) := by
      simpa only [split,List.append_nil] using allOpt
    have feedback := maxForward_first A T (s i) tail nd.of_append_right.notMem
      (maxForward_interval A pre (s i::tail) [] opt)
    rw [← outCard A (s i) tail nd.of_append_right.of_cons] at feedback
    have tailLen : tail.length = q.length+1+2*b+2*O := by
      simp only [tail,lost,List.length_append,List.length_singleton,szR]
      omega
    rw [tailLen] at feedback
    have h := trim (D := outPool A tail.toFinset (s i)) (P := outPool A R (s i))
      (S := lost.toFinset ∪ U) (by
        intro z hz
        obtain ⟨hm,hA⟩ := Finset.mem_filter.mp hz
        rcases List.mem_append.mp (List.mem_toFinset.mp hm) with hq | hR
        · exact Or.inr (Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hq)))
        · rcases rightMem (s i) z hR hA with hR | hu
          · exact Or.inl hR
          · exact Or.inr (Finset.mem_union.mpr (Or.inr hu)))
    have hbad : (lost.toFinset ∪ U).card ≤ q.length+1+b := by
      have bound := Finset.card_union_le lost.toFinset U
      rw [Ucard] at bound
      have len := listCardLE lost
      have hlen : lost.length = q.length+1 := by
        simp only [lost,List.length_append,List.length_singleton]
      rw [hlen] at len
      omega
    omega
  have inT (i : Fin b) : I ≤ (inPool A L (t i)).card+i.val+1 := by
    obtain ⟨p,q,hs,hp⟩ := tr i
    let lost := c::p
    let pre := l++lost
    let tail := q++F.right
    have split : l ++ c :: r = pre ++ t i :: tail := by
      simp only [r,lost,pre,tail,hs,List.append_assoc,List.cons_append]
    have nd := split ▸ allNd
    have hnc : t i ∉ pre := fun h =>
      nd.disjoint h (List.mem_cons.mpr (Or.inl rfl))
    have opt : MaxForward A ([]++((pre++[t i])++tail)) := by
      simpa only [split,List.nil_append,List.append_assoc,List.singleton_append] using allOpt
    have feedback := maxForward_last A T (t i) pre hnc
      (maxForward_interval A [] (pre++[t i]) tail opt)
    rw [← inCard A (t i) pre nd.of_append_left] at feedback
    have preLen : pre.length = 2*I+2*a+p.length := by
      simp only [pre,lost,List.length_append,List.length_cons,szL]
      omega
    rw [preLen] at feedback
    have h := trim (D := inPool A pre.toFinset (t i)) (P := inPool A L (t i))
      (S := S ∪ lost.toFinset) (by
        intro z hz
        obtain ⟨hm,hA⟩ := Finset.mem_filter.mp hz
        rcases List.mem_append.mp (List.mem_toFinset.mp hm) with hL | hp
        · rcases leftMem (t i) z hL hA with hL | hh
          · exact Or.inl hL
          · exact Or.inr (Finset.mem_union.mpr (Or.inl hh))
        · exact Or.inr (Finset.mem_union.mpr (Or.inr (List.mem_toFinset.mpr hp))))
    have hbad : (S ∪ lost.toFinset).card ≤ a+(p.length+1) := by
      have bound := Finset.card_union_le S lost.toFinset
      rw [Scard] at bound
      have len := listCardLE lost
      have hlen : lost.length = p.length+1 := by
        simp only [lost,List.length_cons]
      rw [hlen] at len
      omega
    omega
  have sL (i : Fin a) : s i ∈ l := appendMemRight (sb i)
  have tR (i : Fin b) : t i ∈ r := appendMemLeft (ta i)
  have hL : L ⊆ host := fun z hz => toHost z (appendMemLeft
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1))
  have hR : R ⊆ host := fun z hz => toHost z (appendMemRight
    (List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1))))
  have lFree (z : V) (hz : z ∈ L) : z ∈ l :=
    List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1
  have rFree (z : V) (hz : z ∈ R) : z ∈ r :=
    List.mem_toFinset.mp (Finset.mem_sdiff.mp hz).1
  have apart (z : V) (hz : z ∈ l) (hr : z ∈ r) : False :=
    allNd.disjoint hz (List.mem_cons.mpr (Or.inr hr))
  refine ⟨c,s,t,L,R,toHost c (appendMemRight (List.mem_cons.mpr (Or.inl rfl))),
    (fun i => ⟨toHost _ (appendMemLeft (sL i)),(sm i).2⟩),
    (fun i => ⟨toHost _ (appendMemRight (List.mem_cons.mpr (Or.inr (tR i)))),(tm i).2⟩),
    (fun i j e => apart _ (sL i) (e.symm ▸ tR j)),hL,hR,?_,?_,?_,?_,?_,inC,outC,inS,outT,outS,inT⟩
  · exact Finset.disjoint_left.mpr (fun z hz hw => apart _ (lFree z hz) (rFree z hw))
  · exact fun h => cAway (appendMemLeft (lFree c h))
  · exact fun h => cAway (appendMemRight (rFree c h))
  · intro i
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (rankMem s i),
      fun h => apart _ (sL i) (rFree _ h)⟩
  · intro i
    exact ⟨fun h => apart _ (lFree _ h) (tR i),
      fun h => (Finset.mem_sdiff.mp h).2 (rankMem t i)⟩

#print axioms Sumner.DiameterFour.mixed_ranked_tail_loss
#print axioms Sumner.DiameterFour.mixed_core_median_pools

end Sumner.DiameterFour
