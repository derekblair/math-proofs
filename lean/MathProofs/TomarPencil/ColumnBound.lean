import MathProofs.TomarPencil.AlignedLinks
import MathProofs.TomarPencil.ColumnWeights

/-! Apply the finite charge test to one aligned triple. -/
namespace TomarPencil.Board.Frame
open Finset Columns
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {T : Test}
variable (F : B.Frame T) {x y a b c d : P} {l m n : L}

theorem endpoint (hl : l ∈ B.incident x F.p) (hx : x ∈ F.U) :
    ∃ a ∈ B.Z, a ∉ F.U ∧ B.ends l = {x,a} := by
  obtain ⟨hl,k⟩ := mem_filter.mp hl
  obtain ⟨j,s,v⟩ := F.h.valid.edge _ _ hl
  obtain ⟨a,ha,ne⟩ := exists_mem_ne (show 1 < (B.ends l).card by omega) x
  exact ⟨a,s ha,v x k a ha ne.symm _ F.u hx,F.h.valid.ends_eq hl k ha ne.symm⟩

theorem small (hl : l ∈ B.grid F.p) (e : B.ends l = {x,a})
    (hx : F.mark x = base) (ne : x ≠ a) : T.forced (F.mark a) = false := by
  by_contra! t
  have k := F.forced hl (x := a) (y := x) (by simp [e]) (by simp [e]) ne.symm
    (Bool.eq_true_of_not_eq_false t)
  rw [hx] at k
  contradiction

theorem aligned_bound (ht : T ∈ tests) (hx : x ∈ F.U) (hy : y ∈ F.U)
    (ne : x ≠ y) (vx : F.mark x = base) (vy : F.mark y = base)
    (X : B.Diagonal F.p (B.incident x F.p)) (Y : B.Diagonal F.p (B.incident y F.p))
    (sep : Disjoint (B.incident x F.p) (B.incident y F.p))
    (hl : l ∈ B.incident x F.p) (hm : m ∈ B.incident y F.p)
    (hn : n ∈ B.grid F.p \ (B.incident x F.p ∪ B.incident y F.p))
    (lm : Disjoint (B.posts l) (B.posts m)) (ln : Disjoint (B.posts l) (B.posts n))
    (mn : Disjoint (B.posts m) (B.posts n)) :
    F.charge l + F.charge m + F.charge n ≤ T.limit := by
  obtain ⟨a,ha,ua,ea⟩ := F.endpoint hl hx
  obtain ⟨b,hb,ub,eb⟩ := F.endpoint hm hy
  have xa : x ≠ a := by rintro rfl; contradiction
  have yb : y ≠ b := by rintro rfl; contradiction
  obtain ⟨gn,nn⟩ := mem_sdiff.mp hn
  have nx : x ∉ B.ends n := fun k => nn (mem_union_left _ (mem_filter.mpr ⟨gn,k⟩))
  have ny : y ∉ B.ends n := fun k => nn (mem_union_right _ (mem_filter.mpr ⟨gn,k⟩))
  obtain ⟨cc,sub,cross⟩ := F.h.valid.edge _ _ gn
  obtain ⟨c,d,cd,ec⟩ := card_eq_two.mp cc
  have nc : c ∈ B.ends n := by simp [ec]
  have nd : d ∈ B.ends n := by simp [ec]
  have marks (z) (hz : z ∈ B.ends n) : F.mark z ∈ T.free :=
    F.free hx hy ne vx vy (sub hz) (fun e => nx (e.symm ▸ hz)) (fun e => ny (e.symm ▸ hz))
  have idx (s) (hs : s ∈ B.ends n) (t) (ht : t ∈ B.ends n) (n : s ≠ t) :
      F.idx s ≠ F.idx t := F.indices (sub hs) (sub ht) (cross _ hs _ ht n)
  suffices adm : T.admits (F.mark a) (F.mark b) (F.mark c) (F.mark d) by
    have limit := le_of_not_gt (fun h => (verified T ht).2.2 _ (F.rest ha ua) _ (F.rest hb ub)
      _ (marks c nc) _ (marks d nd) h adm)
    simp only [charge,ea,eb,ec,sum_insert,mem_singleton,xa,yb,cd,not_false_eq_true,
      sum_singleton,vx,vy,Test.limit]
    omega
  refine ⟨idx _ nc _ nd cd,F.small (X.sub hl) ea vx xa,F.small (Y.sub hm) eb vy yb,
    F.forced gn nc nd cd,F.forced gn nd nc cd.symm,?_⟩
  have ab0 : B.link l m = 0 → a = b := by
    intro h
    have k := (link_zero lm).mp h
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp k
    rw [ea,mem_insert,mem_singleton] at u
    rw [eb,mem_insert,mem_singleton] at v
    rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> first | contradiction | rfl
  have ac0 : B.link l n = 0 → a ∈ B.ends n := by
    intro h
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp ((link_zero ln).mp h)
    rw [ea,mem_insert,mem_singleton] at u
    rcases u with rfl|rfl <;> first | contradiction | exact v
  have bc0 : B.link m n = 0 → b ∈ B.ends n := by
    intro h
    obtain ⟨z,u,v⟩ := not_disjoint_iff.mp ((link_zero mn).mp h)
    rw [eb,mem_insert,mem_singleton] at u
    rcases u with rfl|rfl <;> first | contradiction | exact v
  have inside (z) (k : z ∈ B.ends n) : F.mark z = F.mark c ∨ F.mark z = F.mark d := by
    rw [ec,mem_insert,mem_singleton] at k
    exact k.imp (congrArg _) (congrArg _)
  obtain ⟨C⟩ := F.h.colors F.p
  obtain ⟨pq,pr,qr⟩ := F.diff
  have u := C.tight F.h pq pr qr X Y sep hl hm hn lm ln
  have v := C.tight F.h pr pq qr.symm X Y sep hl hm hn lm ln
  have hn' : n ∈ B.grid F.p \ (B.incident y F.p ∪ B.incident x F.p) := by
    rw [union_comm]; exact hn
  have w := C.tight F.h pq pr qr Y X sep.symm hm hl hn' lm.symm mn
  have z := C.tight F.h pr pq qr.symm Y X sep.symm hm hl hn' lm.symm mn
  have i := C.lower gn (X.sub hl) (Y.sub hm) (fun e => disjoint_left.mp sep (e ▸ hl) hm) pq pr qr
  have j := C.lower gn (X.sub hl) (Y.sub hm) (fun e => disjoint_left.mp sep (e ▸ hl) hm) pr pq qr.symm
  have low (t) (ht : t ∈ F.U) (e : F.mark t = base) :
      B.deficit F.q t = 1 ∧ B.deficit F.r t = 2 := by
    have s := (F.digits ((F.h.valid.part _ F.u).2 ht)).2
    rw [e] at s
    exact ⟨s.1.symm,s.2.symm⟩
  obtain ⟨x1,x2⟩ := low _ hx vx
  obtain ⟨y1,y2⟩ := low _ hy vy
  rw [ea,sum_insert (by simp [xa]),sum_singleton,x1,← (F.digits ha).2.1] at u
  rw [ea,sum_insert (by simp [xa]),sum_singleton,x2,← (F.digits ha).2.2] at v
  rw [eb,sum_insert (by simp [yb]),sum_singleton,y1,← (F.digits hb).2.1,C.symm F.r m l] at w
  rw [eb,sum_insert (by simp [yb]),sum_singleton,y2,← (F.digits hb).2.2,C.symm F.q m l] at z
  rw [ec,sum_insert (by simp [cd]),sum_singleton,← (F.digits (sub nc)).2.1,
    ← (F.digits (sub nd)).2.1,C.symm F.r n l,C.symm F.r n m] at i
  rw [ec,sum_insert (by simp [cd]),sum_singleton,← (F.digits (sub nc)).2.2,
    ← (F.digits (sub nd)).2.2,C.symm F.q n l,C.symm F.q n m] at j
  have ab := C.total F.h (X.sub hl) pq pr qr (Y.sub hm)
  have ac := C.total F.h (X.sub hl) pq pr qr gn
  have bc := C.total F.h (Y.sub hm) pq pr qr gn
  have fits (s) (r : red s = C.count F.r l m) (t : blue s = C.count F.q l m)
      (k : s = 0 ↔ B.link l m = 0) : fit (F.mark a) (F.mark b) (F.mark c) (F.mark d) s := by
    refine fit_of_counts r t (fun h => congrArg _ (ab0 (k.mp h)))
      (fun h => inside a (ac0 (ac.symm.trans h))) (fun h => inside b (bc0 (bc.symm.trans h)))
      ?_ u v w z (le_trans (le_of_eq ac) (B.link_bound _ _))
      (le_trans (le_of_eq bc) (B.link_bound _ _)) i j
    intro ns f g
    apply idx _ (ac0 (ac.symm.trans f)) _ (bc0 (bc.symm.trans g))
    intro eq
    apply ns
    apply k.mpr
    apply (link_zero lm).mpr
    exact not_disjoint_iff.mpr ⟨a,by simp [ea],by simp [eb,eq]⟩
  have small := B.link_bound l m
  rcases (show B.link l m = 0 ∨ C.count F.r l m = 1 ∨ C.count F.q l m = 1 by omega)
    with f|f|f
  · exact Or.inl (fits 0 (by simp [red]; omega) (by simp [blue]; omega) (by simp [f]))
  · exact Or.inr (Or.inl (fits 1 f.symm (by simp [blue]; omega) (by omega)))
  exact Or.inr (Or.inr (fits 2 (by simp [red]; omega) f.symm (by omega)))

end TomarPencil.Board.Frame
