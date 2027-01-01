import MathProofs.HasseJump.PairProjectionObstructions
import MathProofs.HasseJump.PairProjectionPack

/-! # Listing the obstructions on the numbered order

All rows have four entries. The directed path of length two uses its
last vertex twice. The other pattern is an alternating path.
-/

namespace HasseJump.PairProjection.Intrinsic
open HasseTreedepth Param Finset

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def row (q : Quad) := [q.1,q.2.1,q.2.2.1,q.2.2.2]

private def badBit (P : Poset) (q : Quad) :=
  let edge := isCoverB (rowsOf P.code.lt) P.code.N
  let (x,y,z,w) := q
  edge x y && ((edge y z && decide (z = w)) ||
    ((edge z y && edge z w) && (!decide (x = z) && !decide (y = w))))

def patterns (P : Poset) :=
  let l := List.range P.code.N
  ((l ×ˢ (l ×ˢ (l ×ˢ l))).filter (badBit P)).map row

variable (P : Poset)

private def Bad (x y z w : Fin P.code.N) :=
  let R := Covers P.code.rel
  R x y ∧ ((R y z ∧ z = w) ∨ ((R z y ∧ R z w) ∧ x ≠ z ∧ y ≠ w))

private theorem badBit_iff (x y z w : Fin P.code.N) :
    badBit P (x.val,y.val,z.val,w.val) = true ↔ Bad P x y z w := by
  simp only [badBit,Bad,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    isCoverB_eq P.code x.isLt y.isLt,isCoverB_eq P.code y.isLt z.isLt,isCoverB_eq P.code z.isLt y.isLt,
    isCoverB_eq P.code z.isLt w.isLt,decide_eq_true_eq,decide_eq_false_iff_not,Fin.val_inj]

private theorem mem_patterns (r : List ℕ) :
    r ∈ patterns P ↔ ∃ x y z w : Fin P.code.N, Bad P x y z w ∧
      [x.val,y.val,z.val,w.val] = r := by
  constructor
  · rintro h
    obtain ⟨⟨x,y,z,w⟩,m,e⟩ := List.mem_map.mp h
    obtain ⟨mem,t⟩ := List.mem_filter.mp m
    simp only [List.mem_product,List.mem_range] at mem
    obtain ⟨a,b,c,d⟩ := mem
    exact ⟨⟨x,a⟩,⟨y,b⟩,⟨z,c⟩,⟨w,d⟩,
      (badBit_iff P ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ ⟨w,d⟩).mp t,e⟩
  · rintro ⟨x,y,z,w,h,rfl⟩
    refine List.mem_map.mpr ⟨(x.val,y.val,z.val,w.val),List.mem_filter.mpr
      ⟨?_,(badBit_iff P x y z w).mpr h⟩,rfl⟩
    simp only [List.mem_product,List.mem_range]
    exact ⟨x.isLt,y.isLt,z.isLt,w.isLt⟩

theorem pattern_size (r : List ℕ) (h : r ∈ patterns P) :
    r.length = 4 ∧ ∀ i ∈ r, i < P.code.N := by
  obtain ⟨x,y,z,w,_,rfl⟩ := (mem_patterns P r).mp h
  exact ⟨rfl,by simp⟩

private theorem names (A : Finset (Fin P.code.N)) (x : Fin P.code.N) :
    x.val ∈ A.image Fin.val ↔ x ∈ A := by
  simp only [mem_image,Fin.val_inj,exists_eq_right]

theorem hits_iff (A : Finset (Fin P.code.N)) :
    (∀ r ∈ patterns P, ∃ i ∈ r, i ∈ A.image Fin.val) ↔ Fits P A := by
  have meets (x y z w : Fin P.code.N) :
      (∃ i ∈ [x.val,y.val,z.val,w.val], i ∈ A.image Fin.val) ↔
      x ∈ A ∨ y ∈ A ∨ z ∈ A ∨ w ∈ A := by
    constructor
    · rintro ⟨i,hi,m⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact .inl ((names P A x).mp m)
      · exact .inr (.inl ((names P A y).mp m))
      · exact .inr (.inr (.inl ((names P A z).mp m)))
      · exact .inr (.inr (.inr ((names P A w).mp m)))
    · rintro (h | h | h | h)
      · exact ⟨x.val,by simp,(names P A x).mpr h⟩
      · exact ⟨y.val,by simp,(names P A y).mpr h⟩
      · exact ⟨z.val,by simp,(names P A z).mpr h⟩
      · exact ⟨w.val,by simp,(names P A w).mpr h⟩
  have characterize := fits_iff P A
  dsimp only at characterize
  rw [characterize]
  constructor
  · intro h
    have hit (x y z w) (b : Bad P x y z w) := (meets x y z w).mp
      (h _ ((mem_patterns P _).mpr ⟨x,y,z,w,b,rfl⟩))
    constructor
    · intro x y z xy yz
      have t := hit x y z z ⟨xy.2.2,.inl ⟨yz.2.2,rfl⟩⟩
      exact ((t.resolve_left xy.1).resolve_left xy.2.1).elim yz.2.1 yz.2.1
    · intro x y z w xy zy zw
      by_cases a : x = z
      · exact .inl a
      by_cases b : y = w
      · exact .inr b
      have t := hit x y z w ⟨xy.2.2,.inr ⟨⟨zy.2.2,zw.2.2⟩,a,b⟩⟩
      exact (((t.resolve_left xy.1).resolve_left xy.2.1).elim zw.1 zw.2.1).elim
  · rintro ⟨flat,fork⟩ r m
    obtain ⟨x,y,z,w,b,rfl⟩ := (mem_patterns P r).mp m
    apply (meets x y z w).mpr
    by_contra! out
    obtain ⟨hx,hy,hz,hw⟩ := out
    rcases b with ⟨xy,⟨yz,_⟩ | ⟨⟨zy,zw⟩,a,c⟩⟩
    · exact flat x y z ⟨hx,hy,xy⟩ ⟨hy,hz,yz⟩
    · exact (fork x y z w ⟨hx,hy,xy⟩ ⟨hz,hy,zy⟩ ⟨hz,hw,zw⟩).elim a c

theorem pts_patterns {M : CostModel} : PTS M patterns := by
  have l : PTS M fun P : Poset => List.range P.code.N :=
    PTS.range' (pts_posetCode.comp pts_N)
  have p : PTS M fun a : Poset × Quad => a.1.code := PTS.fst.comp pts_posetCode
  have x : PTS M fun a : Poset × Quad => a.2.1 := PTS.snd.fst'
  have y : PTS M fun a : Poset × Quad => a.2.2.1 := PTS.snd.snd'.fst'
  have z : PTS M fun a : Poset × Quad => a.2.2.2.1 := PTS.snd.snd'.snd'.fst'
  have w : PTS M fun a : Poset × Quad => a.2.2.2.2 := PTS.snd.snd'.snd'.snd'
  have check : PTS M fun a : Poset × Quad => badBit a.1 a.2 :=
    ((p.pair (x.pair y)).comp pts_isCoverB).and'
      ((((p.pair (y.pair z)).comp pts_isCoverB).and' (PTS.eq' z w)).or'
        ((((p.pair (z.pair y)).comp pts_isCoverB).and' ((p.pair (z.pair w)).comp pts_isCoverB)).and'
          ((PTS.eq' x z).not'.and' (PTS.eq' y w).not')))
  have line : PTS M row :=
    PTS.fst.cons' (PTS.snd.fst'.cons' (PTS.snd.snd'.fst'.cons'
      (PTS.snd.snd'.snd'.cons' (PTS.const []))))
  exact (PTS.filter₂ (P := badBit) (l.product' (l.product' (l.product' l))) check).comp
    (PTS.map' line)

end HasseJump.PairProjection.Intrinsic
