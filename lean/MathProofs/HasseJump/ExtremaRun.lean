import MathProofs.HasseJump.ExtremaShadow

/-! # Bottom-up evaluation of a supplied directed expression -/
namespace HasseJump.Extrema
open Finset Sheets Clique
open scoped Classical
noncomputable section

variable {V K : Type} [DecidableEq V] [DecidableEq K] [Fintype V] [Nonempty V] [Nonempty K]

def expose (t : Term V K) (b : Bool) (P : Measure (Ink K)) :=
  read (record (pins t.verts (ink t b)) (Fintype.card V) P)

def repaint (A : Finset V) (c : V → Ink K) (q : Ink K → Ink K) (P : Measure (Ink K)) :
    Measure (Ink K) :=
  fun k => P fun s => k (paint (pins A c) (pins A (q ∘ c)) q s)

def combine (l r : Term V K) (b : Bool) (P Q : Measure (Ink K)) : Measure (Ink K) :=
  repaint (l.verts ∪ r.verts) (banks l r) (shift b)
    (fork (pins l.verts (ink l false)) (pins r.verts (ink r true)) P Q)

theorem combine_total {l r : Term V K} (h : (Term.fork l r).Valid) (F : Later K) (b : Bool) :
    combine l r b (total l.verts (ink l false) (active l F))
      (total r.verts (ink r true) (active r F)) =
    total (Term.fork l r).verts (ink (.fork l r) b) (active (.fork l r) F) := by
  rw [combine,← pins_eq (banks_left l r),← pins_eq (banks_right h),
    ← total_eq (banks_left l r),← total_eq (banks_right h),
    ← fork_total (banks_sep h) (active_ends l F) (active_ends r F),
    active_fork h,banks_color,Term.verts]
  exact (paint_total _ _ _ _).symm

/-- Only empty and singleton terms use the defining integral. At a
larger term each immediate child is read from its finite table. -/
def build : Term V K → Later K → Bool → Measure (Ink K)
  | .empty i, F, b =>
    total (Term.empty (V := V) i).verts (ink (.empty i) b) (active (.empty i) F)
  | .leaf x i, F, b =>
    total {x} (ink (.leaf x i) b) (active (.leaf x i) F)
  | .fork l r, F, b =>
    combine l r b (expose l false (build l F false)) (expose r true (build r F true))
  | .paint i j t, F, b =>
    repaint t.verts (ink t b) (rename i j)
      (expose t b (build t (pull F (Term.recode i j)) b))
  | .link i j t, F, b =>
    let P := expose t b (build t (shadow F i j) b)
    if F i j then P else fun k => P (connect (pins t.verts (ink t b)) (b,i) (b,j) k)

omit [Nonempty K] in
theorem expose_total (t : Term V K) (b : Bool) (E : Arcs V) :
    expose t b (total t.verts (ink t b) E) = total t.verts (ink t b) E :=
  read_total _ _ _

theorem build_total {t : Term V K} (h : t.Valid) (F : Later K) (b : Bool) :
    build t F b = total t.verts (ink t b) (active t F) := by
  induction t generalizing F b with
  | empty i => rw [build]
  | leaf x i => rw [build,Term.verts]
  | fork l r il ir =>
    rw [build,il h.1,ir h.2.1,expose_total,expose_total]
    exact combine_total h F b
  | paint i j t ih =>
    rw [build,ih h,expose_total,paint_color,active_paint,Term.verts]
    exact (paint_total _ _ _ _).symm
  | link i j t ih =>
    simp only [build,ih h.1,expose_total]
    have col : ink (.link i j t) b = ink t b := by
      funext x
      simp only [ink,Term.color]
    rw [col,Term.verts]
    by_cases z : F i j
    · rw [ite_eq_left z,shadow_skip t F z]
    · rw [ite_eq_right z,shadow_fill t b F z]
      exact (connect_total (shadow_fresh t b F i j)).symm

def table (t : Term V K) (F : Later K) (b : Bool) :=
  record (pins t.verts (ink t b)) (Fintype.card V) (build t F b)

theorem table_total {t : Term V K} (h : t.Valid) (F : Later K) (b : Bool) :
    read (table t F b) = total t.verts (ink t b) (active t F) := by
  rw [table,build_total h,read_total]

omit [Nonempty V] [Nonempty K] [Fintype V] in
theorem pins_bound [Fintype K] (t : Term V K) (b : Bool) :
    (pins t.verts (ink t b)).card ≤ 2 * Fintype.card K := by
  have lim : (t.verts.image (ink t b)).card ≤ Fintype.card K := by
    have e : ink t b = Prod.mk b ∘ t.color := rfl
    rw [e,← image_image]
    exact card_image_le.trans (card_le_univ _)
  rw [pins,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ lim

theorem table_length [Fintype K] (t : Term V K) (F : Later K) (b : Bool) :
    let p := 2 * Fintype.card K
    (table t F b).length ≤ (p+1)^p * 2^p * (Fintype.card V+1) := by
  have h := pins_bound t b
  unfold table
  apply (row_bound _ _ _).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul
  · exact (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _).trans
      (Nat.pow_le_pow_right (by omega) h)
  · exact Nat.pow_le_pow_right (by omega) h

theorem entry_bound {t : Term V K} (h : t.Valid) (F : Later K) (b : Bool)
    (r : Key (Ink K)) (z : ℤ) (m : (r,z) ∈ table t F b) :
    |z| ≤ ((t.verts.card : ℤ)+1)^t.verts.card := by
  rw [table,build_total h,record] at m
  obtain ⟨u,_,e⟩ := List.mem_map.mp m
  have a : u = r := congrArg Prod.fst e
  subst u
  have v : total t.verts (ink t b) (active t F) (test r) = z := congrArg Prod.snd e
  rw [← v]
  exact magnitude _ _ _ _

end
end HasseJump.Extrema
