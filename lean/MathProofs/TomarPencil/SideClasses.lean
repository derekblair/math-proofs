import MathProofs.TomarPencil.CliqueCover

/-! In a square, any two side coordinates specify a row. On any one
coordinate there is exactly one way to avoid both other coordinates
of a fixed row, if its own coordinate is also avoided. -/
namespace TomarPencil.TD.Skeleton.Selection
open Finset
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U V W X Y Z : Finset P} {D : Finset (Finset P)} {o x y : P}
  (Q : S.Selection U D o) {l m : L}

variable {n : L}

def sides := ({Q.V,Q.W,Q.X} : Finset (Finset P))

def Far (l m : L) : Prop := ∀ V ∈ Q.sides, V ∉ T.agreements l m

theorem side_col (i : V ∈ Q.sides) : V ∈ S.cols ∧ V ≠ U := by
  simp only [sides,mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl
  · exact ⟨Q.quad.v,Q.quad.uv.symm⟩
  · exact ⟨Q.quad.w,Q.quad.uw.symm⟩
  exact ⟨Q.quad.x,Q.quad.ux.symm⟩

theorem side_count (a : l ∈ Q.rows) (i : V ∈ Q.sides) (b : x ∈ V) (c : x ∈ T.symbols l) :
    T.freq Q.rows x = 3 := by
  have tag {C Y : Finset P} (v : C ∈ S.cols) (u : x ∈ C) (h : S.marksIn C Y l = 1) :
      x ∈ C ∩ Y := by
    rw [mark_symbol (Q.subset_rows a) v u c] at h
    exact mem_inter.mpr ⟨u,by by_contra j; simp [j] at h⟩
  obtain ⟨_,_,p,q,r⟩ := Q.mem_rows.mp a
  simp only [sides,mem_insert,mem_singleton] at i
  rcases i with rfl|rfl|rfl
  · exact Q.v_freq (tag Q.quad.v b p)
  · exact Q.w_freq (tag Q.quad.w b q)
  exact Q.x_freq (tag Q.quad.x b r)

theorem side_pair (a : l ∈ Q.rows) (b : m ∈ Q.rows)
    (v : V ∈ Q.sides) (w : W ∈ Q.sides) (ne : V ≠ W) :
    ∃ n ∈ Q.rows, V ∈ T.agreements l n ∧ W ∈ T.agreements m n := by
  have u := (Q.side_col v).1
  have t := (Q.side_col w).1
  have i := (mem_erase.mp u).2
  have j := (mem_erase.mp t).2
  obtain ⟨x,k,e⟩ := symbol_in (Q.subset_rows a) i
  obtain ⟨y,g,f⟩ := symbol_in (Q.subset_rows b) j
  obtain ⟨n,⟨r,s,h⟩,_⟩ := T.orthogonal _ i _ j ne _ k _ g
  refine ⟨n,Q.mem_rows.mpr ?_,agree_col i k e s,agree_col j g f h⟩
  have tag (C) (p : C ∈ Q.sides) (z : L) (hz : z ∈ Q.rows)
      (x) (k : x ∈ C) (g : x ∈ T.symbols z) (d : x ∈ T.symbols n) :
      (C = Q.V ∧ S.marksIn Q.V Q.I n = 1) ∨
      (C = Q.W ∧ S.marksIn Q.W Q.J n = 1) ∨
      (C = Q.X ∧ S.marksIn Q.X Q.H n = 1) := by
    have eq (Y : Finset P) : S.marksIn C Y n = S.marksIn C Y z := by
      rw [mark_symbol r (Q.side_col p).1 k d,mark_symbol (Q.subset_rows hz) (Q.side_col p).1 k g]
    obtain ⟨_,_,d₁,d₂,d₃⟩ := Q.mem_rows.mp hz
    simp only [sides,mem_insert,mem_singleton] at p
    rcases p with rfl|rfl|rfl
    · exact .inl ⟨rfl,(eq _).trans d₁⟩
    · exact .inr (.inl ⟨rfl,(eq _).trans d₂⟩)
    exact .inr (.inr ⟨rfl,(eq _).trans d₃⟩)
  have wx : S.marksIn Q.W Q.J n = 1 ∧ S.marksIn Q.X Q.H n = 1 → Q.inSquare n := by
    have p := Q.positions r
    have d₁ := Q.label_total r Q.i
    have d₂ := Q.label_total r Q.j
    have d₃ := Q.label_total r Q.h
    have u₀ : S.marksIn U Q.I n ≤ 1 := mark_bound Q.quad.u r
    simp only [inSquare,r,true_and]
    omega
  obtain ⟨vw,vx,_⟩ := Q.two_sides r
  have first := tag V v l a x k e s
  have second := tag W w m b y g f h
  rcases first with ⟨rfl,p⟩|⟨rfl,p⟩|⟨rfl,p⟩ <;>
    rcases second with ⟨rfl,q⟩|⟨rfl,q⟩|⟨rfl,q⟩ <;>
    first | exact (ne rfl).elim | exact vw ⟨p,q⟩ | exact vw ⟨q,p⟩ |
      exact vx ⟨p,q⟩ | exact vx ⟨q,p⟩ | exact wx ⟨p,q⟩ | exact wx ⟨q,p⟩

theorem far_symm (h : Q.Far l m) : Q.Far m l := by
  intro V v k
  obtain ⟨i,x,a,b,c⟩ := agrees k
  exact h _ v (agree_col i a c b)

theorem far_trans (a : l ∈ Q.rows) (b : m ∈ Q.rows) (c : n ∈ Q.rows)
    (f : Q.Far l m) (g : Q.Far l n) (ne : m ≠ n) : Q.Far m n := by
  intro V v h
  obtain ⟨i,x,k,p,q⟩ := agrees h
  have count := Q.side_count b v k p
  have two : (Q.sides.erase V).card = 2 := by
    rw [card_erase_of_mem v]
    simp [sides,Q.quad.vw,Q.quad.vx,Q.quad.wx]
  obtain ⟨W,X,wx,e⟩ := card_eq_two.mp two
  obtain ⟨wv,w⟩ := mem_erase.mp (show W ∈ Q.sides.erase V by simp [e])
  obtain ⟨xv,t⟩ := mem_erase.mp (show X ∈ Q.sides.erase V by simp [e])
  obtain ⟨s,j,u,r⟩ := Q.side_pair b a v w wv.symm
  obtain ⟨d,z,y₁,y₂⟩ := Q.side_pair b a v t xv.symm
  have sd : s ≠ d := by
    intro eq
    subst d
    have sn : l ≠ s := fun he => Q.far_symm f _ v (he.symm ▸ u)
    exact wx (card_le_one.mp (agreements_le (Q.subset_rows a) (Q.subset_rows j) sn) _ r _ y₂)
  have ms : m ≠ s := by rintro rfl; exact f _ w r
  have md : m ≠ d := by rintro rfl; exact f _ t y₂
  have ns : n ≠ s := by rintro rfl; exact g _ w r
  have nd : n ≠ d := by rintro rfl; exact g _ t y₂
  have share {e} (y : V ∈ T.agreements m e) : x ∈ T.symbols e := by
    obtain ⟨_,u,t',j',k'⟩ := agrees y
    exact (same_symbol (Q.subset_rows b) i t' k j' p) ▸ k'
  have sub : ({m,n,s,d} : Finset L) ⊆ T.fiber Q.rows x :=
    insert_subset (mem_filter.mpr ⟨b,p⟩) (insert_subset (mem_filter.mpr ⟨c,q⟩)
      (insert_subset (mem_filter.mpr ⟨j,share u⟩) (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨z,share y₁⟩))))
  have le := card_le_card sub
  unfold freq at count
  simp [count,ne,ms,md,ns,nd,sd] at le

end TomarPencil.TD.Skeleton.Selection
