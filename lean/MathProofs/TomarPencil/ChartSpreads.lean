import MathProofs.TomarPencil.ChartRoutes

/-! Each track starts at a prescribed class. Covering its arm pair
there determines the entire track, including the second permutation. -/
namespace TomarPencil.Mixed

def selected (x : Vec) (k : Ix) := modI (read3 x k)

theorem select_vec (x : Ix → Ix) (k : Ix) : selected (vec x) k = x k := by
  simp only [selected,vec,read_arr,mod_val]

theorem select_first {p : Panel} {x : Vec} (h : Track p x) :
    (selected x 0).val = x.x := by
  have e := h.1
  simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end TomarPencil.Mixed
namespace TomarPencil.TD.Skeleton.Selection
open Finset TomarPencil.Mixed
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {T : TD P L}
  {S : T.Skeleton} {U : Finset P} {D : Finset (Finset P)} {o : P}
  {Q M : S.Selection U D o} {t : L} {F : Finset (Finset L)}

variable {N : Ix → S.Selection U D o} {C : Ix → P} {A : Strip N} {R : Finset L}

def Strip.Pairs (A : Strip N) (F : Finset (Finset L)) (x : Vec) (R : Finset L) : Prop :=
  R ∈ F ∧ ((N 0).pickup R).card = 2 ∧ ∀ k, A.Uses true R k (selected x k)

theorem Strip.Pairs.inj {g : Names A C} {x y : Vec} (h : Track (labelsOf g.tag) x)
    (j : Track (labelsOf g.tag) y) (a : A.Pairs F x R) (b : A.Pairs F y R) : x = y := by
  apply track_ext g.latin.latin h j
  rw [← select_first h,← select_first j,Strip.unique_pair (a.2.2 0) (b.2.2 0) a.2.1]

theorem Names.pair_track (g : Names A C) (p : S.Packing U D o F)
    (layouts : ∀ M : S.Selection U D o, Nonempty M.Layout)
    (turns : ∀ B ∈ F, ((N 0).pickup B).card = 2 → ∀ k, ((N k).pickup B).card = 2)
    (x : Vec) (h : Track (labelsOf g.tag) x) : ∃ R, A.Pairs F x R := by
  classical
  let D := A.cell 0 (selected x 0)
  have j : (D.Lft,D.Rgt) ∈ (N 0).inside S.targets :=
    mem_filter.mpr ⟨D.edge,(N 0).mem_rows.mp D.lt,(N 0).mem_rows.mp D.rt⟩
  obtain ⟨_,_,_,_,_,_,_,_,cover⟩ := id p
  obtain ⟨R,r,m,d,_⟩ := cover (N 0) _ j
  obtain ⟨u,v,_⟩ := TD.pair_iff.mp m
  have q : A.Uses true R 0 (selected x 0) :=
    And.intro (complete_row u ((N 0).subset_rows D.lt)) (complete_row v ((N 0).subset_rows D.rt))
  obtain ⟨y,k,t⟩ := g.route p layouts r true (turns R r d)
  have eq : x = vec y := track_ext g.latin.latin h t
    ((select_first h).symm.trans (congrArg Fin.val (Strip.unique_pair q (k 0) d)))
  refine ⟨R,r,d,fun i => ?_⟩
  rw [eq,select_vec]
  exact k i

namespace Pairing
variable (B : Q.Pairing)

theorem left_label : labelsOf B.a.tag = sheet standard := by rw [B.std,standard_read]

def Matches (B : Q.Pairing) (F : Finset (Finset L)) (b : Bool) (x : Vec) (R : Finset L) :=
  if b then B.right.Pairs F x R else B.left.Pairs F x R

theorem assignment (p : Input Q F) :
    ∃ f : Bool → Vec → Finset L, ∀ b x,
      Track (if b then labelsOf B.b.tag else sheet standard) x → B.Matches F b x (f b x) := by
  classical
  obtain ⟨_,_,_,_,_,l,r,_⟩ := families p.pack p.mixed
  have one (b : Bool) (x : Vec) : ∃ R, Track (if b then labelsOf B.b.tag else sheet standard) x →
      B.Matches F b x R := by
    by_cases h : Track (if b then labelsOf B.b.tag else sheet standard) x
    · suffices ∃ R, B.Matches F b x R from ⟨this.choose,fun _ => this.choose_spec⟩
      cases b
      · simp only [Bool.false_eq_true,ite_false,← B.left_label] at h
        exact B.a.pair_track p.pack p.layouts
          (fun R i d k => ((l R (mem_filter.mpr ⟨i,d⟩)).rotated k).1) x h
      exact B.b.pair_track p.pack p.layouts
        (fun R i d k => ((r R (mem_filter.mpr ⟨i,d⟩)).rotated (flip k)).1) x h
    exact ⟨∅,fun t => (h t).elim⟩
  exact ⟨fun b x => (one b x).choose,fun b x => (one b x).choose_spec⟩

theorem unique (p : Input Q F) (b : Bool) (x : Vec) (c : Bool) (y : Vec)
    (h : Track (if b then labelsOf B.b.tag else sheet standard) x)
    (j : Track (if c then labelsOf B.b.tag else sheet standard) y)
    (l : B.Matches F b x R) (r : B.Matches F c y R) : b = c ∧ x = y := by
  have apart {x y} (a : B.left.Pairs F x R) (d : B.right.Pairs F y R) : False := by
    obtain ⟨_,g,w,sub,_,_,k,_⟩ := p.pack
    have s := Q.both_orders (sub a.1) g (k R a.1) (w _ Q.i)
    have u : (Q.pickup R).card = 2 := a.2.1
    have v : (Q.rev.pickup R).card = 2 := d.2.1
    omega
  rw [← B.left_label] at h j
  cases b <;> cases c
  · exact ⟨rfl,Strip.Pairs.inj (g := B.a) h j l r⟩
  · exact (apart l r).elim
  · exact (apart r l).elim
  exact ⟨rfl,Strip.Pairs.inj (g := B.b) h j l r⟩

theorem remaining_pair (p : Input Q F) :
    ∃ R ∈ F, ∃ x y, Track (sheet standard) x ∧ Track (labelsOf B.b.tag) y ∧
      (∀ k, (B.left.cell k (selected x k)).H ∈ R) ∧
      (∀ l, (B.right.cell l (selected y l)).H ∈ R) := by
  obtain ⟨R,m⟩ := card_pos.mp (show 0 < (Q.remaining F).card by
    rw [Q.remaining_count p.pack p.mixed.1.1 p.mixed.2.1]; decide)
  have r : R ∈ F := (mem_sdiff.mp m).1
  obtain ⟨s,t⟩ := Q.singles p.pack m
  obtain ⟨x,g,h⟩ := B.a.route p.pack p.layouts r false (fun k => (s.rotated k).1)
  obtain ⟨y,u,v⟩ := B.b.route p.pack p.layouts r false (fun l => (t.rotated (flip l)).1)
  rw [B.left_label] at h
  refine ⟨R,r,_,_,h,v,fun k => ?_,fun l => ?_⟩
  · rw [select_vec]; exact g k
  rw [select_vec]; exact u l

end Pairing
end TomarPencil.TD.Skeleton.Selection
