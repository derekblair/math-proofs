import MathProofs.HasseJump.Frontier
import MathProofs.HasseJump.Realization
import MathProofs.HasseJump.Recovery

/-! # Two-sided terminal separators for recursive decomposition -/
namespace HasseJump.Frontier
open Finset
variable {V : Type} [DecidableEq V] (G : V → V → Prop)

/-- No edge in either orientation leaves A inside D. -/
def ClosedIn (D A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ D, G x y ∨ G y x → y ∈ A

omit [DecidableEq V] in
theorem component_exists (D : Finset V) (hd : D.Nonempty) :
    ∃ C ⊆ D, C.Nonempty ∧ ClosedIn G D C ∧ ConnectedSet G C := by
  classical
  let F := D.powerset.filter fun A => A.Nonempty ∧ ClosedIn G D A
  have d : D ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hd,
    fun _ _ _ hy _ => hy⟩
  obtain ⟨C,hc,m⟩ := exists_min_image F Finset.card ⟨D,d⟩
  obtain ⟨sub,hn,cl⟩ := mem_filter.mp hc
  refine ⟨C,mem_powerset.mp sub,hn,cl,?_⟩
  intro P hp step x hx
  have f : C.filter P ∈ F := by
    obtain ⟨a,ha,pa⟩ := hp
    refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans (mem_powerset.mp sub)),
      ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩,?_⟩
    intro u hu v hv e
    obtain ⟨cu,pu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨cl u cu v hv e,step u cu v (cl u cu v hv e) pu e⟩
  have eq := eq_of_subset_of_card_le (filter_subset P C) (m _ f)
  exact (mem_filter.mp (show x ∈ C.filter P from eq.symm ▸ hx)).2

theorem group_components (W S D : Finset V) (bal : Balanced G W S) (ds : Disjoint D S) :
    ∃ A ⊆ D, ClosedIn G D A ∧ 4 * (A ∩ W).card ≤ 3 * W.card ∧
      4 * ((D \ A) ∩ W).card ≤ 3 * W.card := by
  classical
  let F := D.powerset.filter fun A => ClosedIn G D A ∧ 4 * (A ∩ W).card ≤ 3 * W.card
  have z : ∅ ∈ F := by apply mem_filter.mpr; simp [ClosedIn]
  obtain ⟨A,ha,m⟩ := exists_max_image F Finset.card ⟨∅,z⟩
  obtain ⟨sub,cl,small⟩ := mem_filter.mp ha
  refine ⟨A,mem_powerset.mp sub,cl,small,?_⟩
  by_contra! big
  have pos : 0 < ((D \ A) ∩ W).card := by omega
  obtain ⟨a,ha'⟩ := card_pos.mp pos
  obtain ⟨C,sc,hn,cc,conn⟩ := component_exists G (D \ A) ⟨a,(mem_inter.mp ha').1⟩
  have cd : C ⊆ D := sc.trans sdiff_subset
  have half := bal C conn (ds.mono_left cd)
  have dis : Disjoint (A ∩ W) ((D \ A) ∩ W) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (mem_inter.mp k).1).2 (mem_inter.mp h).1
  have lim := card_le_card (show (A ∩ W) ∪ ((D \ A) ∩ W) ⊆ W from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint dis] at lim
  have f : A ∪ C ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (mem_powerset.mp sub) cd),?_,?_⟩
    · intro u hu v hv e
      rcases mem_union.mp hu with h | h
      · exact mem_union_left _ (cl u h v hv e)
      by_cases b : v ∈ A
      · exact mem_union_left _ b
      exact mem_union_right _ (cc u h v (mem_sdiff.mpr ⟨hv,b⟩) e)
    rw [union_inter_distrib_right]
    have := card_union_le (A ∩ W) (C ∩ W)
    omega
  obtain ⟨x,hx⟩ := hn
  exact (mem_sdiff.mp (sc hx)).2 ((eq_of_subset_of_card_le subset_union_left
    (m _ f) : A = A ∪ C).symm ▸ (show x ∈ A ∪ C from mem_union_right _ hx))

end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset
variable {V : Type} [DecidableEq V] (G : V → V → Prop)

/-- A binary decomposition of D with B required in the root bag.
The last index counts internal nodes. Child interfaces are exact. -/
inductive Plan (b : ℕ) : Finset V → Finset V → ℕ → Prop
  | leaf {D B} : B ⊆ D → D.card ≤ b → Plan b D B 0
  | branch {D B X L R i j} :
    B ⊆ X → X ⊆ D → X.card ≤ b → L ∪ R = D → L ∩ R ⊆ X →
    (∀ x ∈ D, ∀ y ∈ D, G x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)) →
    Plan b L (L ∩ X) i → Plan b R (R ∩ X) j → Plan b D B (i+j+1)

variable [Fintype V] [DecidableRel G] {r : V → V → Bool} {t : ℕ}

omit [Fintype V] [DecidableRel G] in
theorem split_bounds {D B W S A : Finset V} (bd : B ⊆ D) (small : B.card ≤ 4*(t+1))
    (bw : B ⊆ W) (wd : W ⊆ D) (w : W.card = 4*(t+1)+1) (sz : S.card ≤ t+1)
    (ad : A ⊆ D \ S) (cl : ClosedIn G (D \ S) A)
    (sa : 4*(A ∩ W).card ≤ 3*W.card) (sb : 4*(((D \ S) \ A) ∩ W).card ≤ 3*W.card) :
  let T := D ∩ S
  let C := (D \ S) \ A
  let X := W ∪ T
  let L := A ∪ T
  let R := C ∪ T
  B ⊆ X ∧ X ⊆ D ∧ X.card ≤ 5*(t+1)+1 ∧ L ∪ R = D ∧ L ∩ R ⊆ X ∧
  (∀ x ∈ D, ∀ y ∈ D, G x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)) ∧
  (L ∩ X).card ≤ 4*(t+1) ∧ (R ∩ X).card ≤ 4*(t+1) ∧
  (L \ (L ∩ X)).card + (R \ (R ∩ X)).card < (D \ B).card := by
  let T := D ∩ S
  let C := (D \ S) \ A
  let X := W ∪ T
  let L := A ∪ T
  let R := C ∪ T
  have ts : T.card ≤ t+1 := (card_le_card inter_subset_right).trans sz
  have xd : X ⊆ D := union_subset wd inter_subset_left
  have bx : B ⊆ X := bw.trans subset_union_left
  have size : X.card ≤ 5*(t+1)+1 := (card_union_le W T).trans (by omega)
  have bound (U : Finset V) (hu : 4*(U ∩ W).card ≤ 3*W.card) :
      ((U ∪ T) ∩ X).card ≤ 4*(t+1) := by
    have sub : (U ∪ T) ∩ X ⊆ (U ∩ W) ∪ T := by unfold X; grind
    exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))
  have cover : L ∪ R = D := by unfold L R C T; grind
  have meet : L ∩ R ⊆ X := by unfold L R C X; grind
  have edge : ∀ x ∈ D, ∀ y ∈ D, G x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R) := by
    intro x hx y hy e
    have f := fun (a : x ∈ A) (b : y ∈ D \ S) => cl x a y b (.inl e)
    have g := fun (a : y ∈ A) (b : x ∈ D \ S) => cl y a x b (.inr e)
    unfold L R C T
    grind
  have total : (L \ (L ∩ X)).card + (R \ (R ∩ X)).card < (D \ B).card := by
    have dis : Disjoint (L \ (L ∩ X)) (R \ (R ∩ X)) := disjoint_left.mpr (by grind)
    rw [← card_union_of_disjoint dis]
    have eq : (L \ (L ∩ X)) ∪ (R \ (R ∩ X)) = D \ X := by grind
    rw [eq,card_sdiff_of_subset xd,card_sdiff_of_subset bd]
    have := card_le_card (show W ⊆ X from subset_union_left)
    have := card_le_card xd
    omega
  exact ⟨bx,xd,size,cover,meet,edge,bound A sa,bound C sb,total⟩

theorem plan_exists (h : Valid G r t) (D B : Finset V) (bd : B ⊆ D)
    (small : B.card ≤ 4*(t+1)) :
    ∃ n ≤ (D \ B).card, Plan G (5*(t+1)+1) D B n := by
  by_cases done : D.card ≤ 5*(t+1)+1
  · exact ⟨0,Nat.zero_le _,.leaf bd done⟩
  obtain ⟨W,bw,wd,w⟩ := exists_subsuperset_card_eq bd
    (show B.card ≤ 4*(t+1)+1 by omega) (by omega)
  obtain ⟨S,sz,bal,_⟩ := balanced_bag G r h W
  obtain ⟨A,ad,cl,sa,sb⟩ := group_components G W S (D \ S) bal sdiff_disjoint
  let T := D ∩ S
  let C := (D \ S) \ A
  let X := W ∪ T
  let L := A ∪ T
  let R := C ∪ T
  obtain ⟨bx,xd,size,cover,meet,edge,left,right,total⟩ :=
    split_bounds G bd small bw wd w sz ad cl sa sb
  change (L \ (L ∩ X)).card + (R \ (R ∩ X)).card < (D \ B).card at total
  obtain ⟨i,hi,li⟩ := plan_exists h L (L ∩ X) inter_subset_left left
  obtain ⟨j,hj,rj⟩ := plan_exists h R (R ∩ X) inter_subset_left right
  exact ⟨i+j+1,by omega,.branch bx xd size cover meet edge li rj⟩
termination_by (D \ B).card
decreasing_by all_goals simp only [L,R,X,T,C] at total; omega

end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset
variable {V : Type} [DecidableEq V]

/-- The routing list at a fork is the entire left region, separate from the bag. -/
inductive Schedule (V : Type)
  | tip (bag : List V)
  | fork (bag leftRegion : List V) (left right : Schedule V)

namespace Schedule

def root : Schedule V → List V
  | tip B | fork B _ _ _ => B

def Fits (b : ℕ) : Schedule V → ℕ → Prop
  | tip B, n => B.length ≤ b ∧ n = 0
  | fork B _ l r, n => B.length ≤ b ∧ ∃ i j, n = i+j+1 ∧ Fits b l i ∧ Fits b r j

def localTable (wt : V × V → ℕ) (B : List V) (es : List (V × V)) : Table :=
  let U := allStates B.length
  es.foldr (fun e => weightedArcStep (wt e) U (B.idxOf e.1) (B.idxOf e.2)) (init U)

def route (L : List V) (x y : V) : Bool := decide (x ∈ L ∧ y ∈ L)

def eval (wt : V × V → ℕ) : Schedule V → (V → V → Bool) → Table
  | tip B, E => localTable wt B ((B ×ˢ B).filter fun e => E e.1 e.2)
  | fork B L l r, E =>
    let P := absorb B l.root (init (allStates B.length))
      (eval wt l (fun x y => E x y && route L x y))
    absorb B r.root P (eval wt r (fun x y => E x y && !route L x y))

variable [Fintype V]

theorem local_correct (wt : V × V → ℕ) (B : List V) (nb : B.Nodup)
    (es : List (V × V)) (ne : es.Nodup) (inside : ∀ e ∈ es, e.1 ∈ B ∧ e.2 ∈ B) :
    Correct wt (fun x y => decide ((x,y) ∈ es)) B (localTable wt B es) := by
  induction es with
  | nil =>
    have eq : (fun x y : V => decide ((x,y) ∈ ([] : List (V × V)))) = noArcs := by
      funext x y; simp [noArcs]
    rw [eq]
    exact init_correct wt B nb (fun _ => Iff.rfl)
  | cons e es ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨hx,hy⟩ := inside (x,y) (by simp)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp ne
    let F := fun x y => decide ((x,y) ∈ es)
    have eq : (fun a b => decide ((a,b) ∈ (x,y)::es)) = addArc F x y := by
      funext a b; simp [F,addArc,Bool.or_comm]
    rw [eq]
    exact arcStep_correct wt B nb F x y _ _ (idxOf_lt_length hx) (idxOf_lt_length hy)
      (List.idxOf_get _) (List.idxOf_get _) (decide_eq_false fresh) (fun _ => Iff.rfl)
      (ih nd fun p hp => inside p (List.mem_cons_of_mem _ hp))

theorem tip_correct (wt : V × V → ℕ) (B : List V) (nb : B.Nodup)
    (E : V → V → Bool) (inside : ∀ x y, E x y → x ∈ B ∧ y ∈ B) :
    Correct wt E B (eval wt (tip B) E) := by
  let es := (B ×ˢ B).filter fun e => E e.1 e.2
  have eq : (fun x y => decide ((x,y) ∈ es)) = E := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,es,List.mem_filter,List.mem_product]
    exact ⟨And.right,fun h => ⟨inside x y h,h⟩⟩
  unfold eval
  have hc := local_correct wt B nb es ((nb.product nb).filter _)
    (fun _ h => List.mem_product.mp (List.mem_filter.mp h).1)
  rw [eq] at hc
  exact hc

end Schedule
end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset Schedule
variable {V : Type} [DecidableEq V] [Fintype V] {G : V → V → Prop}

def Supported (G : V → V → Prop) (D : Finset V) (E : V → V → Bool) : Prop :=
  ∀ x y, E x y → x ∈ D ∧ y ∈ D ∧ G x y

theorem Supported.ends {D : Finset V} {E : V → V → Bool} (h : Supported G D E) :
    endsOf E ⊆ D := by
  intro x hx
  rcases mem_endsOf.mp hx with ⟨y,e⟩ | ⟨y,e⟩
  · exact (h x y e).1
  · exact (h y x e).2.1

theorem fork_correct {D X L R : Finset V} {bag ls : List V} {l r : Schedule V}
    (nb : bag.Nodup) (mb : ∀ x, x ∈ bag ↔ x ∈ X) (ml : ∀ x, x ∈ ls ↔ x ∈ L)
    (meet : L ∩ R ⊆ X)
    (edge : ∀ x ∈ D, ∀ y ∈ D, G x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R))
    (nl : l.root.Nodup) (bl : ∀ x ∈ L ∩ X, x ∈ l.root)
    (hl : ∀ wt E, Supported G L E → Correct wt E l.root (l.eval wt E))
    (nr : r.root.Nodup) (br : ∀ x ∈ R ∩ X, x ∈ r.root)
    (hr : ∀ wt E, Supported G R E → Correct wt E r.root (r.eval wt E))
    (wt : V × V → ℕ) (E : V → V → Bool) (h : Supported G D E) :
    Correct wt E bag ((fork bag ls l r).eval wt E) := by
  let A := fun x y => E x y && route ls x y
  let C := fun x y => E x y && !route ls x y
  have a : Supported G L A := by
    intro x y e
    simp [A,route,ml] at e
    exact ⟨e.2.1,e.2.2,(h x y e.1).2.2⟩
  have c : Supported G R C := by
    intro x y e
    simp [C,route,ml] at e
    obtain ⟨dx,dy,g⟩ := h x y e.1
    rcases edge x dx y dy g with u | u
    · exact False.elim (e.2.elim (· u.1) (· u.2))
    exact ⟨u.1,u.2,g⟩
  have apart : Apart bag A C := by
    refine ⟨?_,fun x u v => (mb x).mpr (meet (mem_inter.mpr ⟨a.ends u,c.ends v⟩))⟩
    intro x y e
    simp [C,(Bool.and_eq_true _ _).mp e |>.2]
  have left := absorb_correct (nb) nl (apart_noArcs _ A)
    (fun x hx u => bl x (mem_inter.mpr ⟨a.ends hx,(mb x).mp u⟩))
    (init_correct wt _ nb (fun _ => Iff.rfl)) (hl wt A a)
  have empty : unionR noArcs A = A := by funext x y; simp [unionR,noArcs]
  rw [empty] at left
  have both := absorb_correct (nb) nr apart
    (fun x hx u => br x (mem_inter.mpr ⟨c.ends hx,(mb x).mp u⟩)) left (hr wt C c)
  have eq : unionR A C = E := by
    funext x y
    unfold unionR A C
    cases route ls x y <;> simp
  rw [eq] at both
  exact both

theorem compile_plan {b n : ℕ} {D B : Finset V} (p : Plan G b D B n) :
    ∃ s : Schedule V, s.Fits b n ∧ s.root.Nodup ∧ (∀ x ∈ B, x ∈ s.root) ∧
      ∀ wt E, Supported G D E → Correct wt E s.root (s.eval wt E) := by
  induction p with
  | @leaf D B sub sm =>
    refine ⟨tip D.toList,⟨by simpa using sm,rfl⟩,nodup_toList _,
      fun _ h => mem_toList.mpr (sub h),fun wt E h => ?_⟩
    exact tip_correct wt _ (nodup_toList _) E fun x y e =>
      ⟨mem_toList.mpr (h x y e).1,mem_toList.mpr (h x y e).2.1⟩
  | @branch D B X L R i j bx _ sm _ meet edge _ _ il ir =>
    obtain ⟨l,fl,nl,bl,hl⟩ := il
    obtain ⟨r,fr,nr,br,hr⟩ := ir
    refine ⟨fork X.toList L.toList l r,⟨by simpa using sm,i,j,rfl,fl,fr⟩,nodup_toList _,
      fun _ h => mem_toList.mpr (bx h),fun wt E h => ?_⟩
    exact fork_correct (nodup_toList _) (fun _ => mem_toList) (fun _ => mem_toList)
      meet edge nl bl hl nr br hr wt E h

end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset HasseTreedepth
variable {V : Type} [DecidableEq V] [Fintype V]

def score (T : Table) : ℕ := (T.map Prod.snd).toFinset.sup id

theorem score_eq {wt : V × V → ℕ} {E : V → V → Bool} {B : List V} {T : Table}
    (h : Correct wt E B T) : score T = maxSel wt E := by
  apply le_antisymm
  · apply Finset.sup_le
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨S,l,hr,le,_⟩ := h.real e he
    exact le.trans (le_maxSel wt hr)
  · apply maxSel_le
    intro S l hr
    obtain ⟨w,hw,le⟩ := h.cover S l hr
    exact le.trans (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨_,hw,rfl⟩)))

theorem optimal_of_correct {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    {s : Schedule V}
    (ok : ∀ wt E, Supported (Covers lt) univ E → Correct wt E s.root (s.eval wt E)) :
      ∀ wt, ∃ u ∈ exts lt univ,
        score (s.eval wt (coversB lt)) = selectionWeight wt (selOf lt (posUnder u)) ∧
        ∀ v ∈ exts lt univ, selectionWeight wt (selOf lt (posUnder v)) ≤
          score (s.eval wt (coversB lt)) := by
  intro wt
  rw [score_eq (ok wt (coversB lt) (fun x y e =>
    ⟨mem_univ _,mem_univ _,of_decide_eq_true e⟩))]
  obtain ⟨u,hu,hf,best,bound⟩ := weighted_optimum lt wt
  obtain ⟨lam,hl⟩ := hf.2.2.2
  have eq : maxSel wt (coversB lt) = selectionWeight wt (selOf lt (posUnder u)) :=
    le_antisymm (maxSel_le wt fun R f a => bound R ⟨a.1,a.2.1,a.2.2.1,f,a.2.2.2⟩)
      (le_maxSel wt (lam := lam) ⟨hf.1,hf.2.1,hf.2.2.1,hl⟩)
  exact ⟨u,hu,eq,fun v hv => (best v hv).trans_eq eq.symm⟩

/-- A single width-bounded schedule works for all weights, including zero. -/
theorem width_optimal {lt : V → V → Prop} [DecidableRel lt] [IsStrictOrder V lt]
    {t : ℕ} (D : Decomposition (Covers lt) t) :
    ∃ s : Schedule V, (∃ n ≤ Fintype.card V, s.Fits (5*(t+1)+1) n) ∧
      ∀ wt, ∃ u ∈ exts lt univ,
        score (s.eval wt (coversB lt)) = selectionWeight wt (selOf lt (posUnder u)) ∧
        ∀ v ∈ exts lt univ, selectionWeight wt (selOf lt (posUnder v)) ≤
          score (s.eval wt (coversB lt)) := by
  obtain ⟨r,h⟩ := complete (Covers lt) t D
  obtain ⟨n,hn,p⟩ := plan_exists (Covers lt) h univ ∅ (empty_subset _) (by simp)
  obtain ⟨s,fit,_,_,ok⟩ := compile_plan p
  exact ⟨s,⟨n,by simpa using hn,fit⟩,optimal_of_correct ok⟩

end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset HasseTreedepth
variable {V : Type} [DecidableEq V] (lt : V → V → Prop) [DecidableRel lt]

def recover [Fintype V] (s : Schedule V) (xs : List V) (w : V × V → ℕ) : List V :=
  let pairs := xs.product xs
  let value := score (s.eval (refineWeights w pairs) (coversB lt))
  Refinement.realize xs (fun x y => decide (lt x y)) (coversB lt)
    (fun x y => readDecision pairs value (x,y))

theorem recover_of_optimal [Fintype V] [IsStrictOrder V lt] {s : Schedule V}
    (opt :
      ∀ wt, ∃ u ∈ exts lt univ,
        score (s.eval wt (coversB lt)) = selectionWeight wt (selOf lt (posUnder u)) ∧
        ∀ v ∈ exts lt univ, selectionWeight wt (selOf lt (posUnder v)) ≤
          score (s.eval wt (coversB lt))) :
      ∀ xs : List V, xs.Nodup → (∀ x, x ∈ xs) → ∀ w,
        recover lt s xs w ∈ exts lt univ ∧
        ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w (recover lt s xs w) := by
  intro xs nd tot w
  let pairs := xs.product xs
  obtain ⟨u,hu,eq,best⟩ := opt (refineWeights w pairs)
  have h := pos_of_mem_exts hu
  have hf := selOf_feasible h.1.1 h.1.2.1 h.1.2.2 h.2
  have bits : (fun x y => readDecision pairs
      (score (s.eval (refineWeights w pairs) (coversB lt))) (x,y)) = selOf lt (posUnder u) := by
    funext x y
    rw [eq]
    exact readDecision_weight w pairs _ (x,y) (List.mem_product.mpr ⟨tot x,tot y⟩)
  simp only [recover,← show pairs = xs.product xs from rfl,bits]
  obtain ⟨hw,adj⟩ := Refinement.realize_correct xs nd tot hf
  refine ⟨hw,fun z hz => (weight_priority w pairs _ _ ((best z hz).trans_eq eq)).trans ?_⟩
  exact sum_le_sum_of_subset_of_nonneg
    (fun e he => mem_arcsOf.mpr (adj _ _ (mem_arcsOf.mp he))) (fun _ _ _ => Nat.zero_le _)

theorem width_recovery [Fintype V] [IsStrictOrder V lt] {t : ℕ}
    (D : Decomposition (Covers lt) t) :
    ∃ s : Schedule V, (∃ n ≤ Fintype.card V, s.Fits (5*(t+1)+1) n) ∧
      ∀ xs : List V, xs.Nodup → (∀ x, x ∈ xs) → ∀ w,
        recover lt s xs w ∈ exts lt univ ∧
        ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w (recover lt s xs w) := by
  obtain ⟨s,fit,opt⟩ := width_optimal D
  exact ⟨s,fit,recover_of_optimal lt opt⟩

end HasseJump.Frontier
