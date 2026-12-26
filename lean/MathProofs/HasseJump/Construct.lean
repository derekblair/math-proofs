import MathProofs.HasseJump.Split

/-! # Constructing binary schedules by separator search -/
namespace HasseJump.Frontier
open Finset Relation Refinement Schedule
variable {V : Type} [DecidableEq V] (xs : List V)

def listing (D : Finset V) := xs.filter fun x => decide (x ∈ D)

variable (tot : ∀ x, x ∈ xs) (nd : xs.Nodup)
include tot in
theorem listed (D : Finset V) (x : V) : x ∈ listing xs D ↔ x ∈ D := by
  simp [listing,tot]

include tot nd in
theorem list_size (D : Finset V) : (listing xs D).length = D.card := by
  rw [← List.toFinset_card_of_nodup (show (listing xs D).Nodup from nd.filter _)]
  congr 1
  ext x
  exact List.mem_toFinset.trans (listed xs tot D x)

def marks (k : ℕ) (D B : Finset V) :=
  B ∪ ((listing xs (D \ B)).take (4*k+1-B.card)).toFinset

include tot nd in
theorem marks_spec (k : ℕ) (D B : Finset V) (bd : B ⊆ D)
    (small : B.card ≤ 4*k) (big : 5*k+1 < D.card) :
    B ⊆ marks xs k D B ∧ marks xs k D B ⊆ D ∧ (marks xs k D B).card = 4*k+1 := by
  let T := ((listing xs (D \ B)).take (4*k+1-B.card)).toFinset
  have sub : T ⊆ D \ B := fun x hx => (listed xs tot _ x).mp
    (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  refine ⟨subset_union_left,union_subset bd (sub.trans sdiff_subset),?_⟩
  have h : Disjoint B T := (sdiff_disjoint.mono_left sub).symm
  unfold marks
  rw [card_union_of_disjoint h]
  unfold T
  rw [List.toFinset_card_of_nodup
    ((show (listing xs (D \ B)).Nodup from nd.filter _).sublist (List.take_sublist _ _)),List.length_take,list_size xs tot nd,
    card_sdiff_of_subset bd]
  omega

variable (G : V → V → Prop) [DecidableRel G]

def stepIn (U : Finset V) (x y : V) :=
  decide (x = y ∨ (x ∈ U ∧ y ∈ U ∧ (G x y ∨ G y x)))

def side (U P : Finset V) :=
  U.filter fun x => ∃ a ∈ P, a ∈ flood (stepIn G U) xs x

include tot in
theorem side_spec (U P A : Finset V) (pa : P ⊆ A) (au : A ⊆ U) (cl : ClosedIn G U A) :
    P ⊆ side xs G U P ∧ side xs G U P ⊆ A ∧ ClosedIn G U (side xs G U P) := by
  have reach := flood_iff (stepIn G U) xs tot (by simp [stepIn])
  refine ⟨fun x hx => mem_filter.mpr ⟨au (pa hx),x,hx,(reach x x).mpr .refl⟩,?_,?_⟩
  · intro x hx
    obtain ⟨ux,a,ha,h⟩ := mem_filter.mp hx
    have path := (reach x a).mp h
    clear hx h ux
    induction path with
    | refl => exact pa ha
    | tail _ e ih =>
      rcases of_decide_eq_true e with rfl | ⟨_,hy,g⟩
      · exact ih
      exact cl _ ih _ hy g
  · intro x hx y hy e
    obtain ⟨u,a,ha,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hy,a,ha,(reach y a).mpr
      (((reach x a).mp h).tail (decide_eq_true (.inr ⟨u,hy,e⟩)))⟩

def guesses (k : ℕ) (W : Finset V) :=
  (xs.sublistsLen k) ×ˢ (listing xs W).sublists

include tot nd in
theorem guesses_size (k : ℕ) (W : Finset V) :
    (guesses xs k W).length = xs.length.choose k * 2^W.card := by
  simp [guesses,List.length_product,list_size xs tot nd]

def trial (D : Finset V) (q : List V × List V) :=
  let S := q.1.toFinset
  (S,side xs G (D \ S) q.2.toFinset)

def good (k : ℕ) (D W : Finset V) (q : Finset V × Finset V) : Bool :=
  let U := D \ q.1
  decide (q.1.card ≤ k ∧ q.2 ⊆ U ∧
    (∀ x ∈ q.2, ∀ y ∈ U, G x y ∨ G y x → y ∈ q.2) ∧
    4*(q.2 ∩ W).card ≤ 3*W.card ∧ 4*((U \ q.2) ∩ W).card ≤ 3*W.card)

def chooseCut (k : ℕ) (D W : Finset V) :=
  (((guesses xs k W).map (trial xs G D)).find? (good G k D W)).getD (∅,∅)

/-- Check only the splits reached by the builder. The caller supplies
enough fuel for the initial region. A failed check stops the descent. -/
def passes (pick : ℕ → Finset V → Finset V → Finset V × Finset V) (k : ℕ) :
    ℕ → Finset V → Finset V → Bool
  | 0, _, _ => true
  | fuel+1, D, B =>
    if D.card ≤ 5*k+1 then true else
    let W := marks xs k D B
    let q := pick k D W
    let T := D ∩ q.1
    let X := W ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    good G k D W q &&
      (passes pick k fuel L (L ∩ X) && passes pick k fuel R (R ∩ X))

include tot in
theorem passes_of_good (pick : ℕ → Finset V → Finset V → Finset V × Finset V) (k : ℕ)
    (ok : ∀ D W, W ⊆ D → 5*k+1 < D.card → good G k D W (pick k D W) = true)
    (fuel : ℕ) (D B : Finset V) (bd : B ⊆ D) : passes xs G pick k fuel D B = true := by
  induction fuel generalizing D B with
  | zero => rfl
  | succ fuel ih =>
    rw [passes]
    split
    · rfl
    rename_i big
    have wd : marks xs k D B ⊆ D := by
      apply union_subset bd
      intro x hx
      exact (mem_sdiff.mp ((listed xs tot _ x).mp
        (List.mem_of_mem_take (List.mem_toFinset.mp hx)))).1
    simp only [Bool.and_eq_true]
    exact ⟨ok D _ wd (by omega),ih _ _ inter_subset_left,ih _ _ inter_subset_left⟩

variable [Fintype V] {r : V → V → Bool} {t : ℕ}

include tot nd in
theorem chooseCut_good (h : Valid G r t) (D W : Finset V) (big : t+1 ≤ D.card) :
    good G (t+1) D W (chooseCut xs G (t+1) D W) = true := by
  unfold chooseCut
  cases e : List.find? _ _ with
  | some q => exact List.find?_some e
  | none =>
    obtain ⟨Z,sz,bal,_⟩ := balanced_bag G r h W
    obtain ⟨S,zs,_,cs⟩ := exists_subsuperset_card_eq (subset_univ Z) sz
      (big.trans (card_le_card (subset_univ D)))
    let U := D \ S
    obtain ⟨A,au,cl,sa,sb⟩ := group_components G W Z U bal
      (sdiff_disjoint.mono_right zs)
    let P := A ∩ W
    let F := side xs G U P
    obtain ⟨pf,fa,cf⟩ := side_spec xs tot G U P A inter_subset_left au cl
    have eq : F ∩ W = A ∩ W := Subset.antisymm (inter_subset_inter fa (Subset.refl _))
      (subset_inter pf inter_subset_right)
    have eq' : (U \ F) ∩ W = (U \ A) ∩ W := by grind
    let l := (listing xs W).filter fun x => decide (x ∈ A)
    have lp : l.toFinset = P := by
      ext x
      simp [l,listed xs tot,P,and_comm]
    have ls : (listing xs S).toFinset = S := by ext x; simp [listed xs tot]
    have m : (listing xs S,l) ∈ guesses xs (t+1) W :=
      List.mem_product.mpr ⟨List.mem_sublistsLen.mpr
        ⟨List.filter_sublist,(list_size xs tot nd S).trans cs⟩,
        List.mem_sublists.mpr List.filter_sublist⟩
    exfalso
    apply List.find?_eq_none.mp e _ (List.mem_map.mpr ⟨_,m,rfl⟩)
    simp only [trial,ls,lp,good,decide_eq_true_eq]
    exact ⟨cs.le,fa.trans au,cf,by rw [show side xs G (D \ S) P = F from rfl,eq]; exact sa,
      by change 4*((U \ F) ∩ W).card ≤ _; rw [eq']; exact sb⟩


def buildWith (pick : ℕ → Finset V → Finset V → Finset V × Finset V) (k : ℕ) : ℕ → Finset V → Finset V → Schedule V
  | 0, D, _ => tip (listing xs D)
  | fuel+1, D, B =>
    if D.card ≤ 5*k+1 then tip (listing xs D) else
    let W := marks xs k D B
    let q := pick k D W
    let T := D ∩ q.1
    let X := W ∪ T
    let L := q.2 ∪ T
    let R := ((D \ q.1) \ q.2) ∪ T
    fork (listing xs X) (listing xs L)
      (buildWith pick k fuel L (L ∩ X)) (buildWith pick k fuel R (R ∩ X))

def build := buildWith xs (chooseCut xs G)

include tot nd in
theorem buildWith_checked (pick : ℕ → Finset V → Finset V → Finset V × Finset V)
    (fuel : ℕ) (D B : Finset V) (bd : B ⊆ D)
    (small : B.card ≤ 4*(t+1)) (enough : (D \ B).card ≤ fuel)
    (passed : passes xs G pick (t+1) fuel D B = true) :
    let s := buildWith xs pick (t+1) fuel D B
    ∃ n ≤ (D \ B).card, s.Fits (5*(t+1)+1) n ∧ s.root.Nodup ∧
      (∀ x ∈ B, x ∈ s.root) ∧ ∀ wt E, Supported G D E → Correct wt E s.root (s.eval wt E) := by
  induction fuel generalizing D B with
  | zero =>
    rw [card_sdiff_of_subset bd] at enough
    refine ⟨0, Nat.zero_le _, ⟨by rw [list_size xs tot nd]; omega,rfl⟩,nd.filter _,
      fun x hx => (listed xs tot D x).mpr (bd hx), fun wt E he => ?_⟩
    exact tip_correct wt _ (nd.filter _) E fun x y e =>
      ⟨(listed xs tot D x).mpr (he x y e).1,(listed xs tot D y).mpr (he x y e).2.1⟩
  | succ fuel ih =>
    rw [buildWith]
    split
    · refine ⟨0, Nat.zero_le _, ⟨by rwa [list_size xs tot nd],rfl⟩,nd.filter _,
        fun x hx => (listed xs tot D x).mpr (bd hx), fun wt E he => ?_⟩
      exact tip_correct wt _ (nd.filter _) E fun x y e =>
        ⟨(listed xs tot D x).mpr (he x y e).1,(listed xs tot D y).mpr (he x y e).2.1⟩
    rename_i big
    rw [passes,ite_eq_right big] at passed
    let W := marks xs (t+1) D B
    obtain ⟨bw,wd,w⟩ := marks_spec xs tot nd (t+1) D B bd small (by omega)
    let S := (pick (t+1) D W).1
    let A := (pick (t+1) D W).2
    simp only [Bool.and_eq_true] at passed
    obtain ⟨cut,pl,pr⟩ := passed
    simp only [good,decide_eq_true_eq] at cut
    obtain ⟨sz,ad,cl,sa,sb⟩ := cut
    change S.card ≤ t+1 at sz
    change ClosedIn G (D \ S) A at cl
    change W.card = _ at w
    let T := D ∩ S
    let C := (D \ S) \ A
    let X := W ∪ T
    let L := A ∪ T
    let R := C ∪ T
    obtain ⟨bx,_,size,_,meet,edge,left,right,total⟩ :=
      split_bounds G bd small bw wd w sz ad cl sa sb
    change (L \ (L ∩ X)).card + (R \ (R ∩ X)).card < (D \ B).card at total
    obtain ⟨i,hi,fl,nl,bl,hl⟩ := ih L (L ∩ X) inter_subset_left left (by omega) pl
    obtain ⟨j,hj,fr,nr,br,hr⟩ := ih R (R ∩ X) inter_subset_left right (by omega) pr
    have nb : (listing xs X).Nodup := nd.filter _
    refine ⟨i+j+1,by omega,⟨?_,i,j,rfl,fl,fr⟩,nb,
      fun x hx => (listed xs tot X x).mpr (bx hx),?_⟩
    · exact (list_size xs tot nd X).le.trans size
    exact fork_correct nb (listed xs tot X) (listed xs tot L)
      meet edge nl bl hl nr br hr

include tot nd in
theorem buildWith_spec (pick : ℕ → Finset V → Finset V → Finset V × Finset V)
    (ok : ∀ D W, W ⊆ D → 5*(t+1)+1 < D.card →
      good G (t+1) D W (pick (t+1) D W) = true)
    (fuel : ℕ) (D B : Finset V) (bd : B ⊆ D)
    (small : B.card ≤ 4*(t+1)) (enough : (D \ B).card ≤ fuel) :
    let s := buildWith xs pick (t+1) fuel D B
    ∃ n ≤ (D \ B).card, s.Fits (5*(t+1)+1) n ∧ s.root.Nodup ∧
      (∀ x ∈ B, x ∈ s.root) ∧ ∀ wt E, Supported G D E → Correct wt E s.root (s.eval wt E) := by
  exact buildWith_checked xs tot nd G pick fuel D B bd small enough
    (passes_of_good xs tot G pick (t+1) ok fuel D B bd)

include tot nd in
theorem build_spec (h : Valid G r t) (fuel : ℕ) (D B : Finset V) (bd : B ⊆ D)
    (small : B.card ≤ 4*(t+1)) (enough : (D \ B).card ≤ fuel) :
    let s := build xs G (t+1) fuel D B
    ∃ n ≤ (D \ B).card, s.Fits (5*(t+1)+1) n ∧ s.root.Nodup ∧
      (∀ x ∈ B, x ∈ s.root) ∧ ∀ wt E, Supported G D E → Correct wt E s.root (s.eval wt E) := by
  exact buildWith_spec xs tot nd G (chooseCut xs G)
    (fun D W _ big => chooseCut_good xs tot nd G h D W (by omega)) fuel D B bd small enough

open HasseTreedepth

/-- Only the width bound and listing are supplied alongside the graph. -/
def construct (t : ℕ) := build xs G (t+1) xs.length xs.toFinset ∅

include tot nd in
theorem construct_recovery (lt : V → V → Prop) [DecidableRel lt] [IsStrictOrder V lt]
    (hw : TreewidthLE (Covers lt) t) :
    let s := construct xs (Covers lt) t
    (∃ n ≤ xs.length, s.Fits (5*(t+1)+1) n) ∧
    ∀ w, recover lt s xs w ∈ exts lt univ ∧
      ∀ v ∈ exts lt univ, bumpWeight lt w v ≤ bumpWeight lt w (recover lt s xs w) := by
  obtain ⟨D⟩ := hw
  obtain ⟨r,h⟩ := complete (Covers lt) t D
  have eq : xs.toFinset = univ := by ext x; simp [tot]
  unfold construct
  rw [eq]
  have size : (univ \ (∅ : Finset V)).card = xs.length := by
    rw [sdiff_empty,← eq,List.toFinset_card_of_nodup nd]
  obtain ⟨n,hn,fit,_,_,ok⟩ := build_spec xs tot nd (Covers lt) h xs.length univ ∅
    (empty_subset _) (by simp) size.le
  exact ⟨⟨n,hn.trans size.le,fit⟩,recover_of_optimal lt (optimal_of_correct ok) xs nd tot⟩

end HasseJump.Frontier
