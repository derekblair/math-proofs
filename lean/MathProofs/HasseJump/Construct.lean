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

end HasseJump.Frontier
