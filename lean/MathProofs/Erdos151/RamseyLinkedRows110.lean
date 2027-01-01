import MathProofs.Erdos151.RamseyLinked110

/-! The eight labels viewed as a simple graph on the six marks.
The three restoration prices, a bound at unlinked sixes and the
nine-link sum are separated from the layer that supplies them. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos151.LinkedRows110

abbrev Mark := Fin 6

def freq (G : SimpleGraph Mark) (a : Mark) := (neighborsIn G univ a).card

def Good (G : SimpleGraph Mark) (a : Mark) : Prop :=
  freq G a = 2 ∧ ∀ b, 4 ≤ freq G b → G.Adj a b

def Unlinked (G : SimpleGraph Mark) (a : Mark) : Prop :=
  ∀ b, G.Adj a b → freq G b ≠ 2

def total (P : Mark → Mark → ℕ) (a : Mark) := ∑ b ∈ univ.erase a, P a b

/-- P counts links between rows. The three lower bounds are used at
orders 25, 26 and 27 respectively. Only a six with no six partner
needs the upper bound on the five prices. -/
structure Data (G : SimpleGraph Mark) (P : Mark → Mark → ℕ) : Prop where
  size : mass G univ = 16
  limits : ∀ b, 2 ≤ freq G b ∧ freq G b ≤ 4
  many : ∃ a b, a ≠ b ∧ Good G a ∧ Good G b
  symm : ∀ a b, P a b = P b a
  lower : ∀ a, Good G a → ∀ b, b ≠ a →
    let n := 28 + (if G.Adj a b then 1 else 0) - freq G b
    (n = 25 → 12 ≤ P a b) ∧ (n = 26 → 13 ≤ P a b) ∧ (n = 27 → 11 ≤ P a b)
  upper : ∀ a, Good G a → Unlinked G a → total P a ≤ 62

variable {G : SimpleGraph Mark} {P : Mark → Mark → ℕ} {a b c : Mark}

/-- Three sixes span at most one label. Otherwise there would be at
most two edges crossing to the remaining three marks. -/
theorem matching (size : mass G univ = 16) (da : freq G a = 2) (db : freq G b = 2)
    (dc : freq G c = 2) (e : G.Adj a b) (f : G.Adj a c) : b = c := by
  by_contra ne
  let W : Finset Mark := {a,b,c}
  have out : a ∉ ({b,c} : Finset Mark) := by simp [e.ne,f.ne]
  have n : W.card = 3 := by
    unfold W
    rw [card_insert_of_notMem out,card_pair_eq_two_iff.mpr ne]
  have first : links G W univ = 6 := by
    change (∑ x ∈ insert a ({b,c} : Finset Mark), freq G x) = 6
    rw [sum_insert out,sum_insert (by simp [ne]),sum_singleton,da,db,dc]
  have inner : 4 ≤ mass G W := by
    have p : ({b,c} : Finset Mark) ⊆ neighborsIn G W a :=
      insert_subset (mem_neighbors.mpr ⟨by simp [W],e⟩)
        (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨by simp [W],f⟩))
    have x := card_le_card p
    rw [card_pair_eq_two_iff.mpr ne] at x
    have y := card_pos.mpr (show (neighborsIn G W b).Nonempty from
      ⟨a,mem_neighbors.mpr ⟨mem_insert_self _ _,e.symm⟩⟩)
    have z := card_pos.mpr (show (neighborsIn G W c).Nonempty from
      ⟨a,mem_neighbors.mpr ⟨mem_insert_self _ _,f.symm⟩⟩)
    change 4 ≤ ∑ x ∈ insert a ({b,c} : Finset Mark), (neighborsIn G W x).card
    rw [sum_insert out,sum_insert (by simp [ne]),sum_singleton]
    omega
  let U := univ \ W
  have nu : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,n]
  have line (x) (i : x ∈ U) : (neighborsIn G U x).card ≤ 2 := by
    have sub : neighborsIn G U x ⊆ U.erase x := fun _ j =>
      mem_erase.mpr ⟨(mem_neighbors.mp j).2.ne.symm,(mem_neighbors.mp j).1⟩
    have := card_le_card sub
    rw [card_erase_of_mem i,nu] at this
    exact this
  have rest := sum_le_sum line
  rw [sum_const,smul_eq_mul,nu] at rest
  change mass G U ≤ 3*2 at rest
  have dis : Disjoint U W := sdiff_disjoint
  have eq : U ∪ W = univ := sdiff_union_of_subset (subset_univ _)
  have count := links_join (G := G) dis
  have split := links_split (G := G) (U := W) dis
  rw [eq,size] at count
  rw [eq,first,links_flip G W U,links_self] at split
  omega

private theorem other {x y : Mark} (g : Good G a) (e : G.Adj a c) (dc : freq G c = 2)
    (dx : 4 ≤ freq G x) (dy : 4 ≤ freq G y) : y = x := by
  have ne : c ≠ x := fun k => by rw [k] at dc; omega
  have sub : ({c,x} : Finset Mark) ⊆ neighborsIn G univ a :=
    insert_subset (mem_neighbors.mpr ⟨mem_univ _,e⟩)
      (singleton_subset_iff.mpr (mem_neighbors.mpr ⟨mem_univ _,g.2 x dx⟩))
  have count := g.1
  unfold freq at count
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_pair_eq_two_iff.mpr ne,count])
  have m : y ∈ neighborsIn G univ a := mem_neighbors.mpr ⟨mem_univ _,g.2 y dy⟩
  rw [← eq,mem_insert,mem_singleton] at m
  exact m.resolve_left (fun k => by rw [← k] at dc; omega)

private theorem one_miss {x y : Mark} (dx : 4 ≤ freq G x) (da : freq G a = 2)
    (dy : freq G y = 2) (u : ¬ G.Adj a x) (v : ¬ G.Adj y x) : a = y := by
  let R := (univ.erase x) \ neighborsIn G univ x
  have inc : neighborsIn G univ x ⊆ univ.erase x := fun _ i =>
    mem_erase.mpr ⟨(mem_neighbors.mp i).2.ne.symm,mem_univ _⟩
  have small : R.card ≤ 1 := by
    unfold R
    rw [card_sdiff_of_subset inc,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    unfold freq at dx
    omega
  have mem (z) (d : freq G z = 2) (no : ¬ G.Adj z x) : z ∈ R :=
    mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun k => by rw [k] at d; omega,mem_univ _⟩,
      fun i => no (mem_neighbors.mp i).2.symm⟩
  exact card_le_one_iff.mp small (mem a da u) (mem y dy v)

private theorem orders (a : Mark) (size : mass G univ = 16) (da : freq G a = 2) :
    (∑ b ∈ univ.erase a, freq G b) = 14 ∧
    (∑ b ∈ univ.erase a, if G.Adj a b then 1 else 0) = 2 := by
  have t := add_sum_erase univ (freq G) (mem_univ a)
  change freq G a + (∑ b ∈ univ.erase a, freq G b) = mass G univ at t
  have eq : (univ.erase a).filter (G.Adj a) = neighborsIn G univ a := by
    ext b
    rw [mem_filter,mem_erase,mem_neighbors]
    exact ⟨fun j => ⟨j.1.2,j.2⟩,fun j => ⟨⟨j.2.ne.symm,j.1⟩,j.2⟩⟩
  rw [← card_filter,eq]
  exact ⟨by omega,da⟩

private theorem Data.line (h : Data G P) (g : Good G a) (ne : b ≠ a)
    (away : G.Adj a b → freq G b ≠ 2) :
    15 + (if G.Adj a b then 1 else 0) ≤ P a b + freq G b := by
  have price := h.lower a g b ne
  dsimp only at price
  have := h.limits b
  by_cases e : G.Adj a b
  · rw [ite_eq_left e] at price ⊢
    have := away e
    omega
  rw [ite_eq_right e] at price ⊢
  have : freq G b < 4 := by
    by_contra! big
    exact e (g.2 b big)
  omega

theorem Data.partner (h : Data G P) (g : Good G a) :
    ∃ b, G.Adj a b ∧ freq G b = 2 := by
  by_contra! no
  have lo := sum_le_sum (s := univ.erase a) fun b i =>
    h.line g (mem_erase.mp i).1 (no b)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
    card_univ,Fintype.card_fin] at lo
  obtain ⟨d,f⟩ := orders a h.size g.1
  have hi := h.upper a g no
  unfold total at hi
  omega

/-- If both partners were bad, both would be missed by the unique
eight. An eight can miss only one, and the two links would meet. -/
theorem Data.linked (h : Data G P) : ∃ a b, Good G a ∧ Good G b ∧ G.Adj a b := by
  obtain ⟨a,b,ne,ga,gb⟩ := h.many
  obtain ⟨c,e,dc⟩ := h.partner ga
  obtain ⟨d,f,dd⟩ := h.partner gb
  by_cases p : Good G c
  · exact ⟨a,c,ga,p,e⟩
  by_cases q : Good G d
  · exact ⟨b,d,gb,q,f⟩
  have badc : ¬ ∀ x, 4 ≤ freq G x → G.Adj c x := fun t => p ⟨dc,t⟩
  have badd : ¬ ∀ y, 4 ≤ freq G y → G.Adj d y := fun t => q ⟨dd,t⟩
  push Not at badc badd
  obtain ⟨x,dx,u⟩ := badc
  obtain ⟨y,dy,v⟩ := badd
  have eq := other ga e dc dx dy
  subst y
  have same := one_miss dx dc dd u v
  subst d
  exact (ne (matching h.size dc ga.1 gb.1 e.symm f.symm)).elim

/-- The four prices outside a linked pair total at least 49. -/
theorem Data.side (h : Data G P) (g : Good G a) (db : freq G b = 2) (e : G.Adj a b) :
    49 + P a b ≤ total P a := by
  have line (c) (i : c ∈ univ.erase a) :
      15 + (if G.Adj a c then 1 else 0) + (if c = b then P a b else 0) ≤
        P a c + freq G c + (if c = b then 14 else 0) := by
    by_cases eq : c = b
    · subst c
      simp only [ite_eq_left e,ite_eq_left (show b = b from rfl),db]
      omega
    simp only [ite_eq_right eq,add_zero]
    exact h.line g (mem_erase.mp i).1 fun f dc =>
      eq (matching h.size g.1 dc db f e)
  have low := sum_le_sum line
  have j : b ∈ univ.erase a := mem_erase.mpr ⟨e.ne.symm,mem_univ _⟩
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    sum_ite_eq',ite_eq_left j,sum_ite_eq',ite_eq_left j] at low
  obtain ⟨d,f⟩ := orders a h.size g.1
  unfold total
  omega

theorem Data.nine (h : Data G P) :
    ∃ a b, Good G a ∧ Good G b ∧ G.Adj a b ∧
      109 + P a b ≤ total P a + total P b := by
  obtain ⟨a,b,ga,gb,e⟩ := h.linked
  refine ⟨a,b,ga,gb,e,?_⟩
  have left := h.side ga gb.1 e
  have right := h.side gb ga.1 e.symm
  rw [h.symm b a] at right
  have price := h.lower a ga b e.ne.symm
  dsimp only at price
  rw [ite_eq_left e,gb.1] at price
  have : 11 ≤ P a b := price.2.2 rfl
  omega

/-- Data still needed from the actual restoration at a linked pair.
The shared price was included twice in the sum of the two rows. -/
def Cut (V : Type*) (P : Mark → Mark → ℕ) (a b : Mark) : Prop :=
  ∃ (A : SimpleGraph V) (S C M O T : Finset V) (r l u v E w g : ℕ),
    Linked110.Labels A S C M ∧ O.card = 18 ∧ S = C ∪ O ∪ M ∧
    Disjoint C O ∧ Disjoint O M ∧
    (∀ y ∈ O, (neighborsIn A O y).card ≤ 6) ∧ T ⊆ C ∧ Independent A T ∧
    total P a + total P b + u + v + E + 2*w ≤ P a b + 92 + r + 2*T.card + l + g ∧
    10 ≤ u + v + E + w ∧ g ≤ 1 ∧ r + links A O C + mass A C + l + T.card ≤ 35

theorem Data.impossible {V : Type*} [Fintype V] (h : Data G P)
    (cuts : ∀ a b, Good G a → Good G b → G.Adj a b → Cut V P a b) : False := by
  obtain ⟨a,b,ga,gb,e,low⟩ := h.nine
  obtain ⟨A,S,C,M,O,T,r,l,u,v,E,w,g,labels,rest,cover,co,om,cap,sub,ind,upper,partner,
    single,balance⟩ := cuts a b ga gb e
  have high := labels.nine rest cover co om cap sub ind (price := 109)
    (r := r) (l := l) (u := u) (v := v) (E := E) (b := w) (g := g)
    (by omega) partner single balance
  omega

end Erdos151.LinkedRows110
