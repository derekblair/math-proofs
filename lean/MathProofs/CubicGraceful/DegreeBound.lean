import MathProofs.CubicGraceful.Mass

/-! A labeled upper bound independent of the representatives. Peel one
positive-degree vertex, keeping it as an isolate on the same vertex set.
Its neighborhood and the residual graph determine the original graph. -/
namespace CubicGraceful.Peel
open Finset SimpleGraph

variable {n : ℕ}

noncomputable def nbr (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact G.neighborFinset v

@[simp] theorem mem_nbr {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ nbr G v ↔ G.Adj v w := by
  classical
  exact G.mem_neighborFinset v w

theorem count_nbr (G : SimpleGraph (Fin n)) (v : Fin n) :
    (nbr G v).card = Nat.card (G.neighborSet v) := by
  classical
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact G.card_neighborFinset_eq_degree v

def cut (G : SimpleGraph (Fin n)) (v : Fin n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ v ∧ y ≠ v ∧ G.Adj x y
  symm := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.ne rfl⟩

theorem cut_inj {G H : SimpleGraph (Fin n)} {v : Fin n} (he : nbr G v = nbr H v)
    (hg : cut G v = cut H v) : G = H := by
  have equiv (w : Fin n) : G.Adj v w ↔ H.Adj v w := by rw [← mem_nbr,he,mem_nbr]
  ext x y
  by_cases hx : x = v
  · subst x; exact equiv y
  by_cases hy : y = v
  · subst y; exact (G.adj_comm _ _).trans ((equiv x).trans (H.adj_comm _ _))
  have : (cut G v).Adj x y ↔ (cut H v).Adj x y := by rw [hg]
  simpa [cut,hx,hy] using this

theorem cut_degree (G : SimpleGraph (Fin n)) (v x : Fin n) :
    (nbr (cut G v) x).card =
      if x = v then 0 else (nbr G x).card - (if x ∈ nbr G v then 1 else 0) := by
  split
  next h =>
    apply card_eq_zero.mpr
    ext y
    simp [cut,h]
  next h =>
    have eq : nbr (cut G v) x = (nbr G x).erase v := by ext; simp [cut,h]
    rw [eq]
    split
    next hv => exact card_erase_of_mem (mem_nbr.mpr (mem_nbr.mp hv).symm)
    next hv =>
      rw [erase_eq_of_notMem (fun he => hv (mem_nbr.mpr (mem_nbr.mp he).symm)),Nat.sub_zero]

def Sep (A B C : Finset (Fin n)) := Disjoint A B ∧ Disjoint A C ∧ Disjoint B C

def deg (A B C : Finset (Fin n)) (x : Fin n) :=
  if x ∈ A then 1 else if x ∈ B then 2 else if x ∈ C then 3 else 0

abbrev Fits (A B C : Finset (Fin n)) :=
  {G : SimpleGraph (Fin n) // ∀ x, (nbr G x).card = deg A B C x}

abbrev Sizes := ℕ × ℕ × ℕ

abbrev Selection (A B C : Finset (Fin n)) (p : Sizes) :=
  ↥(powersetCard p.1 A) × ↥(powersetCard p.2.1 B) × ↥(powersetCard p.2.2 C)

variable {A B C : Finset (Fin n)} {p : Sizes}

abbrev Next (s : Selection A B C p) :=
  Fits ((A \ s.1.val) ∪ s.2.1.val) ((B \ s.2.1.val) ∪ s.2.2.val) (C \ s.2.2.val)

theorem next_sep {X Y Z : Finset (Fin n)} (sep : Sep A B C)
    (_hX : X ⊆ A) (hY : Y ⊆ B) (hZ : Z ⊆ C) :
    Sep ((A \ X) ∪ Y) ((B \ Y) ∪ Z) (C \ Z) := by
  simp only [Sep,Finset.disjoint_left,mem_sdiff,mem_union,Finset.subset_iff] at *
  grind

theorem next_card {X Y : Finset (Fin n)} (sep : Disjoint A B) (hX : X ⊆ A) (hY : Y ⊆ B) :
    ((A \ X) ∪ Y).card = A.card - X.card + Y.card := by
  rw [card_union_of_disjoint (sep.mono sdiff_subset hY),card_sdiff_of_subset hX]

theorem next_deg {N : Finset (Fin n)} (sep : Sep A B C) (x : Fin n) :
    deg ((A \ (N ∩ A)) ∪ (N ∩ B)) ((B \ (N ∩ B)) ∪ (N ∩ C)) (C \ (N ∩ C)) x =
    deg A B C x - (if x ∈ N then 1 else 0) := by
  simp only [Sep,Finset.disjoint_left,deg,mem_sdiff,mem_union,mem_inter] at *
  grind

theorem regroup {N : Finset (Fin n)} (h : N ⊆ A ∪ B ∪ C) :
    N ∩ A ∪ N ∩ B ∪ N ∩ C = N := by
  rw [← inter_union_distrib_left, ← inter_union_distrib_left,inter_eq_left.mpr h]

theorem split_card {N : Finset (Fin n)} (sep : Sep A B C) (h : N ⊆ A ∪ B ∪ C) :
    (N ∩ A).card + (N ∩ B).card + (N ∩ C).card = N.card := by
  rw [← card_union_of_disjoint (sep.1.mono inter_subset_right inter_subset_right),
    ← card_union_of_disjoint,regroup h]
  exact disjoint_union_left.mpr ⟨sep.2.1.mono inter_subset_right inter_subset_right,
    sep.2.2.mono inter_subset_right inter_subset_right⟩

abbrev Branch (A B C : Finset (Fin n)) (P : Finset Sizes) :=
  Σ p : ↥P, Σ s : Selection A B C p.val, Next s

def reconstruct {P : Finset Sizes} (b : Branch A B C P) :=
  (b.2.1.1.val ∪ b.2.1.2.1.val ∪ b.2.1.2.2.val,b.2.2.val)

theorem split_bound {U T W : Finset (Fin n)} {d : ℕ} {P : Finset Sizes}
    (v : Fin n) (sep : Sep A B C) (zero : deg A B C v = 0)
    (h : ∀ x, deg U T W x = if x = v then d else deg A B C x)
    (choices : ∀ i j k, i ≤ A.card → j ≤ B.card → k ≤ C.card →
      i+j+k = d → (i,j,k) ∈ P) :
    Nat.card (Fits U T W) ≤ Nat.card (Branch A B C P) := by
  have ex (G : Fits U T W) :
      ∃ b : Branch A B C P, reconstruct b = (nbr G.val v,cut G.val v) := by
    let N := nbr G.val v
    have sub : N ⊆ A ∪ B ∪ C := by
      intro x hx
      have adj := mem_nbr.mp hx
      have pos : 0 < (nbr G.val x).card := card_pos.mpr ⟨v,mem_nbr.mpr adj.symm⟩
      rw [G.property,h,ite_eq_right adj.ne.symm] at pos
      simp only [mem_union]
      unfold deg at pos
      grind
    have size : N.card = d := by simp [N,G.property,h]
    have ins := choices _ _ _ (card_le_card (show N ∩ A ⊆ A from inter_subset_right))
      (card_le_card (show N ∩ B ⊆ B from inter_subset_right))
      (card_le_card (show N ∩ C ⊆ C from inter_subset_right)) ((split_card sep sub).trans size)
    have spec (x : Fin n) : (nbr (cut G.val v) x).card =
        deg ((A \ (N ∩ A)) ∪ (N ∩ B)) ((B \ (N ∩ B)) ∪ (N ∩ C)) (C \ (N ∩ C)) x := by
      rw [cut_degree,G.property,h,next_deg sep]
      by_cases e : x = v
      · simp [e,zero]
      · simp [e,N]
    refine ⟨⟨⟨_,ins⟩,⟨⟨_,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩,
      ⟨_,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩,
      ⟨_,mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩⟩⟩,⟨_,spec⟩⟩,?_⟩
    exact Prod.ext (regroup sub) rfl
  choose f hf using ex
  apply Nat.card_le_card_of_injective f
  intro G H e
  have eq := (hf G).symm.trans ((congrArg reconstruct e).trans (hf H))
  exact Subtype.ext (cut_inj (congrArg Prod.fst eq) (congrArg Prod.snd eq))

abbrev Cost := ℕ → ℕ → ℕ → ℕ

/-- Evaluate each count before the recursive call. The kernel can then
share reductions for states reached by different deletion orders. -/
def forceNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | a+1 => f (a+1)

theorem forceNat_eq (f : ℕ → ℕ) (x : ℕ) : forceNat f x = f x := by cases x <;> rfl

def cached (f : Cost) (a b c : ℕ) :=
  forceNat (fun x => forceNat (fun y => forceNat (f x y) c) b) a

theorem cached_eq (f : Cost) : cached f = f := by
  funext a b c
  simp only [cached,forceNat_eq]

def term (f : Cost) (a b c : ℕ) (p : Sizes) :=
  if p.1 ≤ a ∧ p.2.1 ≤ b ∧ p.2.2 ≤ c then
    (a.choose p.1 * (b.choose p.2.1 * c.choose p.2.2)) *
      f (a-p.1+p.2.1) (b-p.2.1+p.2.2) (c-p.2.2)
  else 0

theorem branch_cost {P : Finset Sizes} (sep : Sep A B C) (f : Cost)
    (ih : ∀ X Y Z : Finset (Fin n), Sep X Y Z →
      X.card + Y.card + Z.card ≤ A.card + B.card + C.card →
      Nat.card (Fits X Y Z) ≤ f X.card Y.card Z.card) :
    Nat.card (Branch A B C P) ≤ ∑ p ∈ P, term f A.card B.card C.card p := by
  rw [Nat.card_sigma,← sum_finset_coe _ P]
  apply sum_le_sum
  intro q _
  rw [Nat.card_sigma]
  have legal (s : Selection A B C q.val) :
      q.val.1 ≤ A.card ∧ q.val.2.1 ≤ B.card ∧ q.val.2.2 ≤ C.card := by
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp s.1.property
    obtain ⟨sy,cy⟩ := mem_powersetCard.mp s.2.1.property
    obtain ⟨sz,cz⟩ := mem_powersetCard.mp s.2.2.property
    exact ⟨cx ▸ card_le_card sx,cy ▸ card_le_card sy,cz ▸ card_le_card sz⟩
  unfold term
  split
  next h =>
    have size : Fintype.card (Selection A B C q.val) =
        A.card.choose q.val.1 * (B.card.choose q.val.2.1 * C.card.choose q.val.2.2) := by
      simp only [Selection,Fintype.card_prod,Fintype.card_coe,card_powersetCard]
    rw [← size,← smul_eq_mul,← card_univ,← sum_const]
    apply sum_le_sum
    intro s _
    obtain ⟨sx,cx⟩ := mem_powersetCard.mp s.1.property
    obtain ⟨sy,cy⟩ := mem_powersetCard.mp s.2.1.property
    obtain ⟨sz,cz⟩ := mem_powersetCard.mp s.2.2.property
    have bound := ih _ _ _ (next_sep sep sx sy sz)
    rw [next_card sep.1 sx sy,next_card sep.2.2 sy sz,card_sdiff_of_subset sz,cx,cy,cz] at bound
    exact bound (by omega)
  next h => exact le_of_eq (sum_eq_zero fun s _ => (h (legal s)).elim)

/-- Prefer a vertex of *lowest* positive degree. There are at most
three different degree profiles for its neighbors in each case. -/
def budget : ℕ → Cost
  | 0 => fun _ _ _ => 1
  | t+1 => fun a b c =>
    if a ≠ 0 then
      term (cached (budget t)) (a-1) b c (1,0,0) + term (cached (budget t)) (a-1) b c (0,1,0) +
      term (cached (budget t)) (a-1) b c (0,0,1)
    else if b ≠ 0 then
      term (cached (budget t)) 0 (b-1) c (0,2,0) + term (cached (budget t)) 0 (b-1) c (0,1,1) +
      term (cached (budget t)) 0 (b-1) c (0,0,2)
    else if c ≠ 0 then term (cached (budget t)) 0 0 (c-1) (0,0,3)
    else 1

theorem empty_bound : Nat.card (Fits (∅ : Finset (Fin n)) ∅ ∅) ≤ 1 := by
  have eq (G : Fits (∅ : Finset (Fin n)) ∅ ∅) : G.val = ⊥ := by
    ext x y
    rw [← mem_nbr,show nbr G.val x = ∅ from card_eq_zero.mp (by simpa [deg] using G.property x)]
    simp
  simpa using Nat.card_le_card_of_injective (fun _ : Fits (∅ : Finset (Fin n)) ∅ ∅ => ())
    (fun G H _ => Subtype.ext ((eq G).trans (eq H).symm))

theorem bound (t : ℕ) (sep : Sep A B C) (size : A.card + B.card + C.card ≤ t) :
    Nat.card (Fits A B C) ≤ budget t A.card B.card C.card := by
  induction t generalizing A B C with
  | zero =>
    rw [show A = ∅ from card_eq_zero.mp (by omega),show B = ∅ from card_eq_zero.mp (by omega),
      show C = ∅ from card_eq_zero.mp (by omega)]
    exact empty_bound
  | succ t ih =>
    rw [budget,cached_eq]
    by_cases ha : A.card ≠ 0
    · obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero ha)
      have s : Sep (A.erase v) B C :=
        ⟨sep.1.mono_left (erase_subset _ _),sep.2.1.mono_left (erase_subset _ _),sep.2.2⟩
      have e := card_erase_of_mem hv
      have h := split_bound (U := A) (T := B) (W := C) (d := 1)
        (P := {(1,0,0),(0,1,0),(0,0,1)}) v s
        (by simp [deg,Finset.disjoint_left.mp sep.1 hv,Finset.disjoint_left.mp sep.2.1 hv])
        (by intro x; by_cases hx : x = v <;> simp [deg,hx,hv])
        (by intro i j k _ _ _ eq; simp; omega)
      have r := h.trans (branch_cost s (budget t) (fun X Y Z sp sz => ih sp (by omega)))
      simpa [e,ha,add_assoc] using r
    rw [not_not] at ha
    have eA := card_eq_zero.mp ha; subst A
    by_cases hb : B.card ≠ 0
    · obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
      have s : Sep ∅ (B.erase v) C :=
        ⟨disjoint_empty_left _,disjoint_empty_left _,sep.2.2.mono_left (erase_subset _ _)⟩
      have e := card_erase_of_mem hv
      have h := split_bound (U := ∅) (T := B) (W := C) (d := 2)
        (P := {(0,2,0),(0,1,1),(0,0,2)}) v s
        (by simp [deg,Finset.disjoint_left.mp sep.2.2 hv])
        (by intro x; by_cases hx : x = v <;> simp [deg,hx,hv])
        (by intro i j k hi _ _ eq; simp at hi ⊢; omega)
      have r := h.trans (branch_cost s (budget t) (fun X Y Z sp sz => ih sp (by omega)))
      simpa [e,hb,add_assoc] using r
    rw [not_not] at hb
    have eB := card_eq_zero.mp hb; subst B
    by_cases hc : C.card ≠ 0
    · obtain ⟨v,hv⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
      have s : Sep ∅ ∅ (C.erase v) := by simp [Sep]
      have e := card_erase_of_mem hv
      have h := split_bound (U := ∅) (T := ∅) (W := C) (d := 3)
        (P := {(0,0,3)}) v s (by simp [deg])
        (by intro x; by_cases hx : x = v <;> simp [deg,hx,hv])
        (by intro i j k hi hj _ eq; simp at hi hj ⊢; omega)
      have r := h.trans (branch_cost s (budget t) (fun X Y Z sp sz => ih sp (by omega)))
      simpa [e,hc] using r
    rw [not_not] at hc
    rw [card_eq_zero.mp hc]
    simpa using (empty_bound (n := n))

theorem all_bound (n : ℕ) :
    Nat.card {G : SimpleGraph (Fin n) // Cubic G} ≤ budget n 0 0 n := by
  have eq : {G : SimpleGraph (Fin n) // Cubic G} = Fits ∅ ∅ (univ : Finset (Fin n)) := by
    unfold Fits Cubic
    simp [deg,count_nbr]
  rw [eq]
  simpa using bound (C := (univ : Finset (Fin n))) (A := ∅) (B := ∅) n
    (by simp [Sep]) (by simp)

theorem all14 : Nat.card {G : SimpleGraph (Fin 14) // Cubic G} ≤ 19506631814670 :=
  (all_bound 14).trans (by decide +kernel)

theorem all16 : Nat.card {G : SimpleGraph (Fin 16) // Cubic G} ≤ 50262958713792825 :=
  (all_bound 16).trans (by decide +kernel)

theorem all18 : Nat.card {G : SimpleGraph (Fin 18) // Cubic G} ≤ 187747837889699887800 :=
  (all_bound 18).trans (by decide +kernel)

theorem all20 : Nat.card {G : SimpleGraph (Fin 20) // Cubic G} ≤ 976273961160363172131825 :=
  (all_bound 20).trans (by decide +kernel)

end CubicGraceful.Peel
