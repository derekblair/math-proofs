import MathProofs.C10StrongClique.Seven.Exclusion

/-!
# A bound using lower and upper support graphs

Charge one primary endpoint per active pair. The lower graph certifies a
discount for edges between primaries. The upper graph bounds what is left
inside the support. An exterior edge at a secondary is possible only if
both ends of its pair use the very same exterior vertex.
-/

namespace C10Profile.Seven

open Finset SimpleGraph
open C8Skeleton (Graph)

abbrev Pick := Fin 7 → Bool

def Valid (a : ℕ) (f : Pick) :=
  ∀ i, active a (i,!(f i)) = true → active a (i,f i) = true

instance (a f) : Decidable (Valid a f) := by unfold Valid; infer_instance

def primary (a : ℕ) (f : Pick) (p : P) : Bool :=
  active a p && (p.2 == f p.1)

def centers (a : ℕ) (f : Pick) := univ.filter fun p => primary a f p = true

def earlier (g : Graph) (a : ℕ) (f : Pick) (p : P) :=
  (centers a f).filter fun q => num q < num p ∧ conn g p q = true

def leftInside (u : Graph) (a : ℕ) (f : Pick) :=
  (univ : Finset (P × P)).filter fun t =>
    num t.1 < num t.2 ∧ primary a f t.1 = false ∧ primary a f t.2 = false ∧
      conn u t.1 t.2 = true

def spare (a b : ℕ) (f : Pick) :=
  (univ : Finset P).filter fun p =>
    primary a f p = false ∧ active a p = true ∧ active a (mate p) = true ∧
      active b p = false

def cost (g u : Graph) (a b d : ℕ) (f : Pick) :=
  (∑ p ∈ centers a f, (d-(earlier g a f p).card)) +
    (leftInside u a f).card + (spare a b f).card

theorem gain {g u a b f} {d : ℕ} (hd : 11 ≤ d) (ok : cost g u a b 11 f ≤ 63) :
    cost g u a b d f ≤ 9*d-36 := by
  have h : (centers a f).card ≤ 7 := by
    have incl : centers a f ⊆ univ.image (fun i : Fin 7 => (i,f i)) := by
      rintro ⟨i,x⟩ hx
      have eq : x = f i := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp (mem_filter.mp hx).2).2
      exact mem_image.mpr ⟨i,mem_univ _,by rw [eq]⟩
    simpa using (card_le_card incl).trans card_image_le
  have t : (∑ p ∈ centers a f, (d-(earlier g a f p).card)) ≤
      ∑ p ∈ centers a f, (11-(earlier g a f p).card + (d-11)) :=
    sum_le_sum (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at t
  have := Nat.mul_le_mul_right (d-11) h
  unfold cost at *
  omega

variable {V : Type} {G H : SimpleGraph V} {c : P ↪ V} {g u : Graph} {a b : ℕ}

def Uses (H : SimpleGraph V) (c : P ↪ V) (p : P) :=
  ∃ z, Off c z ∧ H.Adj (c p) z

theorem choose_primary (allow : ∀ p, Uses H c p → active a p = true) :
    ∃ f, Valid a f ∧ ∀ p, Uses H c p → primary a f p = false →
      primary a f (mate p) = true ∧ Uses H c (mate p) := by
  classical
  let f (i : Fin 7) := if Uses H c (i,true) then true else
    if Uses H c (i,false) then false else active a (i,true)
  refine ⟨f,?_,?_⟩
  · intro i
    dsimp only [f]
    split
    · rename_i h; exact fun _ => allow _ h
    split
    · rename_i h; exact fun _ => allow _ h
    cases e : active a (i,true) <;> simp [e]
  · rintro ⟨i,x⟩ h hno
    have e := allow _ h
    by_cases hi : Uses H c (i,true)
    · cases x
      · exact ⟨by simpa [primary,f,hi,mate] using allow _ hi,hi⟩
      · simp [primary,f,hi,e] at hno
    · cases x
      · simp [primary,f,hi,h,e] at hno
      · exact (hi h).elim

theorem bound [Fintype V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    {d : ℕ} (M : Model G H c g) (sub : H ≤ G)
    (cap : ∀ v, G.degree v ≤ d) (small : C10Profile.SmallMatching H 7)
    (upper : ∀ p q, G.Adj (c p) (c q) → conn u p q = true)
    (allow : ∀ p, Uses H c p → active a p = true)
    (cross : ∀ p, active b p = true → ∀ z, Off c z → G.Adj z (c p) →
      G.Adj z (c (mate p)) → False)
    (hd : 11 ≤ d) (test : ∀ f, Valid a f → cost g u a b 11 f ≤ 63) :
    H.edgeFinset.card ≤ 9*d-36 := by
  classical
  obtain ⟨f,valid,good⟩ := choose_primary allow
  have base := M.basic small
  let S := centers a f
  let N (p : P) := G.neighborFinset (c p) \ (earlier g a f p).map c
  let X := (S.sigma N).image fun t => s(c t.1,t.2)
  let Y := (leftInside u a f).image fun t => s(c t.1,c t.2)
  let R (p : P) := (H.neighborFinset (c p)).filter (Off c)
  let Z := ((spare a b f).sigma R).image fun t => s(c t.1,t.2)
  have nc (p : P) : (N p).card ≤ d-(earlier g a f p).card := by
    have incl : (earlier g a f p).map c ⊆ G.neighborFinset (c p) := by
      intro v hv
      obtain ⟨q,hq,rfl⟩ := mem_map.mp hv
      exact (G.mem_neighborFinset _ _).mpr (M.edge p q (mem_filter.mp hq).2.2)
    dsimp only [N]
    rw [card_sdiff_of_subset incl,card_map,card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (cap _) _
  have xc : X.card ≤ ∑ p ∈ S, (d-(earlier g a f p).card) := by
    apply card_image_le.trans
    rw [card_sigma]; exact sum_le_sum fun i _ => nc i
  have yc : Y.card ≤ (leftInside u a f).card := card_image_le
  have rc (p : P) (hp : p ∈ spare a b f) : (R p).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨ev,ov⟩ := mem_filter.mp hv
    obtain ⟨ew,ow⟩ := mem_filter.mp hw
    have h := (H.mem_neighborFinset _ _).mp ev
    obtain ⟨_,z,oz,j⟩ := good p ⟨v,ov,h⟩ (mem_filter.mp hp).2.1
    exact (base.2 p _ _ ov oz h j).trans
      (base.2 p _ _ ow oz ((H.mem_neighborFinset _ _).mp ew) j).symm
  have zc : Z.card ≤ (spare a b f).card := by
    apply card_image_le.trans
    rw [card_sigma]
    simpa using (sum_le_sum rc)
  have pay (p : P) (v : V) (h : H.Adj (c p) v) (hp : primary a f p = true)
      (ok : v ∉ (earlier g a f p).map c) : s(c p,v) ∈ X :=
    mem_image.mpr ⟨⟨p,v⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,hp⟩,
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (sub h),ok⟩⟩,rfl⟩
  have inside (p q : P) (h : H.Adj (c p) (c q)) (lt : num p < num q) :
      s(c p,c q) ∈ X ∪ Y := by
    by_cases hp : primary a f p = true
    · apply mem_union_left _ (pay p _ h hp _)
      intro hm
      obtain ⟨r,hr,e⟩ := mem_map.mp hm
      have := (mem_filter.mp hr).2.1
      have eq := c.injective e
      subst r; omega
    by_cases hq : primary a f q = true
    · rw [Sym2.eq_swap]
      apply mem_union_left _ (pay q _ h.symm hq _)
      intro hm
      obtain ⟨r,hr,e⟩ := mem_map.mp hm
      have eq := c.injective e
      subst r
      exact hp (mem_filter.mp (mem_filter.mp hr).1).2
    exact mem_union_right _ (mem_image.mpr ⟨(p,q),mem_filter.mpr ⟨mem_univ _,
      lt,Bool.eq_false_iff.mpr hp,Bool.eq_false_iff.mpr hq,upper p q (sub h)⟩,rfl⟩)
  have hit (p : P) (v : V) (h : H.Adj (c p) v) : s(c p,v) ∈ (X ∪ Y) ∪ Z := by
    by_cases ov : Off c v
    · by_cases hp : primary a f p = true
      · refine mem_union_left _ (mem_union_left _ (pay p _ h hp ?_))
        rintro hm
        obtain ⟨q,_,e⟩ := mem_map.mp hm
        exact ov _ e.symm
      have uses : Uses H c p := ⟨v,ov,h⟩
      have no := Bool.eq_false_iff.mpr hp
      obtain ⟨_,use'⟩ := good p uses no
      have miss : active b p = false := by
        apply Bool.eq_false_iff.mpr
        intro hb
        obtain ⟨z,oz,j⟩ := use'
        have eq := base.2 p _ _ ov oz h j
        subst z
        exact cross p hb v ov (sub h).symm (sub j).symm
      exact mem_union_right _ (mem_image.mpr ⟨⟨p,v⟩,mem_sigma.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,no,allow _ uses,allow _ use',miss⟩,
        mem_filter.mpr ⟨(H.mem_neighborFinset _ _).mpr h,ov⟩⟩,rfl⟩)
    unfold Off at ov
    push Not at ov
    obtain ⟨q,rfl⟩ := ov
    have ni : ∀ i j, num i = num j → i = j := by decide +kernel
    apply mem_union_left
    rcases lt_or_gt_of_ne (show num p ≠ num q from fun e => h.ne (congrArg c (ni _ _ e))) with l|l
    · exact inside p q h l
    · rw [Sym2.eq_swap]; exact inside q p h.symm l
  have incl : H.edgeFinset ⊆ (X ∪ Y) ∪ Z := by
    intro e
    induction e using Sym2.inductionOn with
    | _ v w =>
      intro he
      have h := H.mem_edgeSet.mp (mem_edgeFinset.mp he)
      by_cases ov : Off c v
      · have ow : ¬ Off c w := base.1 h ov
        unfold Off at ow
        push Not at ow
        obtain ⟨p,rfl⟩ := ow
        rw [Sym2.eq_swap]
        exact hit p _ h.symm
      unfold Off at ov
      push Not at ov
      obtain ⟨p,rfl⟩ := ov
      exact hit p _ h
  apply le_trans _ (gain hd (test f valid))
  exact (card_le_card incl).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add xc yc)) zc))

end C10Profile.Seven
