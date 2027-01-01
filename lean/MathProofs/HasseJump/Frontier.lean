import MathProofs.HasseJump.Treewidth

/-! # Width certificates using only the ancestor matrix

Row x retains x and the strict ancestors incident to the subtree at x.
The graph need not be symmetric. -/

namespace HasseJump.Frontier
open Finset HasseTreedepth

variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]
  (r : V → V → Bool) (t : ℕ)

def bag (x : V) : Finset V :=
  univ.filter fun y => r x y ∧ (x = y ∨ ∃ z, r z x ∧ (G z y ∨ G y z))

theorem mem (x y : V) :
    y ∈ bag G r x ↔ r x y ∧ (x = y ∨ ∃ z, r z x ∧ (G z y ∨ G y z)) := by
  simp [bag]

def Valid : Prop :=
  (∀ x, r x x) ∧
  (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, r x y → r y x → x = y) ∧
  (∀ x y z, r x y → r x z → r y z ∨ r z y) ∧
  (∀ x y, G x y → r x y ∨ r y x) ∧
  ∀ x, (bag G r x).card ≤ t + 1

instance : Decidable (Valid G r t) := by unfold Valid; infer_instance

theorem sound (h : Valid G r t) :
    ∃ D : Decomposition G t, ∃ e : V ≃ D.Node, (∀ x, D.home x = e x) ∧
      (∀ x, D.bag (e x) = bag G r x) ∧
      ∀ x y, Anc D.forest.parent (e x) (e y) ↔ r x y := by
  obtain ⟨re,tr,anti,lin,edges,small⟩ := h
  obtain ⟨F,hF⟩ := forest_of_order (G := fun _ _ => False) (d := Fintype.card V)
    (fun x y => r x y) re (fun {_ _ _} => tr _ _ _) (fun {_ _} => anti _ _)
    (fun {_ _ _} => lin _ _ _) (fun _ _ h => h.elim) (fun _ s _ => card_le_univ s)
  have self (x) : x ∈ bag G r x := (mem _ _ _ _).mpr ⟨re x, .inl rfl⟩
  refine ⟨⟨V, inferInstance, _, F, bag G r, small, id, self,
    fun i x hx => (hF _ _).mpr ((mem _ _ _ _).mp hx).1, ?_, ?_⟩,
    Equiv.refl V, fun _ => rfl, fun _ => rfl, hF⟩
  · intro i j x hx hij hjx
    have a := (hF _ _).mp hij
    have b : r j x := (hF _ _).mp hjx
    refine (mem _ _ _ _).mpr ⟨b, ?_⟩
    rcases ((mem _ _ _ _).mp hx).2 with rfl | ⟨z,hz,he⟩
    · exact .inl (anti _ _ b a)
    · exact .inr ⟨z,tr _ _ _ hz a,he⟩
  · intro x y hxy
    rcases edges x y hxy with h | h
    · exact ⟨x,self x,(mem _ _ _ _).mpr ⟨h,.inr ⟨x,re x,.inl hxy⟩⟩⟩
    · exact ⟨y,(mem _ _ _ _).mpr ⟨h,.inr ⟨y,re y,.inr hxy⟩⟩,self y⟩

theorem complete (D : Decomposition G t) : ∃ a, Valid G a t := by
  classical
  obtain ⟨F,hF⟩ := forest_of_index D (Fintype.equivFin V).toEmbedding
  let a := fun x y => decide (Anc F.parent x y)
  have eq (x y) : a x y ↔ Anc F.parent x y := by simp [a]
  have up {x y} (h : a x y) := ((hF x y).mp ((eq x y).mp h)).1
  refine ⟨a,fun x => (eq _ _).mpr .refl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z h k
    exact (eq _ _).mpr (((eq _ _).mp h).trans ((eq _ _).mp k))
  · intro x y h k
    rcases ancestor_depth F ((eq _ _).mp h) with e | l
    · exact e
    rcases ancestor_depth F ((eq _ _).mp k) with e | m
    · exact e.symm
    · omega
  · intro x y z h k
    exact (common_path ((eq _ _).mp h) ((eq _ _).mp k)).imp (eq _ _).mpr (eq _ _).mpr
  · intro x y h
    exact (F.comparable _ _ h).imp (eq _ _).mpr (eq _ _).mpr
  · intro x
    refine (card_le_card ?_).trans (D.small (D.home x))
    intro y hy
    obtain ⟨h,he⟩ := (mem _ _ _ _).mp hy
    rcases he with rfl | ⟨z,hz,hzy⟩
    · exact D.occurs _
    have both : ∃ i, z ∈ D.bag i ∧ y ∈ D.bag i := by
      rcases hzy with g | g
      · exact D.edge _ _ g
      · obtain ⟨i,u,v⟩ := D.edge _ _ g
        exact ⟨i,v,u⟩
    obtain ⟨i,u,v⟩ := both
    exact D.connected _ _ _ v ((D.above _ _ u).trans (up hz)) (up h)

/-- Enumerate assignments to ordered pairs, defaulting to false elsewhere. -/
def matrices : List (V × V) → List (V → V → Bool)
  | [] => [fun _ _ => false]
  | p :: ps => [false,true].flatMap fun b =>
      (matrices ps).map fun a x y => if (x,y) = p then b else a x y

omit [Fintype V] in
theorem matrices_cover (ps : List (V × V)) :
    ∃ a ∈ matrices ps, ∀ x y, (x,y) ∈ ps → a x y = r x y := by
  induction ps with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons p ps ih =>
    obtain ⟨a,ha,h⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨r p.1 p.2,by simp, List.mem_map.mpr ⟨a,ha,rfl⟩⟩,?_⟩
    intro x y hxy
    split
    · next e => subst p; rfl
    · next ne => exact h _ _ ((List.mem_cons.mp hxy).resolve_left ne)

omit [Fintype V] in
theorem matrices_length (ps : List (V × V)) : (matrices ps).length = 2 ^ ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [matrices, ih, pow_succ, Nat.mul_two]

def search (xs : List V) :=
  (matrices (xs.flatMap fun x => xs.map fun y => (x,y))).find? fun a => decide (Valid G a t)

theorem search_some {xs : List V} (h : search G t xs = some r) : Valid G r t :=
  of_decide_eq_true (List.find?_some (p := fun a => decide (Valid G a t)) h)

theorem search_none (xs : List V) (all : ∀ x, x ∈ xs) :
    search G t xs = none ↔ ¬TreewidthLE G t := by
  rw [search, List.find?_eq_none]
  constructor
  · rintro reject ⟨D⟩
    obtain ⟨a,ha⟩ := complete G t D
    obtain ⟨b,hb,eq⟩ := matrices_cover a (xs.flatMap fun x => xs.map fun y => (x,y))
    have e : b = a := funext fun x => funext fun y =>
      eq x y (List.mem_flatMap.mpr ⟨x,all x,List.mem_map.mpr ⟨y,all y,rfl⟩⟩)
    subst b
    exact reject _ hb (decide_eq_true ha)
  · intro no a _ h
    obtain ⟨D,_⟩ := sound G a t (of_decide_eq_true h)
    exact no ⟨D⟩

/-- No strict ancestor on the child boundary is lost before the parent.
In fact any intervening ancestor can serve as the parent here. -/
theorem propagate (h : Valid G r t) {x p y : V} (hp : r x p) (hy : r p y)
    (m : y ∈ bag G r x) : y ∈ bag G r p := by
  refine (mem _ _ _ _).mpr ⟨hy,?_⟩
  rcases ((mem _ _ _ _).mp m).2 with rfl | ⟨z,hz,he⟩
  · exact .inl (h.2.2.1 _ _ hy hp)
  · exact .inr ⟨z,h.2.1 _ _ _ hz hp,he⟩

theorem separator (h : Valid G r t) {x p : V} (hp : r x p)
    (next : ∀ y, r x y → y ≠ x → r p y) :
    (bag G r x).erase x ⊆ bag G r p := by
  intro y hy
  obtain ⟨ne,m⟩ := mem_erase.mp hy
  exact propagate G r t h hp (next y ((mem _ _ _ _).mp m).1 ne) m

end HasseJump.Frontier

namespace HasseJump.Frontier

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Reindex a state onto an arbitrary ordered subbag. Recompute ranks since
discarding positions can change the sizes of all lower sets. -/
def project (B A : List V) (s : State) : State :=
  ⟨codeL A (fun x => s.g.getD (B.idxOf x) 0),
   A.map (fun x => s.ib.getD (B.idxOf x) false),
   A.map (fun x => s.ob.getD (B.idxOf x) false)⟩

theorem project_state (B A : List V) (nd : B.Nodup) (sub : A ⊆ B)
    (S : V → V → Bool) (lam : V → ℕ) :
    project B A (stateOf S B lam) = stateOf S A lam := by
  unfold project stateOf
  rw [State.mk.injEq]
  refine ⟨List.map_congr_left ?_,List.map_congr_left ?_,List.map_congr_left ?_⟩
  · intro x hx
    refine congrArg List.length (List.filter_congr fun y hy => ?_)
    rw [decide_eq_decide]
    exact (codeL_mono B lam nd (sub hy) (sub hx)).1
  · exact fun _ hx => inBits_getD S B (sub hx)
  · exact fun _ hx => outBits_getD S B (sub hx)

def restrictTable (B A : List V) (T : Table) : Table :=
  T.map fun e => (project B A e.1,e.2)

theorem restrict_correct {B A : List V} (nd : B.Nodup) (sub : A ⊆ B)
    {wt : V × V → ℕ} {E : V → V → Bool} {T : Table} (h : Correct wt E B T) :
    Correct wt E A (restrictTable B A T) := by
  constructor
  · intro e he
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
    obtain ⟨S,l,hr,hw,hs⟩ := h.real d hd
    exact ⟨S,l,hr,hw,by rw [hs,project_state B A nd sub]⟩
  · intro S l hr
    obtain ⟨w,hw,le⟩ := h.cover S l hr
    exact ⟨w,List.mem_map.mpr ⟨_,hw,by rw [project_state B A nd sub]⟩,le⟩

end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset
variable {V : Type} [DecidableEq V] [Fintype V]

def expand (A B : List V) (s : State) (g : List ℕ) : State :=
  ⟨g,B.map fun x => if x ∈ A then s.ib.getD (A.idxOf x) false else false,
     B.map fun x => if x ∈ A then s.ob.getD (A.idxOf x) false else false⟩

theorem expand_state {A B : List V} {S E : V → V → Bool} {l : V → ℕ}
    (sep : ∀ x ∈ endsOf E, x ∈ B → x ∈ A) (hr : Real E S l) (m : V → ℕ) :
    expand A B (stateOf S A l) (codeL B m) = stateOf S B m := by
  unfold expand stateOf
  rw [State.mk.injEq]
  refine ⟨rfl,List.map_congr_left ?_,List.map_congr_left ?_⟩
  · intro x hx
    split
    · next h => exact inBits_getD S A h
    · next h =>
      exact (decide_eq_false fun ⟨y,hy⟩ => h (sep x (arcsOf_true (hr.1 y x hy)).2 hx)).symm
  · intro x hx
    split
    · next h => exact outBits_getD S A h
    · next h =>
      exact (decide_eq_false fun ⟨y,hy⟩ => h (sep x (arcsOf_true (hr.1 x y hy)).1 hx)).symm

theorem relabel {A B : List V} (na : A.Nodup) (sub : A ⊆ B)
    {S E : V → V → Bool} {l m : V → ℕ}
    (sep : ∀ x ∈ endsOf E, x ∈ B → x ∈ A) (hr : Real E S l)
    (eq : codeL A m = codeL A l) :
    ∃ k, Real E S k ∧ codeL B m = codeL B k := by
  have agree : ∀ x ∈ A.toFinset, lvl A.toFinset m (m x) = lvl A.toFinset l (l x) := by
    intro x hx
    have h := idxOf_lt_length (List.mem_toFinset.mp hx)
    have u := codeL_getD_lvl A m na h
    have v := codeL_getD_lvl A l na h
    rw [List.getElem_idxOf h] at u v
    rw [← u,← v,eq]
  obtain ⟨k,_,left,right⟩ := exists_glue A.toFinset B.toFinset (A.toFinset ∪ endsOf E)
    m l (fun _ h => List.mem_toFinset.mpr (sub (List.mem_toFinset.mp h)))
    subset_union_left (fun x hx h => (mem_union.mp h).elim id fun e =>
      List.mem_toFinset.mpr (sep x e (List.mem_toFinset.mp hx))) agree
  refine ⟨k,⟨hr.1,hr.2.1,hr.2.2.1,?_⟩,?_⟩
  · intro x y h
    obtain ⟨a,b⟩ := arcsOf_true h
    have e := right x (mem_union_right _ a) y (mem_union_right _ b)
    have q := hr.2.2.2 x y h
    exact ⟨fun p => e.2.mpr (q.1 p),fun p =>
      lt_of_le_of_ne (e.1.mpr (q.2 p).le) (fun t => (q.2 p).ne (e.2.mp t))⟩
  · refine List.map_congr_left fun x hx => congrArg List.length (List.filter_congr fun y hy => ?_)
    rw [decide_eq_decide]
    exact (left y (List.mem_toFinset.mpr hy) x (List.mem_toFinset.mpr hx)).1.symm

def extendTable (A B : List V) (T : Table) : Table :=
  T.flatMap fun e => (allCodes B.length).flatMap fun g =>
    let s := expand A B e.1 g
    if project B A s = e.1 then [(s,e.2)] else []

theorem extend_correct {A B : List V} (na : A.Nodup) (nb : B.Nodup) (sub : A ⊆ B)
    {wt : V × V → ℕ} {E : V → V → Bool} {T : Table}
    (sep : ∀ x ∈ endsOf E, x ∈ B → x ∈ A) (h : Correct wt E A T) :
    Correct wt E B (extendTable A B T) := by
  constructor
  · intro e he
    obtain ⟨d,hd,hg⟩ := List.mem_flatMap.mp he
    obtain ⟨g,memg,he⟩ := List.mem_flatMap.mp hg
    obtain ⟨S,l,hr,hw,hs⟩ := h.real d hd
    obtain ⟨m,rfl⟩ := exists_codeL B nb memg
    simp only [hs,expand_state sep hr m,project_state B A nb sub] at he
    split at he
    · next eq =>
      obtain rfl := List.mem_singleton.mp he
      obtain ⟨k,hk,ec⟩ := relabel na sub sep hr (m := m) (congrArg State.g eq)
      exact ⟨S,k,hk,hw,by simp only [stateOf,ec]⟩
    · contradiction
  · intro S l hr
    obtain ⟨w,hw,le⟩ := h.cover S l hr
    refine ⟨w,List.mem_flatMap.mpr ⟨_,hw,List.mem_flatMap.mpr
      ⟨_,codeL_mem_allCodes B l nb,?_⟩⟩,le⟩
    simp only [expand_state sep hr l,project_state B A nb sub,ite_true,List.mem_singleton]

/-- Merge one child on C into a partial parent table on B. -/
def absorb (B C : List V) (P T : Table) : Table :=
  let A := B.filter (· ∈ C)
  join (allStates B.length) P (extendTable A B (restrictTable C A T))

theorem absorb_correct {B C : List V} (nb : B.Nodup) (nc : C.Nodup)
    {wt : V × V → ℕ} {E F : V → V → Bool} {P T : Table}
    (apart : Apart B E F) (boundary : ∀ x ∈ endsOf F, x ∈ B → x ∈ C)
    (hp : Correct wt E B P) (ht : Correct wt F C T) :
    Correct wt (unionR E F) B (absorb B C P T) := by
  let A := B.filter (· ∈ C)
  have ac : A ⊆ C := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have ab : A ⊆ B := fun _ h => (List.mem_filter.mp h).1
  apply join_correct wt B nb E F apart (fun _ => Iff.rfl) hp
  exact extend_correct (nb.filter _) nb ab (fun x hx h => List.mem_filter.mpr
    ⟨h,decide_eq_true (boundary x hx h)⟩) (restrict_correct nc ac ht)

omit [Fintype V] in
theorem absorb_length (B C : List V) (P T : Table) :
    (absorb B C P T).length ≤ B.length ^ B.length * 4 ^ B.length :=
  (length_join_le _ _ _).trans (length_allStates_le _)

end HasseJump.Frontier

namespace HasseJump.Frontier
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → V → Prop) [DecidableRel G]
  (r : V → V → Bool) {t : ℕ}

/-- Every nonempty subset of C closed under internal edges is all of C. -/
def ConnectedSet (C : Finset V) : Prop :=
  ∀ P : V → Prop, (∃ x ∈ C, P x) →
    (∀ x ∈ C, ∀ y ∈ C, P x → G x y ∨ G y x → P y) → ∀ x ∈ C, P x

def below (x : V) := univ.filter fun y => r y x

theorem below_strict (h : Valid G r t) {x y : V} (a : r x y) (ne : x ≠ y) :
    (below r x).card < (below r y).card := by
  apply card_lt_card
  simp only [Finset.ssubset_def,Finset.subset_iff,below,mem_filter,mem_univ,true_and]
  exact ⟨fun z hz => h.2.1 _ _ _ hz a, fun sub => ne (h.2.2.1 _ _ a (sub (h.1 y)))⟩

theorem top_connected (h : Valid G r t) {C : Finset V} (hc : ConnectedSet G C)
    (hn : C.Nonempty) : ∃ x ∈ C, C ⊆ below r x := by
  obtain ⟨x,hx,m⟩ := exists_max_image C (fun y => (below r y).card) hn
  refine ⟨x,hx,?_⟩
  have a : ∀ y ∈ C, r y x := by
    apply hc (fun y => r y x) ⟨x,hx,h.1 x⟩
    intro u _ v hv hu edge
    have cmp : r u v ∨ r v u := edge.elim (h.2.2.2.2.1 _ _) (fun e => (h.2.2.2.2.1 _ _ e).symm)
    rcases cmp with uv | vu
    · rcases h.2.2.2.1 _ _ _ hu uv with xv | vx
      · by_cases e : x = v
        · exact e ▸ h.1 x
        exact False.elim ((m v hv).not_gt (below_strict G r h xv e))
      · exact vx
    · exact h.2.1 _ _ _ vu hu
  exact fun y hy => mem_filter.mpr ⟨mem_univ _,a y hy⟩

def Balanced (W S : Finset V) : Prop :=
  ∀ C, ConnectedSet G C → Disjoint C S → 2 * (C ∩ W).card ≤ W.card

/-- A smallest heavy subtree supplies a balanced bag for any terminal set. -/
theorem balanced_bag (h : Valid G r t) (W : Finset V) :
    ∃ S : Finset V, S.card ≤ t + 1 ∧ Balanced G W S ∧ (S = ∅ ∨ ∃ x, S = bag G r x) := by
  let heavy := univ.filter fun x => W.card < 2 * (below r x ∩ W).card
  have top (C : Finset V) (hc : ConnectedSet G C) (big : W.card < 2 * (C ∩ W).card) :
      ∃ x ∈ C, x ∈ heavy := by
    have pos : 0 < (C ∩ W).card := by omega
    obtain ⟨a,ha⟩ := card_pos.mp pos
    obtain ⟨x,hx,sub⟩ := top_connected G r h hc ⟨a,(mem_inter.mp ha).1⟩
    exact ⟨x,hx,mem_filter.mpr ⟨mem_univ _,big.trans_le
      (Nat.mul_le_mul_left _ (card_le_card (inter_subset_inter_right sub)))⟩⟩
  by_cases hn : heavy.Nonempty
  · obtain ⟨u,hu,m⟩ := exists_min_image heavy (fun y => (below r y).card) hn
    refine ⟨bag G r u,h.2.2.2.2.2 u,?_,.inr ⟨u,rfl⟩⟩
    intro C hc dis
    by_contra! big
    have meet : ∃ x ∈ C, r x u := by
      by_contra! no
      have d : Disjoint (C ∩ W) (below r u ∩ W) := by
        exact disjoint_left.mpr fun x hx hy =>
          no x (mem_inter.mp hx).1 (mem_filter.mp (mem_inter.mp hy).1).2
      have size := card_le_card (show (C ∩ W) ∪ (below r u ∩ W) ⊆ W from
        union_subset inter_subset_right inter_subset_right)
      rw [card_union_of_disjoint d] at size
      have := (mem_filter.mp hu).2
      omega
    have sub : ∀ y ∈ C, r y u := by
      apply hc (fun y => r y u) meet
      intro x _ y hy hx e
      have cmp : r x y ∨ r y x := e.elim (h.2.2.2.2.1 _ _) (fun a => (h.2.2.2.2.1 _ _ a).symm)
      rcases cmp with xy | yx
      · rcases h.2.2.2.1 _ _ _ hx xy with uy | yu
        · exact False.elim (disjoint_left.mp dis hy ((mem _ _ _ _).mpr
            ⟨uy,.inr ⟨x,hx,e⟩⟩))
        · exact yu
      · exact h.2.1 _ _ _ yx hx
    obtain ⟨v,hv,hheavy⟩ := top C hc big
    have ne : v ≠ u := by
      rintro rfl
      exact disjoint_left.mp dis hv ((mem _ _ _ _).mpr ⟨h.1 _,.inl rfl⟩)
    exact (m v hheavy).not_gt (below_strict G r h (sub v hv) ne)
  · refine ⟨∅,by simp,?_,.inl rfl⟩
    intro C hc _
    by_contra! big
    obtain ⟨v,_,hv⟩ := top C hc big
    exact hn ⟨v,hv⟩

end HasseJump.Frontier
