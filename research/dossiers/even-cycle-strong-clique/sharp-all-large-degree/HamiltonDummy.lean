import HamiltonClosureIterate

namespace StrongCliqueWeighted.PathDensity
variable {V : Type*} [DecidableEq V]

def DummyLink (A : V → V → Prop) (x y : V) : Option V → Option V → Prop
  | none, none => False
  | none, some a => a = x ∨ a = y
  | some a, none => a = x ∨ a = y
  | some a, some b => A a b

theorem dummy_link_symm (A : V → V → Prop) (x y : V)
    (hs : ∀ a b, A a b → A b a) :
    ∀ a b, DummyLink A x y a b → DummyLink A x y b a := by
  intro a b h
  cases a <;> cases b <;> try exact h
  exact hs _ _ h

theorem dummy_link_irrefl (A : V → V → Prop) (x y : V)
    (ha : ∀ v, ¬ A v v) : ∀ a, ¬DummyLink A x y a a := by
  intro a
  cases a with
  | none => simp [DummyLink]
  | some a => exact ha a

theorem nodup_chain_ne {l : List V} (h : l.Nodup) : l.IsChain (· ≠ ·) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b q =>
      obtain ⟨hn,hq⟩ := List.nodup_cons.mp h
      exact List.isChain_cons_cons.mpr ⟨fun he ↦ hn (by simp [he]),ih hq⟩

/-- Add a degree-two dummy at prescribed endpoints. A sufficient
pairwise degree sum for real nonedges ensures a spanning cyclic order
in this augmented graph, while no dummy nonedge is ever added. -/
theorem dummy_cycle_from_real_degree (A : V → V → Prop) [inst : DecidableRel A]
    (hs : ∀ a b, A a b → A b a) (hl : ∀ a, ¬A a a)
    (S : Finset V) (x y : V) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (hDeg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬A a b →
      S.card+1 ≤ (S.filter (A a)).card+(S.filter (A b)).card) :
    ∃ c : List (Option V), c.Nodup ∧ c.length = S.card+1 ∧
      (∀ z, z ∈ c ↔ z = none ∨ ∃ a ∈ S, z = some a) ∧
      CloseChain (DummyLink A x y) c := by
  classical
  let emb : V ↪ Option V := ⟨some,fun _ _ h ↦ Option.some.inj h⟩
  let T := insert none (S.map emb)
  have hnM : (none : Option V) ∉ S.map emb := by
    intro hn
    obtain ⟨z,_,he⟩ := Finset.mem_map.mp hn
    change some z = none at he
    cases he
  have hTC : T.card = S.card+1 := by simp [T,Finset.card_insert_of_notMem hnM]
  let R := DummyLink A x y
  let B := DummyLink (· ≠ ·) x y
  have hRB : ∀ a b, R a b → B a b := by
    intro a b h
    cases a <;> cases b <;> try exact h
    exact fun he ↦ hl _ (he ▸ h)
  let p := ((S.erase x).erase y).toList
  let L := (x::p) ++ [y]
  have hpn : p.Nodup := Finset.nodup_toList _
  have hpm (z : V) : z ∈ p ↔ z ≠ y ∧ z ≠ x ∧ z ∈ S := by
    change z ∈ ((S.erase x).erase y).toList ↔ _
    simp only [Finset.mem_toList,Finset.mem_erase]
  have hLN : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨fun h ↦ (hpm x).mp h |>.2.1 rfl,hpn⟩,by simp,?_⟩
    intro a ha b hb
    have hb' : b = y := by simpa using hb
    subst b
    rcases List.mem_cons.mp ha with he | hh
    · exact he.trans_ne hxy
    · exact ((hpm a).mp hh).1
  have hLM (z : V) : z ∈ L ↔ z ∈ S := by
    change z ∈ (x::p) ++ [y] ↔ _
    rw [List.mem_append,List.mem_cons,List.mem_singleton]
    constructor
    · rintro ((rfl | hp) | rfl)
      · exact hx
      · exact ((hpm z).mp hp).2.2
      · exact hy
    · intro hz
      by_cases hzx : z = x
      · exact Or.inl (Or.inl hzx)
      by_cases hzy : z = y
      · exact Or.inr hzy
      exact Or.inl (Or.inr ((hpm z).mpr ⟨hzy,hzx,hz⟩))
  have hLC : L.length = S.card := by
    have hL : L.toFinset = S := by ext z; simpa only [List.mem_toFinset] using hLM z
    rw [← hL,List.toFinset_card_of_nodup hLN]
  let l := (none : Option V) :: L.map some
  have hLHead : (L.map some).head? = some (some x) := by simp [L,List.head?_append]
  have hLLast : (L.map some).getLast? = some (some y) := by
    rw [List.getLast?_map]
    have hl' : L.getLast? = some y := by change ((x::p)++[y]).getLast? = some y; rw [List.getLast?_append]; simp
    simp [hl']
  have hlen : l.length = T.card := by simp [l,hTC,hLC,Nat.add_comm]
  have hN : l.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,hLN.map (fun _ _ h ↦ Option.some.inj h)⟩
    intro h
    obtain ⟨a,_,he⟩ := List.mem_map.mp h
    cases he
  have hrep (z : Option V) : z ∈ l ↔ z = none ∨ ∃ a ∈ S, z = some a := by
    simp only [l,List.mem_cons,List.mem_map]
    constructor
    · rintro (h | ⟨a,ha,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,(hLM a).mp ha,h.symm⟩
    · rintro (h | ⟨a,ha,h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a,(hLM a).mpr ha,h.symm⟩
  have hT (z : Option V) : z ∈ T ↔ z = none ∨ ∃ a ∈ S, z = some a := by
    change z ∈ insert none (S.map emb) ↔ _
    rw [Finset.mem_insert, Finset.mem_map]
    simp only [emb,eq_comm]
    rfl
  have hB : CloseChain B l := by
    constructor
    · change (none :: L.map some).IsChain B
      apply List.IsChain.append (l₁ := [none]) (l₂ := L.map some) (by simp)
      · rw [List.isChain_map]
        exact nodup_chain_ne hLN
      · intro a ha b hb
        have ae : none = a := by simpa using ha
        rw [hLHead] at hb
        have be : some x = b := by simpa using hb
        rw [← ae,← be]
        exact Or.inl rfl
    · intro a ha b hb
      have be : none = b := by simpa [l] using hb
      rw [← be]
      have ae : some y = a := by
        change a ∈ (none :: L.map some).getLast? at ha
        rw [show (none :: L.map some) = [none] ++ L.map some by rfl,
          List.getLast?_append,hLLast] at ha
        simpa using ha
      rw [← ae]
      exact Or.inr rfl
  have hLift (a : V) : (S.filter (A a)).card ≤ (T.filter (R (some a))).card := by
    have hCard : ((S.filter (A a)).map emb).card = (S.filter (A a)).card := Finset.card_map emb
    rw [← hCard]
    apply Finset.card_le_card
    intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨(hT _).mpr (Or.inr ⟨u,hu,rfl⟩),ha⟩
  have hD : ∀ a ∈ T, ∀ b ∈ T, B a b → ¬R a b →
      T.card ≤ (T.filter (R a)).card+(T.filter (R b)).card := by
    intro a ha b hb he hn
    cases a with
    | none => cases b <;> exact (hn he).elim
    | some a =>
      cases b with
      | none => exact (hn he).elim
      | some b =>
        have hReal (u : V) : some u ∈ T → u ∈ S := by
          intro hu
          rcases (hT _).mp hu with h | ⟨v,hv,h⟩
          · cases h
          · exact (Option.some.inj h).symm ▸ hv
        rw [hTC]
        exact (hDeg a (hReal a ha) b (hReal b hb) he hn).trans
          (Nat.add_le_add (hLift a) (hLift b))
  have hS2 : 2 ≤ S.card := by
    have hSub : ({x,y} : Finset V) ⊆ S := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hx
      · rwa [Finset.mem_singleton.mp h]
    simpa [hxy] using Finset.card_le_card hSub
  obtain ⟨c,hP,hC⟩ := closechain_subrelation_of_degree R B
    (dummy_link_symm A x y hs) (dummy_link_irrefl A x y hl)
    (dummy_link_symm (· ≠ ·) x y (fun _ _ ↦ Ne.symm))
    (dummy_link_irrefl (· ≠ ·) x y (fun _ h ↦ h rfl)) hRB T (by omega) hD
    l hN hlen (fun z hz ↦ (hT z).mpr ((hrep z).mp hz)) hB
  exact ⟨c,hP.nodup_iff.mpr hN,hP.length_eq.trans (hlen.trans hTC),
    fun z ↦ (hP.mem_iff.trans (hrep z)),hC⟩

#print axioms dummy_cycle_from_real_degree
end StrongCliqueWeighted.PathDensity
