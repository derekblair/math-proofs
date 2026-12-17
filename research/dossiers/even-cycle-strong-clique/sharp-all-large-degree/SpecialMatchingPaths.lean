import MatchingCapBipartite

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

def mate (x : V × Bool) : V × Bool := (x.1,!x.2)

@[simp] theorem mate_fst (x : V × Bool) : (mate x).1 = x.1 := rfl

@[simp] theorem mate_mate (x : V × Bool) : mate (mate x) = x := by
  obtain ⟨a,b⟩ := x
  cases b <;> rfl

theorem bool_eq_or_flip (a b : Bool) : b = a ∨ b = !a := by
  cases a <;> cases b <;> simp

theorem mate_ne (x : V × Bool) : mate x ≠ x := by
  obtain ⟨a,b⟩ := x
  cases b <;> simp [mate]

/-- A path compatible with the paired matching. It leaves each pair
before recursing, may first traverse its matching edge, and finishes
with a nonmatching edge. The current vertex is separate from the tail. -/
inductive Path (G : SimpleGraph (V × Bool)) (S : Finset V) :
    (V × Bool) → List (V × Bool) → Prop
  | one {x y} : x.1 ∈ S → y.1 ∈ S → x.1 ≠ y.1 → G.Adj x y →
      Path G S x [y]
  | oneMate {x y} : x.1 ∈ S → y.1 ∈ S → x.1 ≠ y.1 →
      G.Adj x (mate x) → G.Adj (mate x) y → Path G S x [mate x,y]
  | prepend {x y t} : x.1 ∈ S → (∀ z ∈ y::t, x.1 ≠ z.1) → G.Adj x y →
      Path G S y t → Path G S x (y::t)
  | prependMate {x y t} : x.1 ∈ S → (∀ z ∈ y::t, x.1 ≠ z.1) →
      G.Adj x (mate x) → G.Adj (mate x) y →
      Path G S y t → Path G S x (mate x::y::t)

theorem Path.tail_nonempty {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) : t ≠ [] := by
  cases h <;> simp

theorem Path.start_mem {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) : x.1 ∈ S := by
  cases h <;> assumption

theorem Path.mem_pairs {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) : ∀ z ∈ x::t, z.1 ∈ S := by
  induction h with
  | one hx hy _ _ =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hh
    · exact hx
    · rcases List.mem_singleton.mp hh with rfl
      exact hy
  | oneMate hx hy _ _ _ =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hh
    · exact hx
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact hx
      · rcases List.mem_singleton.mp hh with rfl
        exact hy
  | prepend hx _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hh
    · exact hx
    · exact ih z hh
  | prependMate hx _ _ _ _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hh
    · exact hx
    · rcases List.mem_cons.mp hh with rfl | hh
      · exact hx
      · exact ih z hh

theorem Path.mono {G : SimpleGraph (V × Bool)} {S T : Finset V}
    {x t} (h : Path G S x t) (hs : S ⊆ T) : Path G T x t := by
  induction h with
  | one hx hy hn ha => exact .one (hs hx) (hs hy) hn ha
  | oneMate hx hy hn ha hb => exact .oneMate (hs hx) (hs hy) hn ha hb
  | prepend hx hf ha _ ih => exact .prepend (hs hx) hf ha ih
  | prependMate hx hf ha hb _ ih => exact .prependMate (hs hx) hf ha hb ih

theorem Path.adj_chain {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) : (x::t).IsChain G.Adj := by
  induction h with
  | one hx hy hn ha => exact List.isChain_cons_cons.mpr ⟨ha,by simp⟩
  | oneMate hx hy hn ha hb =>
    exact List.isChain_cons_cons.mpr ⟨ha,List.isChain_cons_cons.mpr ⟨hb,by simp⟩⟩
  | prepend hx hf ha _ ih => exact List.isChain_cons_cons.mpr ⟨ha,ih⟩
  | prependMate hx hf ha hb _ ih =>
    exact List.isChain_cons_cons.mpr ⟨ha,List.isChain_cons_cons.mpr ⟨hb,ih⟩⟩

theorem Path.nodup {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) : (x::t).Nodup := by
  induction h with
  | one hx hy hn ha => simp [ha.ne]
  | @oneMate x y hx hy hn ha hb =>
    have hxy : x ≠ y := fun h ↦ hn (congrArg Prod.fst h)
    simp [ha.ne,hb.ne,hxy]
  | prepend hx hf ha _ ih =>
    exact List.nodup_cons.mpr ⟨fun hh ↦ hf _ hh rfl,ih⟩
  | prependMate hx hf ha hb _ ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨fun hh ↦ hf _ hh rfl,ih⟩⟩
    intro hh
    rcases List.mem_cons.mp hh with he | he
    · exact mate_ne _ he.symm
    · exact hf _ he rfl

def HasLen (G : SimpleGraph (V × Bool)) (S : Finset V) (x : V × Bool) (l : ℕ) : Prop :=
  ∃ t, Path G S x t ∧ t.length = l

/-- A finite family of matched pairs and a contact between every two
different pairs. The matching edges themselves are in the ambient graph. -/
structure StrongPairs (G : SimpleGraph (V × Bool)) (S : Finset V) : Prop where
  matched : ∀ a ∈ S, ∀ b : Bool, G.Adj (a,b) (a,!b)
  cross : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ h t : Bool, G.Adj (a,h) (b,t)

theorem StrongPairs.mono {G : SimpleGraph (V × Bool)} {S T : Finset V}
    (h : StrongPairs G S) (hs : T ⊆ S) : StrongPairs G T :=
  ⟨fun a ha ↦ h.matched a (hs ha), fun a ha b hb ↦ h.cross a (hs ha) b (hs hb)⟩

/-- The full special-matching shape, with no assumptions on vertices
outside the finite set of pairs. -/
structure Special (G : SimpleGraph (V × Bool)) (S : Finset V) (x : V × Bool) : Prop where
  shape : ∃ u : V → Bool,
    (∀ a ∈ S, a ≠ x.1 →
      G.Adj x (a,u a) ∧ ¬ G.Adj x (a,!(u a)) ∧ ∀ b, ¬ G.Adj (mate x) (a,b)) ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ x.1 → b ≠ x.1 → a ≠ b → ∀ ha hb,
      G.Adj (a,ha) (b,hb) ↔ ha = !(u a) ∧ hb = !(u b))

theorem one_of_contact {G : SimpleGraph (V × Bool)} {S : Finset V} {x y : V × Bool}
    (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hn : x.1 ≠ y.1) (ha : G.Adj x y) :
    HasLen G S x 1 := ⟨[y],.one hx hy hn ha,rfl⟩

theorem two_of_mate_contact {G : SimpleGraph (V × Bool)} {S : Finset V}
    (hS : StrongPairs G S) {x y : V × Bool} (hx : x.1 ∈ S) (hy : y.1 ∈ S)
    (hn : x.1 ≠ y.1) (ha : G.Adj (mate x) y) :
    HasLen G S x 2 := by
  exact ⟨[mate x,y],.oneMate hx hy hn (hS.matched x.1 hx x.2) ha,rfl⟩

theorem two_of_two_cross {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x y z : V × Bool} (hx : x.1 ∈ S) (hy : y.1 ∈ S) (hz : z.1 ∈ S)
    (hxy : x.1 ≠ y.1) (hxz : x.1 ≠ z.1) (hyz : y.1 ≠ z.1)
    (ha : G.Adj x y) (hb : G.Adj y z) : HasLen G S x 2 := by
  refine ⟨[y,z],.prepend hx ?_ ha (.one hy hz hyz hb),rfl⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hh
  · exact hxy
  · rcases List.mem_singleton.mp hh with rfl
    exact hxz

/-- Nonexistence of a compatible two-edge path forces the exact
special shape (Observation 4.1(a), forward direction). -/
theorem special_of_no_two (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x : V × Bool) (hx : x.1 ∈ S)
    (hcard : 3 ≤ S.card) (hno : ¬ HasLen G S x 2) :
    Special G S x := by
  classical
  have hmate : ∀ a ∈ S, a ≠ x.1 → ∀ b, ¬ G.Adj (mate x) (a,b) := by
    intro a ha hn b hadj
    exact hno (two_of_mate_contact hS hx ha hn.symm hadj)
  have hroot : ∀ a ∈ S, a ≠ x.1 → ∃ b, G.Adj x (a,b) := by
    intro a ha hne
    obtain ⟨b,c,h⟩ := hS.cross x.1 hx a ha hne.symm
    rcases bool_eq_or_flip x.2 b with hB | hB
    · exact ⟨c,by simpa [hB] using h⟩
    · exact (hmate a ha hne c (by simpa [mate,hB] using h)).elim
  let u : V → Bool := fun a ↦ if G.Adj x (a,false) then false else true
  have hU : ∀ a ∈ S, a ≠ x.1 → G.Adj x (a,u a) := by
    intro a ha hn
    by_cases h : G.Adj x (a,false)
    · simp [u,h]
    · obtain ⟨b,hb⟩ := hroot a ha hn
      cases b
      · exact (h hb).elim
      · simpa [u,h] using hb
  have htwo : ∀ a ∈ S, a ≠ x.1 → ∀ b ∈ S, b ≠ x.1 → a ≠ b →
      ∀ c d : Bool, G.Adj x (a,c) → ¬ G.Adj (a,c) (b,d) := by
    intro a ha hna b hb hnb hab c d hc hd
    exact hno (two_of_two_cross hx ha hb hna.symm hnb.symm hab hc hd)
  have hUniq : ∀ a ∈ S, a ≠ x.1 → ¬G.Adj x (a,!(u a)) := by
    intro a ha hna hbad
    have hZ : ∃ b ∈ S, b ≠ x.1 ∧ b ≠ a := by
      by_contra hn
      have hs : S ⊆ {x.1,a} := by
        intro b hb
        simp only [Finset.mem_insert,Finset.mem_singleton]
        by_contra hh
        exact hn ⟨b,hb,fun he ↦ hh (Or.inl he),fun he ↦ hh (Or.inr he)⟩
      have hc := Finset.card_le_card hs
      have hc' : ({x.1,a} : Finset V).card ≤ 2 := by
        rw [Finset.card_pair hna.symm]
      omega
    obtain ⟨b,hb,hnb,hba⟩ := hZ
    obtain ⟨c,d,hcd⟩ := hS.cross a ha b hb hba.symm
    rcases bool_eq_or_flip (u a) c with he | he
    · exact htwo a ha hna b hb hnb hba.symm _ d (hU a ha hna) (by simpa [he] using hcd)
    · exact htwo a ha hna b hb hnb hba.symm _ d hbad (by simpa [he] using hcd)
  refine ⟨u,fun a ha hn ↦ ⟨hU a ha hn,hUniq a ha hn,hmate a ha hn⟩,?_⟩
  intro a ha b hb hna hnb hab c d
  have forward : ∀ e f, G.Adj (a,e) (b,f) → e = !(u a) ∧ f = !(u b) := by
    intro e f h
    constructor
    · rcases bool_eq_or_flip (u a) e with he | he
      · exact (htwo a ha hna b hb hnb hab _ f (hU a ha hna) (by simpa [he] using h)).elim
      · exact he
    · rcases bool_eq_or_flip (u b) f with he | he
      · exact (htwo b hb hnb a ha hna hab.symm _ e (hU b hb hnb) (by simpa [he] using h.symm)).elim
      · exact he
  constructor
  · exact forward c d
  · rintro ⟨rfl,rfl⟩
    obtain ⟨e,f,hc⟩ := hS.cross a ha b hb hab
    obtain ⟨rfl,rfl⟩ := forward e f hc
    exact hc

theorem no_two_of_special (G : SimpleGraph (V × Bool)) (S : Finset V) (x : V × Bool)
    (hs : Special G S x) : ¬ HasLen G S x 2 := by
  classical
  intro h
  obtain ⟨u,hU,hU'⟩ := hs.shape
  obtain ⟨t,hp,hl⟩ := h
  cases hp with
  | one _ _ _ _ => simp at hl
  | oneMate hx hy hn ha hb => exact (hU _ hy hn.symm).2.2 _ hb
  | @prepend _ y t hx hn ha hp =>
    cases hp with
    | @one _ z hy hz hyz hb =>
      have hyne : x.1 ≠ y.1 := hn y (by simp)
      have hzne : x.1 ≠ z.1 := hn z (by simp)
      have hu := hU y.1 hy hyne.symm
      have hb' := (hU' y.1 hy z.1 hz hyne.symm hzne.symm hyz y.2 z.2).mp hb
      have he : y = (y.1,!(u y.1)) := Prod.ext rfl hb'.1
      exact hu.2.1 (he ▸ ha)
    | oneMate _ _ _ _ _ => simp at hl
    | @prepend _ z l hz hf hh hp =>
      have hp' := hp.tail_nonempty
      simp only [List.length_cons] at hl
      have he : l = [] := List.length_eq_zero_iff.mp (by omega)
      exact hp' he
    | prependMate _ _ _ _ _ => simp at hl
  | @prependMate _ y t hx hn ha hb hp =>
    have ht := hp.tail_nonempty
    simp only [List.length_cons] at hl
    have he : t = [] := List.length_eq_zero_iff.mp (by omega)
    exact ht he

/-- A chain of distinct pair labels in a one-end-per-pair clique gives a
compatible path ending in an inter-pair edge. -/
theorem path_of_clique_representatives (G : SimpleGraph (V × Bool)) (S U : Finset V)
    (f : V → Bool) (hUS : U ⊆ S)
    (hc : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj (a,f a) (b,f b)) :
    ∀ a (l : List V), (a::l).Nodup → (∀ z ∈ a::l, z ∈ U) → l ≠ [] →
      Path G S (a,f a) (l.map (fun z ↦ (z,f z)))
  | _, [], _, _, h => (h rfl).elim
  | a, [b], hn, hu, _ => by
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hn).1 (by simp [h])
    exact .one (hUS ha) (hUS hb) hab (hc a ha b hb hab)
  | a, b::c::l, hn, hu, _ => by
    have ha := hu a (by simp)
    have hb := hu b (by simp)
    have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hn).1 (by simp [h])
    have hnext := path_of_clique_representatives G S U f hUS hc b (c::l)
      (List.nodup_cons.mp hn).2 (fun z hz ↦ hu z (List.mem_cons_of_mem _ hz)) (by simp)
    change Path G S (a,f a) ((b,f b) :: (c::l).map (fun z ↦ (z,f z)))
    refine .prepend (hUS ha) ?_ (hc a ha b hb hab) hnext
    intro z hz
    change z ∈ (b::c::l).map (fun j ↦ (j,f j)) at hz
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
    intro he
    change a = d at he
    exact (List.nodup_cons.mp hn).1 (he.symm ▸ hd)

/-- The special shape still admits every path length from 3 up to the
number of pairs (Observation 4.1(b), nontrivial lengths). -/
theorem long_of_special (G : SimpleGraph (V × Bool)) (S : Finset V)
    (hS : StrongPairs G S) (x : V × Bool) (hx : x.1 ∈ S)
    (hsp : Special G S x) (l : ℕ) (hl : 3 ≤ l) (hle : l ≤ S.card) :
    HasLen G S x l := by
  classical
  let U := S.erase x.1
  have hUS : U ⊆ S := Finset.erase_subset _ _
  have hUn (a : V) (ha : a ∈ U) : a ≠ x.1 := (Finset.mem_erase.mp ha).1
  have hUC : U.card = S.card-1 := Finset.card_erase_of_mem hx
  let p := U.toList.take (l-1)
  have hp : p.length = l-1 := by
    have ht : l-1 ≤ U.toList.length := by simpa [hUC] using (show l-1 ≤ U.card by omega)
    change (U.toList.take (l-1)).length = _
    rw [List.length_take, Nat.min_eq_left ht]
  have hn : p.Nodup := (Finset.nodup_toList _).sublist (List.take_sublist _ _)
  have hm : ∀ a ∈ p, a ∈ U := by
    intro a ha
    exact Finset.mem_toList.mp ((List.take_sublist _ _).subset ha)
  obtain ⟨u,hU,hU'⟩ := hsp.shape
  let f : V → Bool := fun a ↦ !(u a)
  have hf : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj (a,f a) (b,f b) :=
    fun a ha b hb hab ↦ (hU' a (hUS ha) b (hUS hb) (hUn a ha) (hUn b hb) hab _ _).mpr ⟨rfl,rfl⟩
  generalize he : p = q at hp hn hm
  cases q with
  | nil => simp at hp; omega
  | cons a t =>
    cases t with
    | nil => simp at hp; omega
    | cons b t =>
      have haU := hm a (by simp)
      have hbU := hm b (by simp)
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hn).1 (by simp [h])
      have hroot : G.Adj x (a,u a) := (hU a (hUS haU) (hUn a haU)).1
      have haM : G.Adj (a,u a) (mate (a,u a)) := hS.matched a (hUS haU) (u a)
      have habM : G.Adj (mate (a,u a)) (b,f b) := hf a haU b hbU hab
      have hpA : Path G S (a,u a)
          (mate (a,u a)::(b::t).map (fun j ↦ (j,f j))) := by
        by_cases hnil : t = []
        · subst t
          exact .oneMate (hUS haU) (hUS hbU) hab haM habM
        · have hpB := path_of_clique_representatives G S U f hUS hf b t
            (List.nodup_cons.mp hn).2 (fun z hz ↦ hm z (List.mem_cons_of_mem _ hz)) hnil
          change Path G S (a,u a) (mate (a,u a)::(b,f b)::t.map (fun j ↦ (j,f j)))
          refine .prependMate (hUS haU) ?_ haM habM hpB
          intro z hz
          change z ∈ (b::t).map (fun j ↦ (j,f j)) at hz
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
          intro he
          change a = j at he
          exact (List.nodup_cons.mp hn).1 (he.symm ▸ hj)
      let tail := (a,u a)::mate (a,u a)::(b::t).map (fun j ↦ (j,f j))
      have hsep : ∀ z ∈ tail, x.1 ≠ z.1 := by
        intro z hz
        change z ∈ (a,u a)::mate (a,u a)::(b::t).map (fun j ↦ (j,f j)) at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (hUn a haU).symm
        rcases List.mem_cons.mp hz with rfl | hz
        · exact (hUn a haU).symm
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
        exact (hUn j (hm j (List.mem_cons_of_mem _ hj))).symm
      refine ⟨tail,.prepend hx hsep hroot hpA,?_⟩
      simp only [tail,List.length_cons,List.length_map] at hp ⊢
      omega

#print axioms special_of_no_two
#print axioms no_two_of_special
#print axioms long_of_special
end StrongCliqueWeighted.PairPaths
