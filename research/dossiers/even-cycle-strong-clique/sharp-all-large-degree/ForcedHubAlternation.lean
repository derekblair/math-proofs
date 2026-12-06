import FreshPools
import PathDensityCore

namespace StrongCliqueWeighted
variable {V : Type*} [DecidableEq V]

/-- A sequence starting at the first hub, ending at a leaf, and alternating
through all hubs. Common leaf pools allow greedy avoidance. -/
theorem alternate_hubs_tail (R : V → V → Prop) [DecidableRel R]
    (L : Finset V) (hsym : ∀ a b, R a b → R b a) :
    ∀ (p : List V) (a : V) (F : Finset V), (a::p).Nodup →
      (∀ x ∈ a::p, x ∉ L) →
      (∀ x ∈ a::p, ∀ y ∈ a::p,
        (a::p).length+F.card ≤ (L.filter (fun z ↦ R x z ∧ R y z)).card) →
      ∃ t, (a::t).Nodup ∧ (a::t).IsChain R ∧ (a::t).length = 2*(a::p).length ∧
        ∀ x ∈ a::t, x ∈ a::p ∨ (x ∈ L ∧ x ∉ F) := by
  classical
  intro p
  induction p with
  | nil =>
    intro a F hn hL hp
    let T := L.filter (fun z ↦ R a z ∧ R a z)
    have hb : 1+F.card ≤ T.card := hp a (by simp) a (by simp)
    have hs := finset_card_le_sdiff_add_card T F
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (T \ F).card by omega)
    obtain ⟨hzT,hzF⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzL,hR⟩ := Finset.mem_filter.mp hzT
    have hne : a ≠ z := fun he ↦ hL a (by simp) (he.symm ▸ hzL)
    refine ⟨[z],by simp [hne],by simpa using hR.1,by simp,?_⟩
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr ⟨hzL,hzF⟩
  | cons b p ih =>
    intro a F hn hL hp
    let T := L.filter (fun z ↦ R a z ∧ R b z)
    have hh : (a::b::p).length+F.card ≤ T.card := hp a (by simp) b (by simp)
    have hs := finset_card_le_sdiff_add_card T F
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (T \ F).card by
      simp only [List.length_cons] at hh
      omega)
    obtain ⟨hzT,hzF⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzL,hR⟩ := Finset.mem_filter.mp hzT
    have hi := Finset.card_insert_le z F
    obtain ⟨t,htN,htR,htlen,htS⟩ := ih b (insert z F) (List.nodup_cons.mp hn).2
      (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) (by
        intro x hx y hy
        have hb := hp x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
        simp only [List.length_cons] at *
        omega)
    have hzN : z ∉ b::t := by
      intro h
      rcases htS z h with hin|hout
      · exact hL z (List.mem_cons_of_mem _ hin) hzL
      · exact hout.2 (Finset.mem_insert_self _ _)
    have haL : a ∉ L := hL a (by simp)
    have haN : a ∉ b::t := by
      intro h
      exact (htS a h).elim (List.nodup_cons.mp hn).1 (fun h ↦ haL h.1)
    have hne : a ≠ z := fun he ↦ haL (he.symm ▸ hzL)
    refine ⟨z::b::t,List.nodup_cons.mpr ⟨by simp [hne,haN],List.nodup_cons.mpr ⟨hzN,htN⟩⟩,
      List.isChain_cons_cons.mpr ⟨hR.1,List.isChain_cons_cons.mpr ⟨hsym _ _ hR.2,htR⟩⟩,?_,?_⟩
    · simp only [List.length_cons] at *
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Or.inl (by simp)
      · rcases List.mem_cons.mp hx with rfl|hx
        · exact Or.inr ⟨hzL,hzF⟩
        · exact (htS x hx).elim (fun h ↦ Or.inl (List.mem_cons_of_mem _ h))
            (fun h ↦ Or.inr ⟨h.1,fun h' ↦ h.2 (Finset.mem_insert_of_mem h')⟩)

/-- Enough common neighbors between each pair of hubs forces a path with
one more leaf than hubs. The relation need only be symmetric. -/
theorem alternating_path_of_pair_pools (R : V → V → Prop) [DecidableRel R]
    (L : Finset V) (hsym : ∀ a b, R a b → R b a)
    (a : V) (p : List V) (hn : (a::p).Nodup)
    (hL : ∀ x ∈ a::p, x ∉ L)
    (hp : ∀ x ∈ a::p, ∀ y ∈ a::p,
      (a::p).length+1 ≤ (L.filter (fun z ↦ R x z ∧ R y z)).card) :
    ∃ t : List V, t.Nodup ∧ t.IsChain R ∧ t.length = 2*(a::p).length+1 ∧
      ∀ x ∈ t, x ∈ a::p ∨ x ∈ L := by
  classical
  have hall := hp a (by simp) a (by simp)
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < (L.filter (fun z ↦ R a z ∧ R a z)).card by omega)
  obtain ⟨hzL,haz⟩ := Finset.mem_filter.mp hz
  obtain ⟨t,htN,htR,htlen,htS⟩ := alternate_hubs_tail R L hsym p a {z} hn hL
    (by intro x hx y hy; simpa using hp x hx y hy)
  have hzN : z ∉ a::t := by
    intro hi
    exact (htS z hi).elim (fun h ↦ hL z h hzL) (fun h ↦ h.2 (by simp))
  refine ⟨z::a::t,List.nodup_cons.mpr ⟨hzN,htN⟩,
    List.isChain_cons_cons.mpr ⟨hsym _ _ haz.1,htR⟩,?_,?_⟩
  · simp only [List.length_cons] at *
    omega
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Or.inr hzL
    · exact (htS x hx).elim Or.inl (fun h ↦ Or.inr h.1)

theorem filter_common_pool_bound (L : Finset V) (P Q : V → Prop)
    [DecidablePred P] [DecidablePred Q] :
    L.card ≤ (L.filter (fun z ↦ P z ∧ Q z)).card+
      (L.filter (fun z ↦ ¬P z)).card+(L.filter (fun z ↦ ¬Q z)).card := by
  let A := L.filter (fun z ↦ P z ∧ Q z)
  let B := L.filter (fun z ↦ ¬P z)
  let C := L.filter (fun z ↦ ¬Q z)
  have hsub : L ⊆ (A ∪ B) ∪ C := by
    intro x hx
    by_cases hP : P x
    · by_cases hQ : Q x
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hP,hQ⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hQ⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,hP⟩))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))

/-- In a missing graph with no long path, there are too few hubs with
almost universal missing neighborhoods into the opposite side. -/
theorem forced_hubs_card_le (B : SimpleGraph V) [DecidableRel B.Adj]
    (I L F : Finset V) (hLI : L ⊆ I) (hFI : F ⊆ I)
    (hFL : ∀ x ∈ F, x ∉ L) (s d : ℕ)
    (hsize : 2*d+s+2 ≤ L.card)
    (hbad : ∀ x ∈ F, (L.filter (fun z ↦ ¬B.Adj x z)).card ≤ d)
    (hno : ∀ l, PathDensity.InSetPath B.Adj I l → l.length ≤ 2*s+2) :
    F.card ≤ s := by
  classical
  by_contra hn
  obtain ⟨C,hCF,hCC⟩ := Finset.exists_subset_card_eq (show s+1 ≤ F.card by omega)
  let v := C.toList
  have hvlen : v.length = s+1 := (Finset.length_toList _).trans hCC
  have hvne : v ≠ [] := by intro h; simp [h] at hvlen
  obtain ⟨a,p,ha⟩ := List.exists_cons_of_ne_nil hvne
  have hC (x : V) (hx : x ∈ a::p) : x ∈ F :=
    by
    apply hCF
    apply Finset.mem_toList.mp
    change x ∈ v
    rw [ha]
    exact hx
  have hnd : (a::p).Nodup := ha ▸ Finset.nodup_toList C
  obtain ⟨l,hlN,hlR,hlL,hlS⟩ := alternating_path_of_pair_pools B.Adj L
    (fun _ _ h ↦ h.symm) a p hnd (fun x hx ↦ hFL x (hC x hx)) (by
      intro x hx y hy
      have hb := filter_common_pool_bound L (B.Adj x) (B.Adj y)
      have hbx := hbad x (hC x hx)
      have hby := hbad y (hC y hy)
      rw [ha] at hvlen
      omega)
  have hlen := hno l ⟨hlN,hlR,fun x hx ↦
    (hlS x hx).elim (fun h ↦ hFI (hC x h)) (fun h ↦ hLI h)⟩
  rw [ha] at hvlen
  omega

#print axioms forced_hubs_card_le
#print axioms alternating_path_of_pair_pools
end StrongCliqueWeighted
