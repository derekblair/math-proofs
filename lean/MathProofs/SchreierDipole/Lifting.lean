import MathProofs.SchreierDipole.Projected

/-! Lift three paths in the quotient graph by following their labels.
The relative gains generate the subgroup used for strict descent. -/
namespace SchreierDipole.Projected
variable {G : Type*} [Group G] (B : Subgroup G) (x y : G)

theorem step_up (u : Vertex G) (v : Vertex (Coset B)) (e : Edge B x y (site B u) v) :
    ∃ w, raw x y u w ∧ site B w = v := by
  rcases u with ⟨_ | _, a⟩ <;> rcases v with ⟨_ | _, b⟩
  · exact False.elim e
  · rcases e with e | e | e
    · exact ⟨(true,a), Or.inl rfl, Prod.ext rfl e⟩
    · exact ⟨(true,a*x), Or.inr (Or.inl rfl), Prod.ext rfl e⟩
    · exact ⟨(true,a*y), Or.inr (Or.inr rfl), Prod.ext rfl e⟩
  · have aux (g : G) (h : move B g b = coset B a) : coset B (a*g⁻¹) = b := by
      change move B g⁻¹ (coset B a) = b
      rw [← h]
      clear h
      refine Quotient.inductionOn b ?_
      intro z
      change coset B (z*g*g⁻¹) = coset B z
      rw [mul_inv_cancel_right]
    rcases e with e | e | e
    · exact ⟨(false,a), Or.inl rfl, Prod.ext rfl e.symm⟩
    · exact ⟨(false,a*x⁻¹), Or.inr (.inl (inv_mul_cancel_right _ _)), Prod.ext rfl (aux _ e)⟩
    · exact ⟨(false,a*y⁻¹), Or.inr (.inr (inv_mul_cancel_right _ _)), Prod.ext rfl (aux _ e)⟩
  · exact False.elim e

theorem walk_up {u v l} (p : Walk (Edge B x y) u l v) (s : Vertex G) (h : site B s = u) :
    ∃ w t, Walk (raw x y) s w t ∧ w.map (site B) = l ∧ site B t = v := by
  induction p generalizing s with
  | nil => exact ⟨[],s,.nil _,rfl,h⟩
  | @cons u v z l e _ ih =>
    obtain ⟨a,ha,eq⟩ := step_up B x y s v (h.symm ▸ e)
    obtain ⟨w,t,p,hw,ht⟩ := ih a eq
    exact ⟨s::w,t,.cons ha p,by rw [List.map_cons,hw,h],ht⟩

structure Paths (k : ℕ) where
  last : Coset B
  inner : Fin 3 → List (Vertex (Coset B))
  path : ∀ c, Walk (Edge B x y) (site B (start G)) (site B (start G) :: inner c) (false,last)
  size : ∀ c, (inner c).length + 1 = 2^k
  diff : coset B 1 ≠ last
  simple : ∀ c, (inner c).Nodup
  outside : ∀ c z, z ∈ inner c → z ≠ site B (start G) ∧ z ≠ (false,last)
  disjoint : ∀ c d z, z ∈ inner c → z ∈ inner d → c = d

theorem make_subgroup (a b : G) (ha : a ∈ B) (hb : b ∈ B) :
    ∃ (K : Subgroup G) (u v : K), K ≤ B ∧ (u:G) = a ∧ (v:G) = b ∧
      Subgroup.closure ({u,v} : Set K) = ⊤ := by
  let K := Subgroup.closure ({a,b} : Set G)
  let u : K := ⟨a, Subgroup.subset_closure (by simp)⟩
  let v : K := ⟨b, Subgroup.subset_closure (by simp)⟩
  refine ⟨K,u,v,(Subgroup.closure_le B).mpr ?_,rfl,rfl,?_⟩
  · intro z h
    rcases (show z = a ∨ z = b from h) with rfl | rfl
    · exact ha
    · exact hb
  · apply Subgroup.map_subtype_inj.mp
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
      Subgroup.map_top, K.range_subtype]
    rfl

variable {k : ℕ} (p : Paths B x y k)

include p in
theorem lift_arm (c : Fin 3) :
    ∃ (l : List (Vertex G)) (t : G), Walk (raw x y) (start G) (start G :: l) (stop t) ∧
      l.map (site B) = p.inner c ∧ coset B t = p.last := by
  obtain ⟨w,⟨s,t⟩,r,eq,h⟩ := walk_up B x y (p.path c) (start G) rfl
  obtain ⟨rfl,ht⟩ := Prod.mk.inj h
  cases r with
  | nil => cases eq
  | cons e r => exact ⟨_,t,.cons e r,(List.cons.inj eq).2,ht⟩

include p in
theorem paths_contract (H : Subgroup G) [Finite (Coset H)] (sub : H ≤ B) (hk : 0 < k) :
    Contractible H x y := by
  choose l t ht using lift_arm B x y p
  have rel (i : Fin 3) : t i * (t 0)⁻¹ ∈ B :=
    (coset_eq B _ _).mp ((ht 0).2.2.trans (ht i).2.2.symm)
  obtain ⟨K,a,b,inc,ea,eb,gen⟩ := make_subgroup B _ _ (rel 1) (rel 2)
  have ep (i : Fin 3) : endpoint K a b (t 0) i = stop (t i) := by
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl | rfl | rfl <;> simp [endpoint,stop,ea,eb]
  have endEq : site B (stop (t 0)) = (false,p.last) := Prod.ext rfl (ht 0).2.2
  have mem (i z) (h : z ∈ l i) : site B z ∈ p.inner i :=
    (ht i).2.1 ▸ List.mem_map_of_mem h
  refine contractible H B K x y sub inc (g := t 0) ?_ hk gen
  exact {
    inner := l
    path := fun c => by rw [ep]; exact (ht c).1
    size := fun c => by simpa [← (ht c).2.1] using p.size c
    diff := fun h => p.diff (congrArg Prod.snd (h.trans endEq))
    simple := fun c => by rw [(ht c).2.1]; exact p.simple c
    outside := fun c z h => by rw [endEq]; exact p.outside c _ (mem _ _ h)
    disjoint := by
      intro c d z w h j e
      have eq := p.disjoint c d _ (mem _ _ h) (e.symm ▸ mem _ _ j)
      subst d
      have hd : ((l c).map (site B)).Nodup := by rw [(ht c).2.1]; exact p.simple c
      exact ⟨rfl,List.inj_on_of_nodup_map hd h j e⟩ }

end SchreierDipole.Projected
