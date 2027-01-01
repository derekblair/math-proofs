import MathProofs.DyadicRank.StoredWalkLabels

/-! Every expanded term describes one total assignment. Completeness
uses the two special roles and the coverage of all middle colors. -/
namespace DyadicRank.StoredWalk
variable {p n : Nat}

theorem all_roles (w : List Nat) (r : Fin (p+2)) : r ∈ roles (decode p w) := by
  rw [roles, List.mem_append]
  by_cases h : 2 ≤ r.val
  · let i : Fin p := ⟨r.val-2, by omega⟩
    obtain ⟨b,hb,hi,_⟩ := (together w i i).mpr rfl
    exact Or.inl (List.mem_map.mpr ⟨i, List.mem_flatten_of_mem hb hi,
      Fin.ext (Nat.sub_add_cancel h)⟩)
  · right
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff]
    omega

theorem represent (d : Fin n) (m : Word p n) (h : (m.map Prod.fst).Nodup) :
    ∃ f : Label p n, ∀ a ∈ m, f a.1 = a.2 := by
  induction m with
  | nil => exact ⟨fun _ => d, by simp⟩
  | cons a m ih =>
    obtain ⟨ha, hm⟩ := List.nodup_cons.mp h
    obtain ⟨f,hf⟩ := ih hm
    refine ⟨fun i => if i = a.1 then a.2 else f i, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hin
    · exact ite_eq_left rfl
    · have he : b.1 ≠ a.1 := fun e => ha (List.mem_map.mpr ⟨b,hin,e⟩)
      exact (ite_eq_right he).trans (hf b hin)

theorem encode_inj (w : List Nat) {f g : Label p n}
    (h : encode f (decode p w) = encode g (decode p w)) : f = g := by
  funext i
  exact congrArg Prod.snd (List.map_inj_left.mp h i (all_roles w i))

theorem cover (hp : 0 < p) (N : Graph n) (w : List Nat) (m : Word p n) :
    m ∈ words N (decode p w) ↔ ∃ f : Label p n, accepts N w f ∧ encode f (decode p w) = m := by
  constructor
  · intro hm
    obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp hm
    have hr := assigned_roles a (decode p w) m ha
    obtain ⟨f,hf⟩ := represent a.1 m (by rw [hr]; exact roles_nodup (decode_nodup p w))
    have he : encode f (decode p w) = m := by
      rw [encode, ← hr, List.map_map]
      refine Eq.trans ?_ (List.map_id m)
      exact List.map_congr_left fun t ht => Prod.ext rfl (hf t ht)
    exact ⟨f, (label_iff hp N w f).mp (he.symm ▸ hm), he⟩
  · rintro ⟨f,hf,rfl⟩
    exact (label_iff hp N w f).mpr hf

theorem site_iff (w : List Nat) (f : Label p n) (i : Site p n) :
    i ∈ encode f (decode p w) ↔ f i.1 = i.2 := by
  constructor
  · intro hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    rfl
  · intro h
    exact List.mem_map.mpr ⟨i.1, all_roles w i.1, Prod.ext rfl h⟩

end DyadicRank.StoredWalk
