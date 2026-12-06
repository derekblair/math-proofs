import MatchingPathRepairs

namespace StrongCliqueWeighted.PairPaths

variable {V : Type*} [DecidableEq V]

theorem getLast?_cons_keep {α : Type*} (x y : α) (t : List α) :
    (x::y::t).getLast? = (y::t).getLast? := by
  simp [List.getLast?_cons]

theorem getLast?_mem_word {α : Type*} {l : List α} {y : α}
    (h : l.getLast? = some y) : y ∈ l := by
  have hn : l ≠ [] := by intro he; simp [he] at h
  rw [List.getLast?_eq_some_getLast hn] at h
  exact (Option.some.inj h) ▸ List.getLast_mem hn

/-- The terminal pair occurs only once in a compatible path. Its mate
can therefore be appended without repeating any vertex. -/
theorem Path.last_pair_unique {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} (h : Path G S x t) :
    ∀ r, (x::t).getLast? = some r → ∀ v ∈ x::t, v.1 = r.1 → v = r := by
  induction h with
  | @one x y hx hy hxy hA =>
    intro r hr v hv hvr
    have he : y = r := by simpa using hr
    subst r
    rcases List.mem_cons.mp hv with rfl | hh
    · exact (hxy hvr).elim
    · exact List.mem_singleton.mp hh
  | @oneMate x y hx hy hxy hA hB =>
    intro r hr v hv hvr
    have he : y = r := by simpa using hr
    subst r
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hxy hvr).elim
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact (hxy hvr).elim
      · exact List.mem_singleton.mp hv
  | @prepend x y t hx hsep hA hp ih =>
    intro r hr v hv hvr
    rw [getLast?_cons_keep] at hr
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hsep r (getLast?_mem_word hr) hvr).elim
    · exact ih r hr v hv hvr
  | @prependMate x y t hx hsep hA hB hp ih =>
    intro r hr v hv hvr
    rw [getLast?_cons_keep,getLast?_cons_keep] at hr
    rcases List.mem_cons.mp hv with rfl | hv
    · exact (hsep r (getLast?_mem_word hr) hvr).elim
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact (hsep r (getLast?_mem_word hr) hvr).elim
      · exact ih r hr v hv hvr

theorem Path.last_mate_not_mem {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t r} (h : Path G S x t) (hr : (x::t).getLast? = some r) :
    mate r ∉ x::t := by
  intro hm
  exact mate_ne _ (h.last_pair_unique r hr _ hm rfl)

/-- An erased pair cannot reappear along a compatible path. -/
theorem Path.not_mem_of_pair_erase {G : SimpleGraph (V × Bool)} {S : Finset V}
    {x t} {i : V} (h : Path G (S.erase i) x t) {v : V × Bool}
    (hv : v.1 = i) : v ∉ x::t := by
  intro hm
  exact ((Finset.mem_erase.mp (h.mem_pairs v hm)).1) hv

#print axioms Path.last_pair_unique
end StrongCliqueWeighted.PairPaths
