import MathProofs.SchreierDipole.Subdivision

/-! Three typed arms between two fibers. Equal gains at a point give a
cycle immediately. Otherwise each edge of the contracted graph can be
replaced by its arm, with the orientation chosen by the traversal. -/
namespace SchreierDipole

variable {R W : Type*} {D : W → W → Prop} {m : ℕ} {f : Fin 3 → R → R}

structure Arms (f : Fin 3 → R → R) (D : W → W → Prop) (m : ℕ) where
  vertex : Vertex R ↪ W
  inner : Fin 3 → R → List W
  path : ∀ c a, Walk D (vertex (false,a)) (vertex (false,a) :: inner c a) (vertex (true,f c a))
  size : ∀ c a, (inner c a).length + 1 = m
  simple : ∀ c a, (inner c a).Nodup
  outside : ∀ c a t, vertex t ∉ inner c a
  separate : ∀ c d a b t, t ∈ inner c a → t ∈ inner d b → c = d ∧ a = b

namespace Arms

variable (p : Arms f D m) (sym : ∀ u v, D u v → D v u)

include sym in
theorem pair {k : ℕ} (p : Arms f D (2^k)) (pos : 0 < k)
    {a : R} {c d : Fin 3} (ne : c ≠ d) (eq : f c a = f d a) : Dyadic D := by
  have b := Walk.back sym (p.path d a)
  rw [← eq] at b
  refine ⟨k+1, by omega, _, _, (p.path c a).join b, ?_, ?_⟩
  · apply List.nodup_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨p.outside _ _ _, p.simple c a⟩,
      List.nodup_cons.mpr ⟨by simpa using p.outside d a (true, f c a), by simpa using p.simple d a⟩, ?_⟩
    intro r hr s hs h
    subst s
    rcases List.mem_cons.mp hr with rfl | hr <;> rcases List.mem_cons.mp hs with he | hs
    · cases p.vertex.injective he
    · exact p.outside _ _ _ (List.mem_reverse.mp hs)
    · exact p.outside _ _ _ (he ▸ hr)
    · exact ne (p.separate _ _ _ _ _ hr (List.mem_reverse.mp hs)).1
  · rw [List.length_append, List.length_cons, List.length_cons, List.length_reverse,
      p.size, p.size, pow_succ, Nat.mul_two]

def Matches (f : Fin 3 → R → R) (u v : Vertex R) (i : Fin 3 × R) : Prop :=
  (u = (false,i.2) ∧ v = (true,f i.1 i.2)) ∨
  (v = (false,i.2) ∧ u = (true,f i.1 i.2))

def pieces (c : Fin 3) (a : R) (rev : Bool) : List W :=
  if rev then (p.inner c a).reverse else p.inner c a

theorem contains (c : Fin 3) (a : R) (rev : Bool) {t : W} :
    t ∈ p.pieces c a rev ↔ t ∈ p.inner c a := by cases rev <;> simp [pieces]

variable {E : Vertex R → Vertex R → Prop}
    (routes : ∀ u v, E u v → ∃ i, Matches f u v i)

open Classical in
noncomputable def middle (u v : Vertex R) : List W :=
  if h : ∃ i, Matches f u v i then p.pieces h.choose.1 h.choose.2 u.1 else []

include routes in
theorem routed {u v : Vertex R} (h : E u v) :
    ∃ i, Matches f u v i ∧ p.middle u v = p.pieces i.1 i.2 u.1 := by
  have t := routes _ _ h
  exact ⟨t.choose, t.choose_spec, dite_eq_left t⟩

noncomputable def subdivision (p : Arms f D m) (sym : ∀ u v, D u v → D v u)
    (routes : ∀ u v, E u v → ∃ i, Matches f u v i) : Subdivision E D m where
  vertex := p.vertex
  inner := p.middle
  path := by
    intro u v h
    obtain ⟨⟨c,a⟩, mat, e⟩ := p.routed routes h
    rw [e]
    rcases mat with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact p.path c a
    · exact Walk.back sym (p.path c a)
  size := by
    intro u v h
    obtain ⟨i, _, e⟩ := p.routed routes h
    rw [e]
    cases u.1 <;> simp [pieces, p.size]
  simple := by
    intro u v h
    obtain ⟨i, _, e⟩ := p.routed routes h
    rw [e]
    cases u.1 <;> simp [pieces, p.simple]
  outside := by
    intro u v h t
    obtain ⟨i, _, e⟩ := p.routed routes h
    rw [e, contains]
    exact p.outside _ _ _
  separate := by
    intro u v w z e h t ht ht'
    obtain ⟨⟨c,a⟩, mat, hu⟩ := p.routed routes e
    obtain ⟨⟨d,b⟩, mat', hw⟩ := p.routed routes h
    rw [hu, contains] at ht
    rw [hw, contains] at ht'
    obtain ⟨rfl,rfl⟩ := p.separate c d a b t ht ht'
    rcases mat with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases mat' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

end Arms
end SchreierDipole
