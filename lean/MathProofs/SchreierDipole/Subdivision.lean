import MathProofs.SchreierDipole.Projection

/-! An edge subdivision can be used inside a larger graph. It is enough
to rule out shared interior vertices for distinct unoriented edges. -/
namespace SchreierDipole

variable {V W : Type*} {E : V → V → Prop} {D : W → W → Prop}
    {u v z : V} {l : List V} {m : ℕ}

theorem Walk.join {t : List V} (a : Walk E u l v) (b : Walk E v t z) :
    Walk E u (l ++ t) z := by
  induction a with
  | nil => exact b
  | cons h _ ih => exact .cons h (ih b)

theorem Walk.first (a : Walk E u l v) (h : l ≠ []) : u ∈ l := by
  cases a with
  | nil => contradiction
  | cons => exact List.mem_cons_self

theorem Walk.back (sym : ∀ a b, E a b → E b a)
    (a : Walk E u (u :: l) v) : Walk E v (v :: l.reverse) u := by
  induction l generalizing u with
  | nil =>
    cases a with
    | cons h t => cases t; exact .cons (sym _ _ h) (.nil _)
  | cons x l ih =>
    cases a with
    | cons h t =>
      rename_i y
      have eq : y = x := by cases t; rfl
      subst x
      rw [List.reverse_cons, ← List.cons_append]
      exact (ih t).join (.cons (sym _ _ h) (.nil _))

structure Subdivision (E : V → V → Prop) (D : W → W → Prop) (m : ℕ) where
  vertex : V ↪ W
  inner : V → V → List W
  path : ∀ a b, E a b → Walk D (vertex a) (vertex a :: inner a b) (vertex b)
  size : ∀ a b, E a b → (inner a b).length + 1 = m
  simple : ∀ a b, E a b → (inner a b).Nodup
  outside : ∀ a b, E a b → ∀ c, vertex c ∉ inner a b
  separate : ∀ a b c d, E a b → E c d → ∀ t ∈ inner a b, t ∈ inner c d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

namespace Subdivision

variable (p : Subdivision E D m)

theorem expand (a : Walk E u l z) (nd : l.Nodup) (ok : z ∈ l → z = u ∧ l.length ≠ 2) :
    ∃ w, Walk D (p.vertex u) w (p.vertex z) ∧ w.Nodup ∧
      w.length = l.length * m ∧
      ∀ t ∈ w, ∃ x ∈ l, ∃ y, E x y ∧ (y ∈ l ∨ y = z) ∧
        (x = u → y = z → l.length = 1) ∧ t ∈ p.vertex x :: p.inner x y := by
  induction a with
  | nil => exact ⟨[],.nil _,List.nodup_nil,by simp,by simp⟩
  | @cons u v z l e t ih =>
    obtain ⟨hu,hd⟩ := List.nodup_cons.mp nd
    have hz : z ∉ l := by
      intro h
      exact hu ((ok (List.mem_cons_of_mem _ h)).1 ▸ h)
    obtain ⟨w, route, simple, size, cover⟩ := ih hd (fun h => (hz h).elim)
    have next : v ∈ l ∨ v = z := by
      by_cases h : l = []
      · subst l; cases t; exact .inr rfl
      · exact .inl (t.first h)
    refine ⟨_, (p.path _ _ e).join route, List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨p.outside _ _ e _, p.simple _ _ e⟩, simple, ?_⟩, ?_, ?_⟩
    · intro r hr s hs eq
      subst s
      obtain ⟨x,hx,y,f,hy,short,mem⟩ := cover r hs
      rcases List.mem_cons.mp hr with rfl | hr <;> rcases List.mem_cons.mp mem with he | mem
      · exact hu (p.vertex.injective he ▸ hx)
      · exact p.outside _ _ f _ mem
      · exact p.outside _ _ e _ (he ▸ hr)
      · rcases p.separate _ _ _ _ e f _ hr mem with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
        · exact hu hx
        · have eq := hy.resolve_left hu
          exact (ok (List.mem_cons.mpr (.inl eq.symm))).2 (by rw [List.length_cons, short rfl eq])
    · rw [List.length_append, List.length_cons, p.size _ _ e, size, List.length_cons,
        Nat.succ_mul, Nat.add_comm]
    · intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · refine ⟨u, List.mem_cons_self, v, e,
          next.imp_left (List.mem_cons_of_mem _), ?_, hr⟩
        rintro _ rfl
        by_cases emp : l = []
        · simp [emp]
        · exact (hz (t.first emp)).elim
      · obtain ⟨x,hx,y,f,hy,_,mem⟩ := cover r hr
        exact ⟨x, List.mem_cons_of_mem _ hx, y, f, hy.imp_left (List.mem_cons_of_mem _),
          fun eq => (hu (eq ▸ hx)).elim, mem⟩

theorem dyadic {k : ℕ} (p : Subdivision E D (2^k)) (h : Dyadic E) : Dyadic D := by
  obtain ⟨n,hn,x,l,w,d,hl⟩ := h
  have b : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn
  obtain ⟨q,a,s,len,_⟩ := p.expand w d (fun _ => ⟨rfl, by omega⟩)
  exact ⟨n+k,by omega, _, _, a, s, by rw [len,hl,pow_add]⟩

end Subdivision
end SchreierDipole
