prelude
import ThetaSubstitution

namespace EGThetaInit

universe u t
variable {V : Type u} {K : Type t}

/-- The list `inside` is in the direction of this traversal.
The anchor, in contrast, is on the fixed source shore of the typed arm. -/
structure Block (V : Type u) (K : Type t) where
  first : V
  last : V
  inside : List V
  kind : K
  anchor : V

def Block.emit (b : Block V K) : List V := b.first :: b.inside

inductive Walk (E : V → V → Prop) : V → List V → V → Prop
  | nil (u) : Walk E u [] u
  | cons {u v w xs} : E u v → Walk E v xs w → Walk E u (u :: xs) w

theorem walk_join {E : V → V → Prop} {u v w : V} {xs ys : List V}
    (h : Walk E u xs v) (g : Walk E v ys w) : Walk E u (xs ++ ys) w := by
  induction h with
  | nil _ => exact g
  | cons ha _ ih => exact .cons ha (ih g)

theorem route_walk {E : V → V → Prop} {u v : V} {p : List V}
    (h : Route E u p v) : Walk E u (u :: p) v := by
  induction p generalizing u with
  | nil => exact .cons h (.nil v)
  | cons z p ih => exact .cons h.1 (ih h.2)

theorem walk_read {E : V → V → Prop} {u v : V} {xs : List V}
    (h : Walk E u xs v) :
    (xs = [] ∧ u = v) ∨ ∃ p, xs = u :: p ∧ Route E u p v := by
  induction h with
  | nil _ => exact .inl ⟨rfl, rfl⟩
  | @cons u z v xs h _ ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨p, rfl, hp⟩
    · exact .inr ⟨[], rfl, h⟩
    · exact .inr ⟨z :: p, rfl, h, hp⟩

inductive Itinerary (E : V → V → Prop) : V → List (Block V K) → V → Prop
  | nil (u) : Itinerary E u [] u
  | next {b bs v} :
      Route E b.first b.inside b.last →
      Itinerary E b.last bs v → Itinerary E b.first (b :: bs) v

def expand : List (Block V K) → List V
  | [] => []
  | b :: bs => b.emit ++ expand bs

theorem itinerary_walk {E : V → V → Prop} {u v : V} {bs : List (Block V K)}
    (h : Itinerary E u bs v) : Walk E u (expand bs) v := by
  induction h with
  | nil _ => exact .nil _
  | next hr _ ih => exact walk_join (route_walk hr) ih

theorem expand_mem {bs : List (Block V K)} {x : V} (h : x ∈ expand bs) :
    ∃ b, b ∈ bs ∧ x ∈ b.emit := by
  induction bs with
  | nil => simp [expand] at h
  | cons a bs ih =>
    rcases List.mem_append.mp h with ha | ht
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨b, hb, hx⟩ := ih ht
      exact ⟨b, List.mem_cons_of_mem _ hb, hx⟩

def DisjointEmit (p q : Block V K) : Prop := ∀ x, x ∈ p.emit → x ∉ q.emit

theorem expand_nodup {bs : List (Block V K)}
    (hs : ∀ b ∈ bs, b.emit.Nodup) (hd : bs.Pairwise DisjointEmit) :
    (expand bs).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons a bs ih =>
    have hpair := List.pairwise_cons.mp hd
    refine List.nodup_append.mpr ⟨hs a (by simp), ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) hpair.2, ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨b, hb, hxb⟩ := expand_mem hy
    exact hpair.1 b hb x hx hxb

theorem expand_length {bs : List (Block V K)} {n : Nat}
    (hl : ∀ b ∈ bs, b.emit.length = n) : (expand bs).length = bs.length * n := by
  induction bs with
  | nil => simp [expand]
  | cons a bs ih =>
    simp only [expand, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hl a (by simp), ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)), Nat.add_comm]

/-- Interior labels come from the projected arm and slot. A fixed slot is
injective in its canonical anchor. Endpoints carry no interior label. -/
theorem fiber_disjoint {p q : Block V K}
    (decode : V → Option (K × Nat)) (pos : K → Nat → V → V)
    (inj : ∀ k i x y, pos k i x = pos k i y → x = y)
    (endpoint : decode p.first = none ∧ decode q.first = none)
    (hp : ∀ x ∈ p.inside, ∃ i, decode x = some (p.kind, i) ∧ pos p.kind i p.anchor = x)
    (hq : ∀ x ∈ q.inside, ∃ i, decode x = some (q.kind, i) ∧ pos q.kind i q.anchor = x)
    (hends : p.first ≠ q.first) (hkey : p.kind ≠ q.kind ∨ p.anchor ≠ q.anchor) :
    DisjointEmit p q := by
  intro x ha hb
  rcases List.mem_cons.mp ha with he | ha
  · rcases List.mem_cons.mp hb with hf | hb
    · exact hends (he.symm.trans hf)
    · obtain ⟨j, hj, _⟩ := hq x hb
      rw [he, endpoint.1] at hj
      cases hj
  · obtain ⟨i, hi, hip⟩ := hp x ha
    rcases List.mem_cons.mp hb with hf | hb
    · rw [hf, endpoint.2] at hi
      cases hi
    · obtain ⟨j, hj, hjp⟩ := hq x hb
      have heq : (p.kind, i) = (q.kind, j) := Option.some.inj (hi.symm.trans hj)
      have hk : p.kind = q.kind := congrArg Prod.fst heq
      have hn : i = j := congrArg Prod.snd heq
      rcases hkey with h | h
      · exact h hk
      · apply h
        apply inj p.kind i
        calc
          pos p.kind i p.anchor = x := hip
          _ = pos p.kind i q.anchor := by rw [hk, hn, hjp]

/-- Any simple compressed dyadic itinerary whose actual arms have the same
dyadic length expands to a simple actual dyadic cycle. The route records its
actual adjacencies, including the closing seam. -/
theorem dyadic_expand {E : V → V → Prop} {u : V} {bs : List (Block V K)}
    {k l : Nat} (hk : 2 ≤ k) (hn : bs.length = 2 ^ k)
    (route : Itinerary E u bs u)
    (hs : ∀ b ∈ bs, b.emit.Nodup)
    (hd : bs.Pairwise DisjointEmit)
    (hl : ∀ b ∈ bs, b.emit.length = 2 ^ l) :
    ∃ p, expand bs = u :: p ∧ SimpleCycle E u p ∧
      (expand bs).length = 2 ^ (k + l) := by
  have hlen : (expand bs).length = 2 ^ (k + l) := by
    rw [expand_length hl, hn, Nat.pow_add]
  have H : 4 ≤ (expand bs).length := by
    rw [hlen]
    have hh : k + l = (k+l-2)+2 := by omega
    rw [hh, Nat.pow_add]
    have hp : 0 < 2 ^ (k+l-2) := Nat.pow_pos (by decide)
    simp only [Nat.reducePow]
    omega
  rcases walk_read (itinerary_walk route) with ⟨he,_⟩ | ⟨p, he, hp⟩
  · rw [he] at H
    simp at H
  · refine ⟨p, he, ⟨?_, hp, ?_⟩, hlen⟩
    · rw [← he]; exact expand_nodup hs hd
    · rw [he] at H
      simp only [List.length_cons] at H
      omega

/-- All cross-block simplicity obligations follow from the arm chart:
distinct compressed vertices, no repeated typed edge, and injective lift
of each interior slot. -/
theorem dyadic_expand_of_chart {E : V → V → Prop} {u : V} {bs : List (Block V K)}
    {k l : Nat} (hk : 2 ≤ k) (hn : bs.length = 2 ^ k)
    (route : Itinerary E u bs u)
    (hs : ∀ b ∈ bs, b.emit.Nodup)
    (hl : ∀ b ∈ bs, b.emit.length = 2 ^ l)
    (decode : V → Option (K × Nat)) (pos : K → Nat → V → V)
    (inj : ∀ k i x y, pos k i x = pos k i y → x = y)
    (endpoint : ∀ b ∈ bs, decode b.first = none)
    (interior : ∀ b ∈ bs, ∀ x ∈ b.inside,
      ∃ i, decode x = some (b.kind, i) ∧ pos b.kind i b.anchor = x)
    (distinct : bs.Pairwise fun p q =>
      p.first ≠ q.first ∧ (p.kind ≠ q.kind ∨ p.anchor ≠ q.anchor)) :
    ∃ p, expand bs = u :: p ∧ SimpleCycle E u p ∧
      (expand bs).length = 2 ^ (k + l) := by
  apply dyadic_expand hk hn route hs _ hl
  apply distinct.imp_of_mem
  intro p q hp hq h
  exact fiber_disjoint decode pos inj ⟨endpoint p hp, endpoint q hq⟩
    (interior p hp) (interior q hq) h.1 h.2

#print axioms dyadic_expand_of_chart
#print axioms fiber_disjoint
#print axioms dyadic_expand

end EGThetaInit
