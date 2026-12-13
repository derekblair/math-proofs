import MathProofs.SchreierDipole.Theta
import Mathlib.Data.Fintype.EquivFin

/-! A projected theta gives an actual arm contraction. Only subgroup
inclusions and projected vertex tests occur in the hypotheses. -/
namespace SchreierDipole.Projected

variable {G : Type*} [Group G] (H B K : Subgroup G) (x y : G)

abbrev source := Coset (H.comap K.subtype)

def embed : source H K → Coset H :=
  Quotient.map K.subtype fun a b h => by
    have h₁ : b * a⁻¹ ∈ H.comap K.subtype := QuotientGroup.rightRel_apply.mp h
    exact QuotientGroup.rightRel_apply.mpr h₁

theorem embed_inj : Function.Injective (embed H K) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro r s h
  exact (coset_eq _ r s).mpr ((coset_eq H (r : G) (s : G)).mp h)

def drop (sub : H ≤ B) : Coset H → Coset B :=
  Quotient.map id fun _ _ h =>
    QuotientGroup.rightRel_apply.mpr (sub (QuotientGroup.rightRel_apply.mp h))

def raw (u v : Vertex G) : Prop :=
  match u.1, v.1 with
  | false, true => u.2 = v.2 ∨ u.2 * x = v.2 ∨ u.2 * y = v.2
  | true, false => v.2 = u.2 ∨ v.2 * x = u.2 ∨ v.2 * y = u.2
  | _, _ => False

def transport (a : source H K) (z : Vertex G) : Vertex (Coset H) :=
  (z.1, move H z.2 (embed H K a))

def site (z : Vertex G) : Vertex (Coset B) := (z.1, coset B z.2)

theorem transport_edge (a : source H K) (u v : Vertex G) (e : raw x y u v) :
    Edge H x y (transport H K a u) (transport H K a v) := by
  refine Quotient.inductionOn a ?_
  intro k
  have move_edge (i j : G) (h : i = j ∨ i*x = j ∨ i*y = j) :
      Edge H x y (false, coset H ((k : G)*i)) (true, coset H ((k : G)*j)) := by
    rcases h with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (congrArg (coset H) (mul_assoc _ _ _)))
    · exact Or.inr (Or.inr (congrArg (coset H) (mul_assoc _ _ _)))
  rcases u with ⟨_ | _,i⟩ <;> rcases v with ⟨_ | _,j⟩
  · exact False.elim e
  · exact move_edge i j e
  · exact move_edge j i e
  · exact False.elim e

theorem transport_inj (z : Vertex G) : Function.Injective (fun a => transport H K a z) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro u v h
  have e := (coset_eq H ((u:G)*z.2) ((v:G)*z.2)).mp (congrArg Prod.snd h)
  rw [show (v:G)*z.2*((u:G)*z.2)⁻¹ = (v:G)*(u:G)⁻¹ by group] at e
  exact (coset_eq _ u v).mpr e

variable (sub : H ≤ B) (incl : K ≤ B)
include incl in
theorem transport_site (a : source H K) (z : Vertex G) :
    Prod.map id (drop H B sub) (transport H K a z) = site B z := by
  refine Quotient.inductionOn a ?_
  intro u
  refine Prod.ext rfl ((coset_eq B ((u:G)*z.2) z.2).mpr ?_)
  rw [show z.2 * ((u:G)*z.2)⁻¹ = (u:G)⁻¹ by group]
  exact B.inv_mem (incl u.property)

include sub incl in
theorem same_site {a b : source H K} {p q : Vertex G}
    (e : transport H K a p = transport H K b q) : site B p = site B q := by
  rw [← transport_site H B K sub incl a p, ← transport_site H B K sub incl b q, e]

def start (G : Type*) [Group G] : Vertex G := (false,1)
def stop (g : G) : Vertex G := (false,g)

/-- Arm endpoints in the original group, before the last fiber is
renamed by the transport along arm zero. -/
def endpoint (a b : K) (g : G) (c : Fin 3) : Vertex G :=
  (false, if c = 0 then g else if c = 1 then (a:G)*g else (b:G)*g)

theorem endpoint_at (a b : K) (g : G) (u : source H K) (c : Fin 3) :
    transport H K u (endpoint K a b g c) =
    transport H K (gain (H.comap K.subtype) a b c u) (stop g) := by
  refine Quotient.inductionOn u ?_
  intro t
  by_cases h : c = 0
  · simp only [endpoint, gain, h, ite_true, stop]
  by_cases j : c = 1
  · simp only [endpoint, gain, j, ite_true]
    exact Prod.ext rfl (congrArg (coset H) (mul_assoc (t:G) (a:G) g).symm)
  · simp only [endpoint, gain, j, h, ite_false]
    exact Prod.ext rfl (congrArg (coset H) (mul_assoc (t:G) (b:G) g).symm)

structure Chart (a b : K) (g : G) (k : ℕ) where
  inner : Fin 3 → List (Vertex G)
  path : ∀ c, Walk (raw x y) (start G) (start G :: inner c) (endpoint K a b g c)
  size : ∀ c, (inner c).length + 1 = 2^k
  diff : site B (start G) ≠ site B (stop g)
  simple : ∀ c, ((inner c).map (site B)).Nodup
  outside : ∀ c z, z ∈ inner c → site B z ≠ site B (start G) ∧ site B z ≠ site B (stop g)
  disjoint : ∀ c d z w, z ∈ inner c → w ∈ inner d → site B z = site B w → c = d ∧ z = w

variable {a b : K} {g : G} {k : ℕ} (p : Chart B K x y a b g k)

def port (g : G) (v : Vertex (source H K)) : Vertex (Coset H) :=
  transport H K v.2 (if v.1 then stop g else start G)

include sub incl p in
theorem port_injective : Function.Injective (port H K g) := by
  rintro ⟨_ | _,r⟩ ⟨_ | _,s⟩ h
  · exact Prod.ext rfl (transport_inj H K (start G) h)
  · exact (p.diff (same_site H B K sub incl h)).elim
  · exact (p.diff (same_site H B K sub incl h.symm)).elim
  · exact Prod.ext rfl (transport_inj H K (stop g) h)

def arms (sub : H ≤ B) (incl : K ≤ B) (p : Chart B K x y a b g k) :
    Arms (gain (H.comap K.subtype) a b) (Edge H x y) (2^k) where
  vertex := ⟨port H K g, port_injective H B K x y sub incl p⟩
  inner c u := (p.inner c).map (transport H K u)
  path c u := by
    have h := (p.path c).map (transport H K u) (transport_edge H K x y u)
    rw [endpoint_at] at h
    exact h
  size c u := by simpa using p.size c
  simple c u := by
    have nd := p.simple c
    have q : ((p.inner c).map (transport H K u)).Nodup := by
      have h : (((p.inner c).map (transport H K u)).map (Prod.map id (drop H B sub))).Nodup := by
        simpa only [List.map_map, Function.comp_def, transport_site H B K sub incl] using nd
      exact List.Nodup.of_map _ h
    exact q
  outside c u t := by
    intro he
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp he
    rcases t with ⟨_ | _,v⟩
    · exact (p.outside _ _ hz).1 (same_site H B K sub incl eq)
    · exact (p.outside _ _ hz).2 (same_site H B K sub incl eq)
  separate c d u v t h₁ h₂ := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h₁
    obtain ⟨w,hw,eq⟩ := List.mem_map.mp h₂
    obtain ⟨rfl,rfl⟩ := p.disjoint _ _ _ _ hz hw (same_site H B K sub incl eq.symm)
    exact ⟨rfl,transport_inj H K _ eq.symm⟩

include sub incl p in
theorem smaller [Finite (Coset H)] :
    Nat.card (source H K) < Nat.card (Coset H) := by
  have inj := embed_inj H K
  have : Finite (source H K) := Finite.of_injective _ inj
  have ns : ¬ Function.Surjective (embed H K) := by
    intro hs
    obtain ⟨u, hu⟩ := hs (coset H g)
    apply p.diff
    refine Prod.ext rfl ?_
    have e := congrArg (drop H B sub) hu
    revert e
    refine Quotient.inductionOn u ?_
    intro v he
    exact ((coset_eq B 1 (v:G)).mpr (by simpa using incl v.property)).trans he
  let := Fintype.ofFinite (source H K)
  let := Fintype.ofFinite (Coset H)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective _ inj ns

include sub incl p in
theorem contractible [Finite (Coset H)] (hk : 0 < k)
    (gen : Subgroup.closure ({a,b} : Set K) = ⊤) : Contractible H x y :=
  ⟨K,a,b,k,hk,gen,smaller H B K x y sub incl p,⟨arms H B K x y sub incl p⟩⟩

end SchreierDipole.Projected
