import ProjectedUnrootedRoster
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card

namespace SumnerSignedRoster
open SumnerUnrooted

def Tournament {H : Type*} (r : H → H → Prop) : Prop :=
  (∀ x, ¬r x x) ∧ (∀ x y, x ≠ y → (r x y ↔ ¬r y x))

theorem tournament_reverse {H : Type*} {r : H → H → Prop}
    (h : Tournament r) : Tournament (Reverse r) :=
  ⟨h.1, fun x y ne => h.2 y x ne.symm⟩

theorem embed_transport
    {V W H : Type*} {a : V → V → Prop} {b : W → W → Prop} {r : H → H → Prop}
    (e : DirIso a b) (h : Embeds b r) : Embeds a r := by
  obtain ⟨f, hf, hfr⟩ := h
  exact ⟨f ∘ e.e, hf.comp e.e.injective, fun x y hxy => hfr _ _ ((e.arc_iff x y).mp hxy)⟩

theorem embed_reverse
    {V H : Type*} {a : V → V → Prop} {r : H → H → Prop}
    (h : Embeds a (Reverse r)) : Embeds (Reverse a) r := by
  obtain ⟨f, hf, hfr⟩ := h
  exact ⟨f, hf, fun x y e => hfr y x e⟩

theorem hostOrderTransport {V H : Type*} [Finite H] {m : Nat}
    {a : V → V → Prop} {r : H → H → Prop} (hr : Nat.card H = m) (h : Tournament r)
    (f : ∀ s : Fin m → Fin m → Prop, Tournament s → Embeds a s) : Embeds a r := by
  letI := Fintype.ofFinite H
  let e := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hr)
  let s (x y : Fin m) := r (e.symm x) (e.symm y)
  have hs : Tournament s := ⟨fun x => h.1 _, fun x y ne => h.2 _ _ (fun he => ne (e.symm.injective he))⟩
  obtain ⟨g, hg, hgs⟩ := f s hs
  exact ⟨e.symm ∘ g, e.symm.injective.comp hg, hgs⟩

theorem widen_labeled_host {V : Type*} {a : V → V → Prop} {s m : Nat} (hsm : s ≤ m)
    (all : ∀ r : Fin s → Fin s → Prop, Tournament r → Embeds a r)
    (r : Fin m → Fin m → Prop) (hr : Tournament r) : Embeds a r := by
  let e := Fin.castLEEmb hsm
  let q (x y : Fin s) := r (e x) (e y)
  have hq : Tournament q :=
    ⟨fun x => hr.1 _, fun x y ne => hr.2 _ _ (fun he => ne (e.injective he))⟩
  obtain ⟨f,hf,hfa⟩ := all q hq
  exact ⟨e ∘ f, e.injective.comp hf, hfa⟩

/-- A literal row admits only its exact packed syntax at the declared order.
Its orbit identity is semantic, independent of how the row was selected. -/
def OrbitCovered (n : Nat) (rows : Finset Nat) : Prop :=
  ∀ q ∈ projectedUnrootedRoster n,
    ∃ k ∈ rows, ∃ t, decodePacked n k = some t ∧ canonicalKey (syntaxOrientedTree t) = q

theorem every_tree_embeds_of_accepted_orbits
    {n m : Nat} {rows : Finset Nat} (cover : OrbitCovered n rows)
    (accepted : ∀ k ∈ rows, ∀ t, decodePacked n k = some t →
      ∀ r : Fin m → Fin m → Prop, Tournament r → Embeds (Arc t) r)
    {V H : Type*} [Finite V] [Finite H] (T : OrientedTree V)
    (hV : Nat.card V = n) {r : H → H → Prop} (hH : Nat.card H = m)
    (hr : Tournament r) : Embeds T.arcs r := by
  have hmem := projectedRoster_complete T
  rw [hV] at hmem
  obtain ⟨k, hk, t, hdecode, hq⟩ := cover _ hmem
  have hall := accepted k hk t hdecode
  rcases (canonicalKey_iff_iso_reverse T (syntaxOrientedTree t)).mp hq.symm with h | h
  · obtain ⟨e⟩ := h
    exact embed_transport e (hostOrderTransport hH hr hall)
  · obtain ⟨e⟩ := h
    exact embed_transport e (embed_reverse (hostOrderTransport hH (tournament_reverse hr) hall))

/-- Conditional order-14 adapter for heterogeneous row methods. A row can
certify a smaller host size; the conclusion uses the common order 26.
This does not supply either premise for the production census. -/
theorem order14_order26_of_row_bounds
    {rows : Finset Nat} (cover : OrbitCovered 14 rows)
    (accepted : ∀ k ∈ rows, ∀ t, decodePacked 14 k = some t →
      ∃ s ≤ 26, ∀ r : Fin s → Fin s → Prop, Tournament r → Embeds (Arc t) r)
    {V H : Type*} [Finite V] [Finite H] (T : OrientedTree V)
    (hV : Nat.card V = 14) {r : H → H → Prop} (hH : Nat.card H = 26)
    (hr : Tournament r) : Embeds T.arcs r := by
  apply every_tree_embeds_of_accepted_orbits cover _ T hV hH hr
  intro k hk t hd q hq
  obtain ⟨s,hs,hall⟩ := accepted k hk t hd
  exact widen_labeled_host hs hall q hq

/-- The full packed rooted roster supplies semantic coverage by construction.
Sparse tables may instead certify their coverage using the quotient. -/
theorem covers_of_rooted_keys {n : Nat} {rows : Finset Nat}
    (h : ∀ t ∈ rootedRoster n, pack (word t) ∈ rows) : OrbitCovered n rows := by
  intro q hq
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hq
  obtain ⟨hn,_⟩ := (rootedRoster_exact n t).mp ht
  exact ⟨pack (word t), h t ht, t, hn ▸ decode_order_packed t, he⟩


/-- Exactly one independent bit per unordered pair, indexed by increasing order. -/
def Upper (m : Nat) := {p : Fin m × Fin m // p.1 < p.2}
instance (m : Nat) : Fintype (Upper m) := inferInstanceAs (Fintype {p : Fin m × Fin m // p.1 < p.2})
instance (m : Nat) : DecidableEq (Upper m) := inferInstanceAs (DecidableEq {p : Fin m × Fin m // p.1 < p.2})

def hostOfBits {m : Nat} (b : Upper m → Bool) (x y : Fin m) : Bool :=
  if h : x < y then b ⟨(x,y), h⟩
  else if h : y < x then !(b ⟨(y,x), h⟩) else false

theorem hostOfBits_complete {m : Nat} (r : Fin m → Fin m → Prop) (h : Tournament r) :
    ∃ b : Upper m → Bool, ∀ x y, r x y ↔ hostOfBits b x y = true := by
  classical
  refine ⟨fun p => decide (r p.val.1 p.val.2), ?_⟩
  intro x y
  unfold hostOfBits
  split
  · simp
  · next hxy =>
    split
    · next hyx => simpa using h.2 x y (ne_of_gt hyx)
    · next hyx =>
      obtain rfl := le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy)
      simp [h.1]

instance vertexFintype (t : Forest) : Fintype (Vertex t) :=
  match t with
  | .nil => inferInstanceAs (Fintype Unit)
  | .cons _ c d =>
    letI := vertexFintype c
    letI := vertexFintype d
    inferInstanceAs (Fintype (Vertex c ⊕ Vertex d))

instance vertexDecEq (t : Forest) : DecidableEq (Vertex t) :=
  match t with
  | .nil => inferInstanceAs (DecidableEq Unit)
  | .cons _ c d => @instDecidableEqSum (Vertex c) (Vertex d) (vertexDecEq c) (vertexDecEq d)

instance arcDec (t : Forest) : DecidableRel (Arc t) :=
  match t with
  | .nil => fun _ _ => isFalse id
  | .cons s c d => fun a b =>
    match a,b with
    | .inl x, .inl y => arcDec c x y
    | .inr x, .inr y => arcDec d x y
    | .inl x, .inr y => inferInstanceAs (Decidable (s = false ∧ x = root c ∧ y = root d))
    | .inr x, .inl y => inferInstanceAs (Decidable (s = true ∧ x = root d ∧ y = root c))

def validMap {m : Nat} (t : Forest) (b : Upper m → Bool) (f : Vertex t → Fin m) : Bool :=
  decide (∀ x y, f x = f y → x = y) &&
    decide (∀ x y, Arc t x y → hostOfBits b (f x) (f y) = true)

theorem validMap_sound {m : Nat} {t : Forest} {b : Upper m → Bool}
    {f : Vertex t → Fin m} (h : validMap t b f = true) :
    Embeds (Arc t) (fun x y => hostOfBits b x y = true) := by
  simp only [validMap, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨f, fun {_ _} he => h.1 _ _ he, h.2⟩

/-- Reference checker. It searches for an explicit map for each labeled host.
Production rows may replace this exponential search with stronger certificates. -/
def checkRow (n m k : Nat) : Bool :=
  match decodePacked n k with
  | none => false
  | some t => decide (∀ b : Upper m → Bool, ∃ f : Vertex t → Fin m, validMap t b f = true)

theorem checkRow_sound {n m k : Nat} (h : checkRow n m k = true) {t : Forest}
    (ht : decodePacked n k = some t) (r : Fin m → Fin m → Prop) (hr : Tournament r) :
    Embeds (Arc t) r := by
  simp only [checkRow, ht, decide_eq_true_eq] at h
  obtain ⟨b,hb⟩ := hostOfBits_complete r hr
  obtain ⟨f,hf⟩ := h b
  obtain ⟨g,hg,hArc⟩ := validMap_sound hf
  exact ⟨g,hg,fun x y hxy => (hb _ _).mpr (hArc x y hxy)⟩

def checkTable (n m : Nat) (rows : Finset Nat) : Bool :=
  decide (∀ k ∈ rows, checkRow n m k = true)

theorem checkTable_sound {n m : Nat} {rows : Finset Nat} (checked : checkTable n m rows = true)
    (coverage : OrbitCovered n rows)
    {V H : Type*} [Finite V] [Finite H] (T : OrientedTree V)
    (hV : Nat.card V = n) {r : H → H → Prop} (hH : Nat.card H = m)
    (hr : Tournament r) : Embeds T.arcs r := by
  simp only [checkTable, decide_eq_true_eq] at checked
  exact every_tree_embeds_of_accepted_orbits coverage
    (fun k hk _ ht r hr => checkRow_sound (checked k hk) ht r hr) T hV hH hr


/-- Check the quotient coverage of a sparse table against the exact rooted
roster, using only concrete vertex bijections and signed arc checks. -/
def modeArc (b : Bool) (u : Forest) (x y : Vertex u) : Prop :=
  bif b then Arc u y x else Arc u x y

instance modeArcDec (b : Bool) (u : Forest) : DecidableRel (modeArc b u) :=
  fun x y => match b with
  | false => arcDec u x y
  | true => arcDec u y x

def matched (t u : Forest) : Bool :=
  decide (∃ (b : Bool) (f : Vertex t → Vertex u),
    (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y) ∧
    (∀ x y, Arc t x y ↔ modeArc b u (f x) (f y)))

theorem matched_sound {t u : Forest} (h : matched t u = true) :
    canonicalKey (syntaxOrientedTree t) = canonicalKey (syntaxOrientedTree u) := by
  simp only [matched, decide_eq_true_eq] at h
  obtain ⟨b,f,hf,hfs,ha⟩ := h
  let e := Equiv.ofBijective f ⟨fun _ _ => hf _ _, hfs⟩
  apply (canonicalKey_iff_iso_reverse _ _).mpr
  cases b
  · exact Or.inl ⟨⟨e, ha⟩⟩
  · exact Or.inr ⟨⟨e, ha⟩⟩

def coversRow (n : Nat) (t : Forest) (k : Nat) : Bool :=
  match decodePacked n k with
  | none => false
  | some u => matched t u

def checkCoverage (n : Nat) (rows : Finset Nat) : Bool :=
  decide (∀ t ∈ rootedRoster n, ∃ k ∈ rows, coversRow n t k = true)

theorem checkCoverage_sound {n : Nat} {rows : Finset Nat} (h : checkCoverage n rows = true) :
    OrbitCovered n rows := by
  simp only [checkCoverage, decide_eq_true_eq] at h
  intro q hq
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hq
  obtain ⟨k,hk,hm⟩ := h t ht
  unfold coversRow at hm
  split at hm
  · contradiction
  · next u hd => exact ⟨k,hk,u,hd,(matched_sound hm).symm.trans he⟩

def orderThreeRows : Finset Nat := {236,248}

private def shortPath (a b : Bool) : Forest := .cons a (.cons b .nil .nil) .nil
private def shortStar (a b : Bool) : Forest := .cons a .nil (.cons b .nil .nil)

private def orderThreeTerms : Finset Forest :=
  {shortPath false false, shortPath false true, shortPath true false, shortPath true true,
   shortStar false false, shortStar false true, shortStar true true}

theorem orderThree_terms_exact : rootedRoster 3 = orderThreeTerms := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreePath_ff : coversRow 3 (shortPath false false) 248 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreePath_ft : coversRow 3 (shortPath false true) 236 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreePath_tf : coversRow 3 (shortPath true false) 236 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreePath_tt : coversRow 3 (shortPath true true) 248 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreeStar_ff : coversRow 3 (shortStar false false) 236 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreeStar_ft : coversRow 3 (shortStar false true) 248 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem orderThreeStar_tt : coversRow 3 (shortStar true true) 236 = true := by decide

theorem orderThree_checked_coverage : checkCoverage 3 orderThreeRows = true := by
  simp only [checkCoverage, decide_eq_true_eq, orderThree_terms_exact]
  intro t ht
  simp only [orderThreeTerms, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h | h | h <;> subst t
  · exact ⟨248, by decide, orderThreePath_ff⟩
  · exact ⟨236, by decide, orderThreePath_ft⟩
  · exact ⟨236, by decide, orderThreePath_tf⟩
  · exact ⟨248, by decide, orderThreePath_tt⟩
  · exact ⟨236, by decide, orderThreeStar_ff⟩
  · exact ⟨248, by decide, orderThreeStar_ft⟩
  · exact ⟨236, by decide, orderThreeStar_tt⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem accepted236 : checkRow 3 4 236 = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem accepted248 : checkRow 3 4 248 = true := by decide

theorem orderThree_checked_table : checkTable 3 4 orderThreeRows = true := by
  simp only [checkTable, decide_eq_true_eq]
  intro k hk
  simp only [orderThreeRows, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact accepted236
  · exact accepted248

theorem four_labeled_host_count : Fintype.card (Upper 4 → Bool) = 64 := by decide

theorem malformed_row_rejected : checkRow 3 4 0 = false := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem no_single_star_row_coverage : checkCoverage 3 {236} = false := by
  have hb : coversRow 3 (shortPath false false) 236 = false := by decide
  exact Bool.eq_false_iff.mpr (by
    intro h
    simp only [checkCoverage, decide_eq_true_eq] at h
    obtain ⟨k,hk,hg⟩ := h (shortPath false false) (by rw [orderThree_terms_exact]; decide)
    obtain rfl := Finset.mem_singleton.mp hk
    simp [hb] at hg)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem star_row_fails_at_three : checkRow 3 3 236 = false := by decide

/-- Every three-vertex oriented tree embeds into every four-vertex tournament.
This result consumes the sparse, fully kernel-executed certificate family. -/
theorem orderThree_orderFour {V H : Type*} [Finite V] [Finite H]
    (T : OrientedTree V) (hV : Nat.card V = 3) {r : H → H → Prop} (hH : Nat.card H = 4)
    (hr : Tournament r) : Embeds T.arcs r :=
  checkTable_sound orderThree_checked_table (checkCoverage_sound orderThree_checked_coverage)
    T hV hH hr

#print axioms every_tree_embeds_of_accepted_orbits
#print axioms order14_order26_of_row_bounds
#print axioms checkCoverage_sound
#print axioms checkTable_sound
#print axioms orderThree_checked_coverage
#print axioms orderThree_checked_table
#print axioms orderThree_orderFour
end SumnerSignedRoster
