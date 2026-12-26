import PeeledReceipt
import Mathlib.Data.Finset.Card

namespace SumnerSignedRoster
open SumnerUnrooted

/-- The mathematical selected-key image. This is a specification, not the
data structure used by the streaming checker. -/
noncomputable def peeledRoster (n : Nat) : Finset Nat :=
  (rootedRoster n).image (fun t => peeledKey (syntaxOrientedTree t))

theorem peeledRoster_card_eq_projected (n : Nat) :
    (peeledRoster n).card = (projectedUnrootedRoster n).card := by
  classical
  have hMem (k : Nat) (hk : k ∈ peeledRoster n) :
      ∃ t ∈ rootedRoster n, peeledKey (syntaxOrientedTree t) = k := Finset.mem_image.mp hk
  let pick (k : Nat) (hk : k ∈ peeledRoster n) := Classical.choose (hMem k hk)
  have chosen (k : Nat) (hk : k ∈ peeledRoster n) :
      pick k hk ∈ rootedRoster n ∧ peeledKey (syntaxOrientedTree (pick k hk)) = k :=
    Classical.choose_spec (hMem k hk)
  refine Finset.card_bij (s := peeledRoster n) (t := projectedUnrootedRoster n)
    (fun k hk => canonicalKey (syntaxOrientedTree (pick k hk))) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_image.mpr ⟨_,(chosen k hk).1,rfl⟩
  · intro k hk l hl eq
    have h := (peeledKey_iff_iso_reverse _ _).mpr ((canonicalKey_iff_iso_reverse _ _).mp eq)
    exact (chosen k hk).2.symm.trans (h.trans (chosen l hl).2)
  · intro q hq
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp hq
    let k := peeledKey (syntaxOrientedTree u)
    have hk : k ∈ peeledRoster n := Finset.mem_image.mpr ⟨u,hu,rfl⟩
    refine ⟨k,hk,?_⟩
    exact ((canonicalKey_iff_iso_reverse _ _).mpr
      ((peeledKey_iff_iso_reverse _ _).mp (chosen k hk).2)).trans eq

/-- The row checker may use any representation of a certificate, but it
must establish exactly this mathematical membership guarantee. -/
def CanonicalRow (n k : Nat) : Prop :=
  ∃ t, decodePacked n k = some t ∧ peeledKey (syntaxOrientedTree t) = k

theorem canonicalRow_mem {n k : Nat} (h : CanonicalRow n k) : k ∈ peeledRoster n := by
  obtain ⟨t,hd,hk⟩ := h
  have hn := (decodePacked_sound hd).1
  let u := normalize t
  have hfix : normalize u = u := normalize_idempotent t
  obtain ⟨F⟩ := normalize_iso t
  have horder : order u = n := by
    rw [← vertex_card_eq_order, Nat.card_congr F.vertices, vertex_card_eq_order, hn]
  have hu := (rootedRoster_exact n u).mpr ⟨horder,hfix⟩
  have he : IsoOrReverse (syntaxOrientedTree u) (syntaxOrientedTree t) :=
    Or.inl ⟨⟨F.vertices,F.arc_iff⟩⟩
  exact Finset.mem_image.mpr ⟨u,hu,((peeledKey_iff_iso_reverse _ _).mpr he).trans hk⟩

/-- If accepted rows are genuine distinct canonical classes and meet an
independently verified upper bound on the class count, no class is missing. -/
theorem covers_of_count_upper {n bound : Nat} {rows : Finset Nat}
    (member : ∀ k ∈ rows, CanonicalRow n k)
    (count : bound ≤ rows.card)
    (upper : (projectedUnrootedRoster n).card ≤ bound) : OrbitCovered n rows := by
  have hsub : rows ⊆ peeledRoster n := fun _ hk => canonicalRow_mem (member _ hk)
  have hcard : (peeledRoster n).card ≤ rows.card :=
    (peeledRoster_card_eq_projected n).le.trans (upper.trans count)
  have he := Finset.eq_of_subset_of_card_le hsub hcard
  apply peeledKeyImage_covers
  intro t ht
  rw [he]
  exact Finset.mem_image.mpr ⟨t,ht,rfl⟩


/-- Check strict ordering using only the previous natural key. -/
def above (last : Option Nat) (k : Nat) : Bool :=
  match last with
  | none => true
  | some j => decide (j < k)

structure State where
  previous : Option Nat
  count : Nat
  deriving DecidableEq, Repr

def State.empty : State := ⟨none,0⟩

def ingest (rowCheck : Nat → Bool) (s : State) (k : Nat) : Option State :=
  if above s.previous k && rowCheck k then some ⟨some k,s.count + 1⟩ else none

/-- Tail-recursive local pass. It never constructs a set of prior keys. -/
def scan (rowCheck : Nat → Bool) (s : State) : List Nat → Option State
  | [] => some s
  | k :: ks =>
    match ingest rowCheck s k with
    | none => none
    | some next => scan rowCheck next ks

/-- Unchanged results under any chosen division into consecutive input chunks. -/
theorem scan_append (rowCheck : Nat → Bool) (s : State) (xs ys : List Nat) :
    scan rowCheck s (xs ++ ys) = (scan rowCheck s xs).bind (fun next => scan rowCheck next ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, scan]
    cases ingest rowCheck s k with
    | none => rfl
    | some next => exact ih next

/-- Any composable implementation of the outer stream can check its read
chunks one at a time. Only the previous key and count survive each chunk. -/
def scanChunks (rowCheck : Nat → Bool) (s : State) : List (List Nat) → Option State
  | [] => some s
  | xs :: xss =>
    (scan rowCheck s xs).bind (fun next => scanChunks rowCheck next xss)

theorem scanChunks_sound_as_flat (rowCheck : Nat → Bool) (s : State) (blocks : List (List Nat)) :
    scanChunks rowCheck s blocks = scan rowCheck s blocks.flatten := by
  induction blocks generalizing s with
  | nil => rfl
  | cons xs blocks ih =>
    simp only [scanChunks, List.flatten_cons, scan_append]
    cases h : scan rowCheck s xs with
    | none => rfl
    | some next => exact ih next

theorem above_sound {last : Option Nat} {k p : Nat} (h : above last k = true) (hp : last = some p) :
    p < k := by simpa [above, hp] using h

theorem scan_sound {rowCheck : Nat → Bool} {s final : State} {keys : List Nat}
    (accepted : scan rowCheck s keys = some final) :
    final.count = s.count + keys.length ∧
    keys.Pairwise (· < ·) ∧ (∀ k ∈ keys, rowCheck k = true) ∧
    (∀ p, s.previous = some p → ∀ k ∈ keys, p < k) := by
  induction keys generalizing s with
  | nil =>
    have he : s = final := Option.some.inj accepted
    subst final
    simp
  | cons k ks ih =>
    change (match ingest rowCheck s k with
      | none => none
      | some next => scan rowCheck next ks) = some final at accepted
    by_cases h : (above s.previous k && rowCheck k) = true
    · simp only [ingest, h, if_true] at accepted
      simp only [Bool.and_eq_true] at h
      obtain ⟨hc,hpair,hrow,hprev⟩ := ih accepted
      have kLT := hprev k rfl
      change final.count = s.count + 1 + ks.length at hc
      refine ⟨by simp only [List.length_cons]; omega,
        List.pairwise_cons.mpr ⟨kLT,hpair⟩, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact h.2
        · exact hrow j hj
      · intro p hp j hj
        have hpk := above_sound h.1 hp
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hpk
        · exact hpk.trans (kLT j hj)
    · simp [ingest, h] at accepted

theorem scanChunks_count_and_valid {rowCheck : Nat → Bool} {blocks : List (List Nat)}
    {final : State} (h : scanChunks rowCheck State.empty blocks = some final) :
    blocks.flatten.toFinset.card = final.count ∧ (∀ k ∈ blocks.flatten, rowCheck k = true) := by
  rw [scanChunks_sound_as_flat] at h
  obtain ⟨hlen,hord,hvalid,_⟩ := scan_sound h
  have hnd : blocks.flatten.Nodup := hord.imp (fun e => ne_of_lt e)
  exact ⟨(List.toFinset_card_of_nodup hnd).trans (by simpa [State.empty] using hlen.symm), hvalid⟩

theorem canonicalRow_width {n k : Nat} (h : CanonicalRow n k) :
    k < 2 ^ (3 * n - 1) := by
  obtain ⟨t,hd,_⟩ := h
  unfold decodePacked at hd
  split at hd
  · assumption
  · contradiction

theorem scan_previous_invariant {P : Nat → Prop} {rowCheck : Nat → Bool}
    {s final : State} {keys : List Nat} (h : scan rowCheck s keys = some final)
    (hinit : ∀ k, s.previous = some k → P k)
    (hrows : ∀ k, rowCheck k = true → P k) :
    ∀ k, final.previous = some k → P k := by
  induction keys generalizing s with
  | nil =>
    have he : s = final := Option.some.inj h
    subst final
    exact hinit
  | cons k ks ih =>
    change (match ingest rowCheck s k with
      | none => none
      | some next => scan rowCheck next ks) = some final at h
    by_cases hgate : (above s.previous k && rowCheck k) = true
    · simp only [ingest, hgate, if_true] at h
      simp only [Bool.and_eq_true] at hgate
      have hk := hgate.2
      apply ih h
      intro j hj
      obtain rfl := Option.some.inj hj
      exact hrows k hk
    · simp [ingest, hgate] at h

theorem scanChunks_count_ceiling {n : Nat} {rowCheck : Nat → Bool}
    {blocks : List (List Nat)} {final : State}
    (h : scanChunks rowCheck State.empty blocks = some final)
    (sound : ∀ k, rowCheck k = true → CanonicalRow n k) :
    final.count ≤ (projectedUnrootedRoster n).card := by
  obtain ⟨hc,hvalid⟩ := scanChunks_count_and_valid h
  rw [← hc, ← peeledRoster_card_eq_projected]
  exact Finset.card_le_card (fun k hk => canonicalRow_mem (sound k (hvalid k (List.mem_toFinset.mp hk))))

/-- The order-14 scanner keeps a 41-bit previous key and a 23-bit count
for every successful prefix, conditional on the independent upper count.
These are integer bounds, not a proof of any external JS implementation. -/
theorem order14_stream_register_widths {rowCheck : Nat → Bool} {blocks : List (List Nat)}
    {final : State} (h : scanChunks rowCheck State.empty blocks = some final)
    (sound : ∀ k, rowCheck k = true → CanonicalRow 14 k)
    (upper : (projectedUnrootedRoster 14).card ≤ 5300255) :
    (∀ k, final.previous = some k → k < 2^41) ∧ final.count < 2^23 := by
  refine ⟨?_, (scanChunks_count_ceiling h sound).trans_lt (upper.trans_lt (by decide))⟩
  rw [scanChunks_sound_as_flat] at h
  exact scan_previous_invariant h (by simp [State.empty])
    (fun k hk => canonicalRow_width (sound k hk))

/-- Successful canonical-row streaming plus a certified upper bound implies
exact order-wide coverage. No enumeration of the rooted quotient is
performed by the checker. -/
theorem orbitCovered_of_stream {n bound : Nat} {rowCheck : Nat → Bool}
    {blocks : List (List Nat)} {final : State}
    (h : scanChunks rowCheck State.empty blocks = some final)
    (rowSound : ∀ k, rowCheck k = true → CanonicalRow n k)
    (count : bound ≤ final.count)
    (upper : (projectedUnrootedRoster n).card ≤ bound) :
    OrbitCovered n blocks.flatten.toFinset := by
  obtain ⟨hc,hk⟩ := scanChunks_count_and_valid h
  refine covers_of_count_upper (fun k hm => rowSound k (hk k (List.mem_toFinset.mp hm))) ?_ upper
  rw [hc]
  exact count

/-- Ordinarily this target uses the independent dissymmetry/Burnside count
as the upper-bound input. This theorem does not establish that input or
verify the production row algorithms. -/
theorem order14_order26_of_stream {rowCheck : Nat → Bool} {blocks : List (List Nat)}
    {final : State} (h : scanChunks rowCheck State.empty blocks = some final)
    (rowSound : ∀ k, rowCheck k = true → CanonicalRow 14 k)
    (count : 5300255 ≤ final.count)
    (upper : (projectedUnrootedRoster 14).card ≤ 5300255)
    (accepted : ∀ k, rowCheck k = true → ∀ t, decodePacked 14 k = some t →
      ∃ s ≤ 26, ∀ r : Fin s → Fin s → Prop, Tournament r → Embeds (Arc t) r)
    {V H : Type*} [Finite V] [Finite H] (T : OrientedTree V)
    (hV : Nat.card V = 14) {r : H → H → Prop} (hH : Nat.card H = 26)
    (hr : Tournament r) : Embeds T.arcs r := by
  have hrow := (scanChunks_count_and_valid h).2
  refine order14_order26_of_row_bounds (orbitCovered_of_stream h rowSound count upper) ?_ T hV hH hr
  exact fun k hk => accepted k (hrow k (List.mem_toFinset.mp hk))

#print axioms peeledRoster_card_eq_projected
#print axioms canonicalRow_mem
#print axioms covers_of_count_upper
#print axioms scan_append
#print axioms scanChunks_sound_as_flat
#print axioms scanChunks_count_and_valid
#print axioms orbitCovered_of_stream
#print axioms order14_stream_register_widths
#print axioms order14_order26_of_stream
end SumnerSignedRoster
