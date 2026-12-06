import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Basic
import Lean.Elab.Tactic.Omega

namespace SumnerSignedRoster

/-- A rooted vertex's signed child list. In a nonempty list, the first child
has an edge sign, its own child list, and a remaining sibling list. -/
inductive Forest where
  | nil
  | cons (sign : Bool) (children siblings : Forest)
  deriving DecidableEq, Repr

def encode : Forest → List Bool
  | .nil => [false]
  | .cons s c d => true :: s :: (encode c ++ encode d)

def demand : Forest → Nat
  | .nil => 1
  | .cons _ c d => max (demand c) (demand d) + 1

def parse : Nat → List Bool → Option (Forest × List Bool)
  | 0, _ => none
  | _ + 1, false :: rest => some (.nil, rest)
  | k + 1, true :: s :: rest => do
      let (c, rest) ← parse k rest
      let (d, rest) ← parse k rest
      return (.cons s c d, rest)
  | _ + 1, _ => none

theorem parse_encode (t : Forest) (suffix : List Bool) (k : Nat)
    (hk : demand t ≤ k) : parse k (encode t ++ suffix) = some (t, suffix) := by
  induction t generalizing suffix k with
  | nil =>
    cases k with
    | zero => simp [demand] at hk
    | succ k => simp [encode, parse]
  | cons s c d hc hd =>
    cases k with
    | zero => simp [demand] at hk
    | succ k =>
      simp only [demand, Nat.add_le_add_iff_right] at hk
      simp [encode, parse, List.append_assoc, hc (encode d ++ suffix) k (by omega), hd suffix k (by omega)]

theorem demand_le_length (t : Forest) : demand t ≤ (encode t).length := by
  induction t with
  | nil => simp [encode, demand]
  | cons s c d hc hd =>
    simp only [encode, demand, List.length_cons, List.length_append]
    have h1 : demand c ≤ (encode c).length + (encode d).length + 1 := by omega
    have h2 : demand d ≤ (encode c).length + (encode d).length + 1 := by omega
    omega

/-- The exact Boolean word of an unsigned root key, before integer packing. -/
def word (t : Forest) : List Bool := true :: encode t

def decode : List Bool → Option Forest
  | true :: rest =>
    match parse rest.length rest with
    | some (t, []) => some t
    | _ => none
  | _ => none

theorem decode_encode (t : Forest) : decode (word t) = some t := by
  have h := parse_encode t [] (encode t).length (demand_le_length t)
  simp only [List.append_nil] at h
  simp [decode, word, h]

theorem word_injective : Function.Injective word := by
  intro a b hab
  have h := congrArg decode hab
  simpa only [decode_encode, Option.some.injEq] using h

/-- Number of child links in the rooted tree. -/
def links : Forest → Nat
  | .nil => 0
  | .cons _ c d => links c + links d + 1

theorem encode_length (t : Forest) : (encode t).length = 3 * links t + 1 := by
  induction t with
  | nil => simp [encode, links]
  | cons s c d hc hd => simp only [encode, links, List.length_cons, List.length_append, hc, hd]; omega

/-- The number of vertices is one more than the number of child links. -/
def order (t : Forest) : Nat := links t + 1

theorem word_length (t : Forest) : (word t).length + 1 = 3 * order t := by
  simp only [word, List.length_cons, encode_length, order]
  omega

/-- Big-endian binary packing, matching a left shift by the literal suffix width. -/
def pack : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + pack bs

theorem pack_append (a b : List Bool) :
    pack (a ++ b) = pack a * 2 ^ b.length + pack b := by
  induction a with
  | nil => simp [pack]
  | cons bit a ih =>
    cases bit <;> simp [pack, List.length_append, ih, Nat.pow_add,
      Nat.add_mul, Nat.add_assoc]

theorem pack_lt (a : List Bool) : pack a < 2 ^ a.length := by
  induction a with
  | nil => decide
  | cons b a h => cases b <;> simp only [pack, List.length_cons, Nat.pow_succ,
      Bool.false_eq_true, if_false, if_true] <;> omega

theorem pack_inj_of_length {a b : List Bool} (hl : a.length = b.length)
    (hp : pack a = pack b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      have len : a.length = b.length := by simpa using hl
      have ha := pack_lt a
      have hb := pack_lt b
      rw [← len] at hb
      cases x <;> cases y <;>
        simp only [pack, ← len, Bool.false_eq_true, if_false, if_true] at hp <;>
        first | (exfalso; omega) | (congr 1; apply ih len; omega)

/-- Equality of exact integers at a fixed order forces equality of the full signed
rooted syntax, not just of a hash or edge-sign histogram. -/
theorem packed_word_inj_of_order {a b : Forest} (hn : order a = order b)
    (h : pack (word a) = pack (word b)) : a = b := by
  have ha := word_length a
  have hb := word_length b
  apply word_injective
  exact pack_inj_of_length (by omega) h

/-- Parse accepts only a physically consumed encoding, never a prefix of
another tree silently filled with zeros. -/
theorem parse_sound {k : Nat} {w : List Bool} {t : Forest} {r : List Bool}
    (h : parse k w = some (t, r)) : w = encode t ++ r := by
  induction k generalizing w t r with
  | zero => simp [parse] at h
  | succ k ih =>
    cases w with
    | nil => simp [parse] at h
    | cons b w =>
      cases b with
      | false =>
        simp [parse] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [encode]
      | true =>
        cases w with
        | nil => simp [parse] at h
        | cons s w =>
          cases e : parse k w with
          | none => simp [parse, e] at h
          | some pair =>
            obtain ⟨c, u⟩ := pair
            cases f : parse k u with
            | none => simp [parse, e, f] at h
            | some pair =>
              obtain ⟨d, v⟩ := pair
              simp [parse, e, f] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [ih e, ih f]
              simp [encode, List.append_assoc]

/-- Recover a big-endian word using its exact expected width. -/
def unpack : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, x =>
    if x < 2 ^ k then false :: unpack k x
    else true :: unpack k (x - 2 ^ k)

theorem unpack_pack (w : List Bool) : unpack w.length (pack w) = w := by
  induction w with
  | nil => rfl
  | cons b w hw =>
    have h := pack_lt w
    cases b with
    | false => simp [unpack, pack, h, hw]
    | true =>
      have ht : ¬ 2 ^ w.length + pack w < 2 ^ w.length := by omega
      have hs : 2 ^ w.length + pack w - 2 ^ w.length = pack w := by omega
      simp [pack, unpack, ht, hs, hw]

/-- A natural key outside its declared order's exact bit width is rejected. -/
def decodePacked (n x : Nat) : Option Forest :=
  if x < 2 ^ (3 * n - 1) then decode (unpack (3 * n - 1) x) else none

theorem decode_order_packed (t : Forest) :
    decodePacked (order t) (pack (word t)) = some t := by
  have h : 3 * order t - 1 = (word t).length := by have := word_length t; omega
  simp [decodePacked, h, pack_lt, unpack_pack, decode_encode]

theorem decode_sound {w : List Bool} {t : Forest} (h : decode w = some t) :
    w = word t := by
  cases w with
  | nil => simp [decode] at h
  | cons b w =>
    cases b with
    | false => simp [decode] at h
    | true =>
      cases e : parse w.length w with
      | none => simp [decode, e] at h
      | some pair =>
        obtain ⟨u, r⟩ := pair
        cases r with
        | nil =>
          simp [decode, e] at h
          subst u
          simpa [word] using parse_sound e
        | cons b r => simp [decode, e] at h

theorem unpack_length (n x : Nat) : (unpack n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [unpack]; split <;> simp [ih]

theorem pack_unpack {n x : Nat} (h : x < 2 ^ n) : pack (unpack n x) = x := by
  induction n generalizing x with
  | zero => have hx : x = 0 := by simp at h; omega
            simp [unpack, pack, hx]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    simp only [unpack]
    split
    · next hx => simp [pack, ih hx]
    · next hx =>
        have hr : x - 2 ^ k < 2 ^ k := by omega
        simp only [pack, if_true, unpack_length, ih hr]
        omega

theorem decodePacked_sound {n x : Nat} {t : Forest} (h : decodePacked n x = some t) :
    order t = n ∧ pack (word t) = x := by
  unfold decodePacked at h
  split at h
  · next hb =>
    have hw := decode_sound h
    have hl := unpack_length (3*n-1) x
    rw [hw] at hl
    have ht := word_length t
    have ho : 0 < order t := by simp [order]
    constructor
    · omega
    · calc
        pack (word t) = pack (unpack (3*n-1) x) := congrArg pack hw.symm
        _ = x := pack_unpack hb
  · contradiction

/-- Recursive internal vertex indexing: the root lives on the right, and the
left block is the new first child's entire subtree. -/
def Vertex : Forest → Type
  | .nil => Unit
  | .cons _ c d => Vertex c ⊕ Vertex d

def root : (t : Forest) → Vertex t
  | .nil => ()
  | .cons _ _ d => .inr (root d)

def Arc : (t : Forest) → Vertex t → Vertex t → Prop
  | .nil, _, _ => False
  | .cons _ c _, .inl x, .inl y => Arc c x y
  | .cons _ _ d, .inr x, .inr y => Arc d x y
  | .cons s c d, .inl x, .inr y => s = false ∧ x = root c ∧ y = root d
  | .cons s c d, .inr x, .inl y => s = true ∧ x = root d ∧ y = root c

/-- A faithful concrete presentation, not merely a matching degree sequence. -/
structure Realizes {V : Type*} (g : V → V → Prop) (t : Forest) where
  vertices : V ≃ Vertex t
  arc_iff : ∀ a b, g a b ↔ Arc t (vertices a) (vertices b)

def Embeds {V H : Type*} (g : V → V → Prop) (host : H → H → Prop) :=
  ∃ f : V → H, Function.Injective f ∧ ∀ a b, g a b → host (f a) (f b)

/-- A verified embedding for a *packed* certificate representative transfers
to the given concrete orientation whenever its faithful signed tree
presentation has the certificate's order and exact key. -/
theorem transfer_packed_embedding {V H : Type*} {g : V → V → Prop}
    {host : H → H → Prop} {t u : Forest} (presentation : Realizes g t)
    (sameOrder : order t = order u) (sameKey : pack (word t) = pack (word u))
    (receipt : Embeds (Arc u) host) : Embeds g host := by
  have h : t = u := packed_word_inj_of_order sameOrder sameKey
  subst u
  obtain ⟨f, hf, hfA⟩ := receipt
  exact ⟨f ∘ presentation.vertices, hf.comp presentation.vertices.injective,
    fun a b h => hfA _ _ ((presentation.arc_iff a b).mp h)⟩

theorem transfer_decoded_receipt {V H : Type*} {g : V → V → Prop}
    {host : H → H → Prop} {t u : Forest} (presentation : Realizes g t)
    (decoded : decodePacked (order t) (pack (word t)) = some u)
    (receipt : Embeds (Arc u) host) : Embeds g host := by
  obtain ⟨hn, hk⟩ := decodePacked_sound decoded
  exact transfer_packed_embedding presentation hn.symm hk.symm receipt

/-- A receipt that proves every successfully decoded key usable is sufficient
on any faithfully presented concrete orientation whose exact key is in the
roster. This does not assert that any externally computed roster is complete. -/
theorem transfer_roster {V H : Type*} {g : V → V → Prop}
    {host : H → H → Prop} {t : Forest} (presentation : Realizes g t) (keys : List Nat)
    (mem : pack (word t) ∈ keys)
    (check : ∀ x ∈ keys, ∃ u, decodePacked (order t) x = some u ∧ Embeds (Arc u) host) :
    Embeds g host := by
  obtain ⟨u, hx, hu⟩ := check _ mem
  exact transfer_decoded_receipt presentation hx hu

/-- Reverse every child edge, without changing the chosen rooted shape. -/
def flip : Forest → Forest
  | .nil => .nil
  | .cons s c d => .cons (!s) (flip c) (flip d)

def flipVertices : (t : Forest) → Vertex t ≃ Vertex (flip t)
  | .nil => Equiv.refl _
  | .cons _ c d => Equiv.sumCongr (flipVertices c) (flipVertices d)

theorem flip_root (t : Forest) : flipVertices t (root t) = root (flip t) := by
  induction t with
  | nil => rfl
  | cons s c d hc hd =>
    change Sum.inr (flipVertices d (root d)) = Sum.inr (root (flip d))
    rw [hd]

theorem flip_arc (t : Forest) (a b : Vertex t) :
    Arc (flip t) (flipVertices t a) (flipVertices t b) ↔ Arc t b a := by
  induction t with
  | nil => rfl
  | cons s c d hc hd =>
    cases a with
    | inl a =>
      cases b with
      | inl b => exact hc a b
      | inr b =>
        change ((!s) = false ∧ flipVertices c a = root (flip c) ∧
          flipVertices d b = root (flip d)) ↔ (s = true ∧ b = root d ∧ a = root c)
        rw [← flip_root c, ← flip_root d]
        cases s <;> simp [and_comm]
    | inr a =>
      cases b with
      | inl b =>
        change ((!s) = true ∧ flipVertices d a = root (flip d) ∧
          flipVertices c b = root (flip c)) ↔ (s = false ∧ b = root c ∧ a = root d)
        rw [← flip_root c, ← flip_root d]
        cases s <;> simp [and_comm]
      | inr b => exact hd a b

theorem flip_preserves_order (t : Forest) : order (flip t) = order t := by
  have h : links (flip t) = links t := by
    induction t with
    | nil => rfl
    | cons s c d hc hd => simp [flip, links, hc, hd]
  simp [order, h]

/-- The actual edge relation can instead use a globally reversed packed
representative, provided the verified embedding receipt is for the opposite
host relation. -/
theorem transfer_reversed_receipt {V H : Type*} {g : V → V → Prop}
    {host : H → H → Prop} {t u : Forest} (presentation : Realizes g t)
    (decoded : decodePacked (order t) (pack (word (flip t))) = some u)
    (receipt : Embeds (Arc u) (fun a b => host b a)) : Embeds g host := by
  let v : Realizes (fun a b => g b a) (flip t) :=
    ⟨presentation.vertices.trans (flipVertices t),
      fun a b => (presentation.arc_iff b a).trans (flip_arc t _ _).symm⟩
  rw [← flip_preserves_order t] at decoded
  obtain ⟨f, hf, ha⟩ := transfer_decoded_receipt (host := fun a b => host b a) v decoded receipt
  exact ⟨f, hf, fun a b h => ha b a h⟩

#print axioms transfer_reversed_receipt

example : decodePacked 2 28 = some (.cons true .nil .nil) := by decide
example : decodePacked 2 24 = some (.cons false .nil .nil) := by decide
example : decodePacked 2 26 = none := by decide
example : decodePacked 14 (2^41) = none := by decide
example : (decodePacked 14 1882725389528).isSome = true := by decide

#print axioms decodePacked_sound
#print axioms pack_append
#print axioms transfer_roster

#print axioms parse_sound
#print axioms decode_order_packed
#print axioms transfer_packed_embedding

#print axioms decode_encode
#print axioms packed_word_inj_of_order

end SumnerSignedRoster
