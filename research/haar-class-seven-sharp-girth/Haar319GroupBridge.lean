import Haar319BipartiteBridge

namespace Haar319.GraphBridge

/-- The elementary group identities used here, without importing Mathlib. -/
structure PortGroup (G : Type) where
  mul : G → G → G
  one : G
  inv : G → G
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  right_one : ∀ x, mul x one = x
  inv_left : ∀ x, mul (inv x) x = one
  inv_right : ∀ x, mul x (inv x) = one

variable {G : Type} (g : PortGroup G)

def haarStep (ports : Fin 3 → G) (s : Bool × G) (i : Fin 3) : Bool × G :=
  (!s.1, g.mul s.2 (if s.1 then ports i else g.inv (ports i)))

def haarShift (a : G) (s : Bool × G) : Bool × G := (s.1, g.mul a s.2)

theorem haarStep_inv (ports : Fin 3 → G) (s : Bool × G) (i : Fin 3) :
    haarStep g ports (haarStep g ports s i) i = s := by
  rcases s with ⟨s,x⟩
  cases s <;> simp [haarStep, g.assoc, g.inv_left, g.inv_right, g.right_one]

theorem haarShift_comm (ports : Fin 3 → G) (a : G) (s : Bool × G) (i : Fin 3) :
    haarShift g a (haarStep g ports s i) = haarStep g ports (haarShift g a s) i := by
  simp [haarShift, haarStep, g.assoc] <;> rfl

theorem haarShift_start (s : Bool × G) (side : s.1 = false) :
    haarShift g (g.inv s.2) s = (false, g.one) := by
  simp [haarShift,side,g.inv_left]

theorem encode_fold {S T : Type} (stepS : S → Fin 3 → S) (stepT : T → Fin 3 → T)
    (encode : S → T) (step_eq : ∀ s i, encode (stepS s i) = stepT (encode s) i)
    (s : S) (w : List (Fin 3)) :
    encode (w.foldl stepS s) = w.foldl stepT (encode s) := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => simpa only [List.foldl_cons, step_eq] using ih (stepS s i)

/-- Translate an actual Haar cycle to the side-zero origin and forward its
endpoints to a certificate representation. The encoder needn't be injective
for this implication: equality of concrete endpoints suffices. -/
theorem no_short_haar_cycle_of_certificate
    (ports : Fin 3 → G) {T : Type} (stepT : T → Fin 3 → T) (encode : Bool × G → T)
    (step_eq : ∀ s i, encode (haarStep g ports s i) = stepT (encode s) i)
    (h n : Nat) (lo : 4 ≤ n) (hi : n ≤ 2*h)
    (uniq : ∀ A B : List (Fin 3), A.length = h → B.length = h →
      Haar319.nonbacktracking A = true → Haar319.nonbacktracking B = true →
      A.foldl stepT (encode (false, g.one)) = B.foldl stepT (encode (false, g.one)) → A = B)
    (v : Fin n → Bool × G) (simple : ∀ a b, v a = v b → a = b)
    (edge : ∀ i, ∃ c, haarStep g ports (v i) c = v (nextFin (by omega) i)) : False := by
  apply no_short_bipartite_cycle (haarStep g ports) (haarStep_inv g ports)
    Prod.fst (fun _ _ => rfl) (false, g.one) h n lo hi _ _ v simple edge
  · intro s hs
    exact ⟨haarShift g (g.inv s.2),haarShift_comm g ports _,haarShift_start g s hs⟩
  · intro A B al bl an bn ep
    apply uniq A B al bl an bn
    simpa only [encode_fold _ _ encode step_eq] using congrArg encode ep

#print axioms no_short_haar_cycle_of_certificate
end Haar319.GraphBridge
