import MathProofs.DyadicRank.StoredRetainedStart
import MathProofs.DyadicRank.StoredRetainedPorts

/-! Number all registers once. The same translation handles both
endpoints, all middle ports, and arbitrary scratch reuse. -/
noncomputable section
namespace DyadicRank.StoredRetained.Lower
open StoredBit.Stream StoredLift StoredBody Tape.Formula
open StoredJet (Program)
open StoredNumber (layout)
variable {n p q : ℕ}

def row : Sieve.Pinned.Role p → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr i => i.val+2

def port (i : StoredJet.Site (n+n) p) := index n (row i.1) i.2.val

theorem port_lt (i : StoredJet.Site (n+n) p) : port i < width p n := by
  apply index_lt
  · rcases i with ⟨(a|j),x⟩
    · cases a <;> simp [row]
    · simp [row]
  · have := i.2.isLt
    omega

theorem ports_eq (v d : ℕ → ZMod q) :
    (fun i : StoredJet.Site (n+n) p => dual (signal v d (address (port i)))) =
      sites p n (signal v d) := by
  funext i
  rcases i with ⟨(a|j),x⟩
  · cases a <;> rfl
  · rfl

def build (q : ℕ) (P : Program (n+n) p) :=
  let e := layout (n+n) p P.k
  translate e P.code (startFile q (width p n) e (initialName P.k (width p n) port))

def plan (q : ℕ) (a : Fin n) (P : Program (n+n) p) : Plan q :=
  let u := build q P
  ⟨n,p,a,u.body,u.addr (layout (n+n) p P.k) (slot (StoredJet.Site (n+n) p) P.k 0)⟩

theorem build_match (P : Program (n+n) p) (v d : ℕ → ZMod q)
    (hd : ∀ j, address (width p n) ≤ j → d j = 0) :
    Match (layout (n+n) p P.k) (width p n) v d
      (Tape.run P.code (initial P.k (sites p n (signal v d)))) (build q P) := by
  rw [← ports_eq]
  exact (start_match _ port port_lt v d hd).run hd P.code

theorem supplied_plan (q : ℕ) (a : Fin n) (P : Program (n+n) p) : supplied (plan q a P) := by
  have h := build_match P (fun _ => (0 : ZMod q)) (fun _ => 0) (fun _ _ => rfl)
  exact ⟨h.legal,h.spaced,h.live _⟩

theorem plan_value (a : Fin n) (P : Program (n+n) p) (v d : Weight q) (u : List ℕ) :
    let c := plan q a P
    dual (primal c v u,deriv c v d u) = StoredSynth.result P (sites p n (loadRow p a u v d)) := by
  have h := build_match P (assign n a.val u v) (tangent n (width p n) u v d)
    (fun _ hj => ite_eq_right (Nat.not_lt.mpr hj))
  exact h.value (slot (StoredJet.Site (n+n) p) P.k 0)

end DyadicRank.StoredRetained.Lower
