import MathProofs.HasseJump.BagGuideSplit
import MathProofs.HasseJump.BagGuideResidual
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.ProdSigma

/-! # A finite network for the first guide test

Keep the ports of inactive names but omit their split and graph arcs. For
an admissible query the inactive ports are isolated. The source, sink,
protected split and graph arcs each occur in all t+1 copies of one list.
The other split arcs occur just once, in a separate list.
-/

namespace HasseJump.Frontier.Detour.Guide
open Finset Detour

abbrev Port (n : ℕ) := Option (Option (Fin n × Bool))

variable {n : ℕ} {G : Fin n → Fin n → Bool} {U W Z A I O : Area n} {t : ℕ}
  {S : Finset (Port n)}

def source : Port n := none
def sink : Port n := some none
def pin (x : Fin n) : Port n := some (some (x, false))
def pout (x : Fin n) : Port n := some (some (x, true))

theorem card_port (n : ℕ) : Fintype.card (Port n) = 2*n+2 := by
  simp only [Port, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

def inputs (U Z : Area n) (S : Finset (Port n)) := (U \ Z).filter fun x => pin x ∈ S
def outputs (U Z : Area n) (S : Finset (Port n)) := (U \ Z).filter fun x => pout x ∈ S

def highArcs (G : Fin n → Fin n → Bool) (U W Z A : Area n) : List (Port n × Port n) :=
  let D := (U \ Z).sort (· ≤ ·)
  (A.sort (· ≤ ·)).map (fun x => (source, pin x)) ++
    (((W \ (Z ∪ A)).sort (· ≤ ·)).map (fun x => (pout x, sink)) ++
    ((((U \ Z) ∩ W).sort (· ≤ ·)).map (fun x => (pin x, pout x)) ++
    ((D ×ˢ D).filter (fun e => G e.1 e.2)).map (fun e => (pout e.1, pin e.2))))

def repeatArcs (L : List (Port n × Port n)) : ℕ → List (Port n × Port n)
  | 0 => []
  | k+1 => L ++ repeatArcs L k

def unitArcs (D : Area n) := (D.sort (· ≤ ·)).map fun x => (pin x, pout x)

def network (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A : Area n) :=
  repeatArcs (highArcs G U W Z A) (t+1) ++ unitArcs ((U \ Z) \ W)

theorem network_length (G : Fin n → Fin n → Bool) (U W : Area n) (t : ℕ) (Z A : Area n) :
    (network G U W t Z A).length ≤ (3*n+n*n)*(t+1)+n := by
  have size (D : Area n) : D.card ≤ n := by simpa using card_le_univ D
  have repeated (L : List (Port n × Port n)) (k : ℕ) :
      (repeatArcs L k).length = L.length * k := by
    induction k with
    | zero => simp [repeatArcs]
    | succ k ih => rw [repeatArcs, List.length_append, ih, Nat.mul_succ, add_comm]
  rw [network, List.length_append, repeated, unitArcs, List.length_map, length_sort]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ ?_) (size _)
  simp only [highArcs, List.length_append, List.length_map, length_sort]
  have shape : 3*n+n*n = n+(n+(n+n*n)) := by omega
  rw [shape]
  refine Nat.add_le_add (size _) (Nat.add_le_add (size _) (Nat.add_le_add (size _) ?_))
  apply (List.length_filter_le _ _).trans
  rw [List.length_product, length_sort]
  exact Nat.mul_le_mul (size _) (size _)

theorem cap_repeatArcs (S : Finset (Port n)) (L : List (Port n × Port n)) (k : ℕ) :
    Flow.cap S (repeatArcs L k) = k * Flow.cap S L := by
  induction k with
  | zero => simp [repeatArcs, Flow.cap]
  | succ k ih => rw [repeatArcs, Flow.cap_append, ih, Nat.succ_mul, add_comm]

theorem cap_unitArcs (S : Finset (Port n)) (D : Area n) :
    Flow.cap S (unitArcs D) = (D.filter fun x => pin x ∈ S ∧ pout x ∉ S).card := by
  have aux (L : List (Fin n)) :
      Flow.cap S (L.map fun x => (pin x, pout x)) =
        (L.map fun x => if pin x ∈ S ∧ pout x ∉ S then 1 else 0).sum := by
    induction L with
    | nil => rfl
    | cons x L ih => simp only [List.map_cons, Flow.cap, List.sum_cons, ih]
  rw [unitArcs, aux, ← List.sum_toFinset _ (sort_nodup _ _), sort_toFinset]
  simp

theorem highArcs_zero :
    Flow.cap S (highArcs G U W Z A) = 0 ↔
      (∀ x ∈ A, source ∈ S → pin x ∈ S) ∧
      (∀ x ∈ W \ (Z ∪ A), pout x ∈ S → sink ∈ S) ∧
      (∀ x ∈ (U \ Z) ∩ W, pin x ∈ S → pout x ∈ S) ∧
      (∀ x y, x ∈ U \ Z → y ∈ U \ Z → G x y = true → pout x ∈ S → pin y ∈ S) := by
  have zero (L : List (Port n × Port n)) :
      Flow.cap S L = 0 ↔ ∀ e ∈ L, e.1 ∈ S → e.2 ∈ S := by
    induction L with
    | nil => simp [Flow.cap]
    | cons e L ih =>
      obtain ⟨x, y⟩ := e
      rw [Flow.cap, Nat.add_eq_zero_iff, ih, List.forall_mem_cons]
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx, hy]
  simp only [zero, highArcs, List.forall_mem_append, List.forall_mem_map, mem_sort,
    List.forall_mem_filter]
  simp only [Prod.forall, List.mem_product, mem_sort, and_imp]

theorem network_exact (h : Flow.cap S (highArcs G U W Z A) = 0) (t : ℕ) :
    Flow.cap S (network G U W t Z A) = (inputs U Z S \ outputs U Z S).card := by
  rw [network, Flow.cap_append, cap_repeatArcs, h, mul_zero, zero_add, cap_unitArcs]
  apply congrArg Finset.card
  ext x
  simp only [inputs, outputs, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨⟨dx, _⟩, p, q⟩
    exact ⟨⟨dx, p⟩, fun k => q k.2⟩
  rintro ⟨⟨dx, p⟩, k⟩
  have q : pout x ∉ S := fun m => k ⟨dx, m⟩
  exact ⟨⟨dx, fun w => q ((highArcs_zero.mp h).2.2.1 x
    (mem_inter.mpr ⟨mem_sdiff.mpr dx, w⟩) p)⟩, p, q⟩

/-- Decode an affordable cut, discarding any inactive ports on the source side. -/
theorem network_shore (q : (Z, A) ∈ queries W t) (sub : W ⊆ U)
    (hs : source ∈ S) (hd : sink ∉ S)
    (low : Flow.cap S (network G U W t Z A) ≤ t - Z.card) :
    Shore G U W t Z A (inputs U Z S) (outputs U Z S) ∧
      (inputs U Z S \ outputs U Z S).card = Flow.cap S (network G U W t Z A) := by
  have h : Flow.cap S (highArcs G U W Z A) = 0 := by
    rw [network, Flow.cap_append, cap_repeatArcs] at low
    by_contra bad
    have ge := Nat.mul_le_mul_left (t+1) (Nat.one_le_iff_ne_zero.mpr bad)
    rw [mul_one] at ge
    omega
  have eq := network_exact h t
  obtain ⟨feed, drain, protect, edge⟩ := highArcs_zero.mp h
  obtain ⟨⟨_, ha⟩, _⟩ := mem_queries.mp q
  refine ⟨⟨filter_subset _ _, filter_subset _ _, ?_, ?_, ?_, ?_, eq ▸ low⟩, eq.symm⟩
  · intro x hx
    obtain ⟨w, z⟩ := mem_sdiff.mp (ha hx)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub w, z⟩, feed x hx hs⟩
  · exact disjoint_left.mpr fun x hx m => hd (drain x hx (mem_filter.mp m).2)
  · intro x mx y my e
    obtain ⟨dx, px⟩ := mem_filter.mp mx
    exact mem_filter.mpr ⟨my, edge x y dx my e px⟩
  · refine disjoint_left.mpr fun x w m => ?_
    obtain ⟨i, o⟩ := mem_sdiff.mp m
    obtain ⟨d, p⟩ := mem_filter.mp i
    exact o (mem_filter.mpr ⟨d, protect x (mem_inter.mpr ⟨d, w⟩) p⟩)

/-- Encode a shore with exactly its claimed charge. -/
theorem Shore.network_cut (h : Shore G U W t Z A I O) :
    ∃ S : Finset (Port n), source ∈ S ∧ sink ∉ S ∧
      Flow.cap S (network G U W t Z A) = (I \ O).card := by
  obtain ⟨si, so, ai, bo, edge, off, _⟩ := h
  let S : Finset (Port n) := insert source (I.image pin ∪ O.image pout)
  have ip (x : Fin n) : pin x ∈ S ↔ x ∈ I := by simp [S, source, pin, pout]
  have op (x : Fin n) : pout x ∈ S ↔ x ∈ O := by simp [S, source, pin, pout]
  refine ⟨S, mem_insert_self _ _, by simp [S, source, sink, pin, pout], ?_⟩
  have high : Flow.cap S (highArcs G U W Z A) = 0 := by
    refine highArcs_zero.mpr ⟨fun x hx _ => (ip x).mpr (ai hx), ?_, ?_, ?_⟩
    · exact fun x hx m => (disjoint_left.mp bo hx ((op x).mp m)).elim
    · intro x hx m
      apply (op x).mpr
      by_contra bad
      exact disjoint_left.mp off (mem_inter.mp hx).2 (mem_sdiff.mpr ⟨(ip x).mp m, bad⟩)
    exact fun x y _ my e m => (ip y).mpr (edge x ((op x).mp m) y my e)
  have ii : inputs U Z S = I := by
    ext x
    rw [inputs, mem_filter, ip]
    exact ⟨And.right, fun m => ⟨si m, m⟩⟩
  have oo : outputs U Z S = O := by
    ext x
    rw [outputs, mem_filter, op]
    exact ⟨And.right, fun m => ⟨so m, m⟩⟩
  rw [network_exact high, ii, oo]

end HasseJump.Frontier.Detour.Guide
