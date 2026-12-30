import MathProofs.DyadicRank.StoredCutInherit
import MathProofs.DyadicRank.StoredCutDirect

/-! Collect the independent middle rows into one rectangle. The
diagonal is removed by the recursion on the ordered partition. -/
noncomputable section
namespace DyadicRank.StoredCut
open Finset Hier
variable {I K : Type} [CommRing K] {n p R : ℕ} {s t : Finset (Fin n)}
variable {c : Fin n → ℕ} {N : Fin n → List (Fin n)}

def summand (N : Fin n → List (Fin n)) (u v : Fin n → Scalar I K)
    (zs : List (Fin n → Scalar I K)) (x y : Fin n) :=
  (if x ≠ y then u x * v y else 0) * (zs.map fun z => walk N univ z x y).prod

theorem assemble (zs : List (Fin n → Scalar I K))
    (h : ∀ z ∈ zs, Low s t c R (walk N univ z)) :
    ∃ a : Rect (Fin n) (Scalar I K), a.length = zs.length ∧
      (∀ w ∈ a, w.length ≤ R ∧ Priced s t c w) ∧
      ∀ x ∈ s, ∀ y ∈ t, point a x y = (zs.map fun z => walk N univ z x y).prod := by
  induction zs with
  | nil => exact ⟨[],rfl,by simp,fun _ _ _ _ => rfl⟩
  | cons z zs ih =>
    obtain ⟨w,hw,hp,he⟩ := h z List.mem_cons_self
    obtain ⟨a,hl,ha,hf⟩ := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    refine ⟨w :: a,by simp only [List.length_cons,hl],?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨hw,hp⟩
      exact ha u hu
    · intro x hx y hy
      change entry w x y * point a x y = walk N univ z x y * (zs.map fun f => walk N univ f x y).prod
      rw [he x hx y hy,hf x hx y hy]

theorem orient (hj : Disjoint s t) (u v : Fin n → Scalar I K)
    (hu : ∀ x, Can ∅ 0 (u x)) (hv : ∀ y, Can ∅ 0 (v y))
    (zs : List (Fin n → Scalar I K)) (hl : zs.length ≤ p)
    (h : ∀ z ∈ zs, Low s t c R (walk N univ z)) :
    Can ∅ (hybridCost s t c p (R+1)) (rect (summand N u v zs) s t) := by
  obtain ⟨a,ha,hw,he⟩ := assemble zs h
  have eq : rect (summand N u v zs) s t =
      ∑ x ∈ s, ∑ y ∈ t, u x * v y * point a x y := by
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have hn : x ≠ y := fun e => disjoint_left.mp hj hx (e ▸ hy)
    rw [summand,ite_eq_left hn,he x hx y hy]
  rw [eq]
  exact hybrid a u v hu hv (Nat.succ_pos _) (ha.trans_le hl)
    (fun w hm => ⟨(hw w hm).1.trans (Nat.le_succ _),(hw w hm).2⟩)

end DyadicRank.StoredCut
