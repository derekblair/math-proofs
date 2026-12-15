import MathProofs.PrototypeMotifs.Direction

/-! No prescribed placement of the pattern shores. Every role ranges
over all vertices, including isolated roles in disconnected patterns. -/
namespace PrototypeMotifs
open Finset
noncomputable section
variable {V : Type} {n : ℕ}

structure Pattern (n : ℕ) where
  edge : Fin n → Fin n → Bool
  symm : ∀ i j, edge i j = edge j i
  simple : ∀ i, edge i i = false

def Emb (G : Host V) (P : Pattern n) (ind : Bool) (z : Fin n → V) :=
  Function.Injective z ∧ (∀ i j, P.edge i j → z j ∈ G.adj (z i)) ∧
    (ind → ∀ i j, z j ∈ G.adj (z i) → P.edge i j)

def validPair (G : Host V) (P : Pattern n) (ind : Bool) (z : Fin n → V) (a : Fin n × Fin n) :=
  (a.1 = a.2 ∨ z a.1 ≠ z a.2) ∧
  (P.edge a.1 a.2 → z a.2 ∈ G.adj (z a.1)) ∧
  (ind → z a.2 ∈ G.adj (z a.1) → P.edge a.1 a.2)

theorem valid_iff (G : Host V) (P : Pattern n) (ind : Bool) (z : Fin n → V) :
    (∀ a, validPair G P ind z a) ↔ Emb G P ind z := by
  constructor
  · intro h
    exact ⟨fun {i j} e => (h (i,j)).1.resolve_right (not_not.mpr e),
       fun i j => (h (i,j)).2.1,fun a i j => (h (i,j)).2.2 a⟩
  · rintro ⟨inj,g,h⟩ ⟨i,j⟩
    exact ⟨or_iff_not_imp_left.mpr (fun e t => e (inj t)),g _ _,fun u => h u _ _⟩

def edgeCap (k r : ℕ) := (k+2+(2*r+2)) + (k+2+(2*r+2))
def pairCap (k r : ℕ) := prodCap (1+prodCap 1 1) (1+prodCap 1 (edgeCap k r))
def queryCap (k r n : ℕ) := chainCap (pairCap k r) (n*n)

namespace Host
variable [LinearOrder V] [Fintype V] (G : Host V) (k r : ℕ) (b : Bool)

def edge (i j : Fin n) := G.direct k r b i j ++ G.direct k r b j i

def distinct (i j : Fin n) : Poly V n := if i = j then unitP else negate [[.same i j id id]]

def factor (P : Pattern n) (ind : Bool) (a : Fin n × Fin n) :=
  let z := G.edge k r b a.1 a.2
  times (distinct a.1 a.2) (if P.edge a.1 a.2 then z else if ind then negate z else unitP)

def query (P : Pattern n) (ind : Bool) := chain (G.factor k r b P ind) univ.toList

theorem edge_val (p : (G.reps k r b).card ≤ k) (i j : Fin n) (z : Fin n → V) :
    evalP z (G.edge k r b i j) = test (z j ∈ G.adj (z i)) := by
  rw [edge,appP,G.direct_val k r b p,G.direct_val k r b p]
  by_cases e : z j ∈ G.adj (z i)
  · have h := G.cross e
    have t := G.rev e
    cases a : G.side (z i) <;> cases c : G.side (z j) <;>
      cases b <;> simp [a,c,test,t,e] at h ⊢
  · have t : z i ∉ G.adj (z j) := fun v => e (G.rev v)
    simp [test,t,e]

omit [Fintype V] in
theorem distinct_val (i j : Fin n) (z : Fin n → V) :
    evalP z (distinct i j) = test (i = j ∨ z i ≠ z j) := by
  by_cases a : i = j
  · simp [distinct,a,test]
  · rw [distinct,ite_eq_right a,eval_neg]
    by_cases e : z i = z j <;> simp [evalP,evalT,Gate.val,test,a,e]

open scoped Classical in
theorem factor_val (p : (G.reps k r b).card ≤ k) (P : Pattern n) (ind : Bool)
    (z : Fin n → V) (a : Fin n × Fin n) :
    evalP z (G.factor k r b P ind a) = test (validPair G P ind z a) := by
  simp only [factor,eval_times,distinct_val]
  cases e : P.edge a.1 a.2 <;> cases ind <;>
    by_cases h : z a.2 ∈ G.adj (z a.1) <;>
    simp [G.edge_val k r b p,validPair,test,e,h]

open scoped Classical in
theorem query_val (p : (G.reps k r b).card ≤ k) (P : Pattern n) (ind : Bool)
    (z : Fin n → V) :
    evalP z (G.query k r b P ind) = test (Emb G P ind z) := by
  rw [query,chain_test _ _ _ (G.factor_val k r b p P ind z)]
  simp only [test,mem_toList,mem_univ,forall_const,valid_iff]

theorem query_short (p : (G.reps k r b).card ≤ k) (P : Pattern n) (ind : Bool) :
    Short (G.fields k r b) (queryCap k r n) (G.query k r b P ind) := by
  have h (a : Fin n × Fin n) : Short (G.fields k r b) (pairCap k r)
      (G.factor k r b P ind a) := by
    have d : Short (G.fields k r b) (1+prodCap 1 1) (distinct a.1 a.2) := by
      unfold distinct
      split
      · exact short_one.weaken (Nat.le_add_right _ _)
      · apply Short.neg
        have e : Reads (G.fields k r b) id := G.self k r b
        simp [Short,Fits,Gate.OK,e]
    have u : Short (G.fields k r b) (edgeCap k r) (G.edge k r b a.1 a.2) :=
      (G.direct_short k r b p _ _).add (G.direct_short k r b p _ _)
    apply d.mul
    split
    · exact u.weaken (by unfold prodCap; omega)
    · split
      · exact u.neg
      · exact short_one.weaken (Nat.le_add_right _ _)
  simpa only [query,queryCap,length_toList,card_univ,Fintype.card_prod,Fintype.card_fin]
    using chain_short _ h univ.toList

end Host
end
end PrototypeMotifs
