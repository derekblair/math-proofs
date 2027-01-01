import MathProofs.HasseJump.ExpressionProbeTerminal
import MathProofs.HasseJump.BagCell

/-! # A bounded batch of nonadaptive terminal queries

Minimize the larger of the two answer sizes over balanced queries.
All row counts used in the proof come from a hidden expression.
Neither its palette nor its shape is an input.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

variable {V : Type} [DecidableEq V]

def subsets : List V → List (Finset V)
  | [] => [∅]
  | x :: xs =>
    let L := subsets xs
    L ++ L.map (insert x)

theorem subset_count (xs : List V) : (subsets xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [subsets,List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    omega

theorem subset_mem (xs : List V) (A : Finset V) : xs.toFinset ∩ A ∈ subsets xs := by
  induction xs with
  | nil => simp [subsets]
  | cons x xs ih =>
    rw [subsets,List.mem_append,List.toFinset_cons]
    by_cases h : x ∈ A
    · refine .inr (List.mem_map.mpr ⟨_,ih,?_⟩)
      ext y
      by_cases e : y = x <;> simp [e,h]
    · apply Or.inl
      have e : insert x xs.toFinset ∩ A = xs.toFinset ∩ A := by
        ext y
        by_cases z : y = x <;> simp [z,h]
      rwa [e]

def cheaper (a b : Answer V) := if a.price ≤ b.price then a else b

omit [DecidableEq V] in
private theorem best (seed : Answer V) (xs : List (Answer V)) :
    xs.foldl cheaper seed ∈ seed :: xs ∧
    ∀ a ∈ seed :: xs, (xs.foldl cheaper seed).price ≤ a.price := by
  induction xs generalizing seed with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨mem,le⟩ := ih (cheaper seed b)
    rw [List.foldl_cons]
    have low := le _ (List.mem_cons_self ..)
    have picks : cheaper seed b = seed ∨ cheaper seed b = b := by
      unfold cheaper
      split <;> simp
    have left : (cheaper seed b).price ≤ seed.price := by
      unfold cheaper
      split <;> omega
    have right : (cheaper seed b).price ≤ b.price := by
      unfold cheaper
      split <;> omega
    constructor
    · rcases List.mem_cons.mp mem with e | m
      · rw [e]
        rcases picks with h | h <;> rw [h] <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact low.trans left
      rcases List.mem_cons.mp ha with rfl | m
      · exact low.trans right
      · exact le _ (List.mem_cons_of_mem _ m)

variable {n : ℕ}

def batch (ask : Oracle (Fin n)) (T : Finset (Fin n)) :=
  ((subsets (Frontier.Exact.row T).reverse).map (fun W => ask T (T ∩ W))).filter fun a =>
    decide (3 * (T ∩ a.side).card ≤ 2 * T.card ∧
      3 * (T ∩ (univ \ a.side)).card ≤ 2 * T.card)

def query (ask : Oracle (Fin n)) (T : Finset (Fin n)) : Answer (Fin n) :=
  match batch ask T with
  | [] => ⟨∅,∅,∅⟩
  | a :: xs => xs.foldl cheaper a

theorem queries (T : Finset (Fin n)) :
    (subsets (Frontier.Exact.row T).reverse).length = 2 ^ T.card := by
  rw [subset_count,List.length_reverse,Frontier.Exact.row_length]

variable {G : Fin n → Fin n → Prop} [DecidableRel G] {ask : Oracle (Fin n)} {k b : ℕ}

theorem query_spec (p : Plan G k b univ) (ok : Separates G ask)
    (T : Finset (Fin n)) (many : 2 ≤ T.card) :
    Balanced T (query ask T).side ∧ Sound G (query ask T) ∧ (query ask T).price ≤ k := by
  obtain ⟨A,bal,low⟩ := balance p T many
  obtain ⟨eq,_,le⟩ := ok T (T ∩ A) inter_subset_left
  have hit : ask T (T ∩ A) ∈ batch ask T := by
    apply List.mem_filter.mpr
    have mem := subset_mem (Frontier.Exact.row T).reverse A
    rw [List.toFinset_reverse,Frontier.Exact.row_set] at mem
    refine ⟨List.mem_map.mpr ⟨_,mem,?_⟩,decide_eq_true ?_⟩
    · rw [← inter_assoc,inter_self]
    · obtain ⟨l,r⟩ := bal
      have u := partition T (ask T (T ∩ A)).side
      have v := partition T A
      rw [eq] at u ⊢
      exact ⟨l,by omega⟩
  have win : query ask T ∈ batch ask T ∧ (query ask T).price ≤ (ask T (T ∩ A)).price := by
    unfold query
    cases e : batch ask T with
    | nil => rw [e] at hit; contradiction
    | cons a xs =>
      rw [e] at hit
      exact ⟨(best a xs).1,(best a xs).2 _ hit⟩
  obtain ⟨inList,yes⟩ := List.mem_filter.mp win.1
  obtain ⟨W,_,same⟩ := List.mem_map.mp inList
  refine ⟨by unfold Balanced; exact of_decide_eq_true yes,?_,win.2.trans ((le A rfl).trans low)⟩
  rw [← same]
  exact (ok T _ inter_subset_left).2.1

end HasseJump.Clique.Search.Probe
