import MathProofs.HasseJump.ExpressionProbeQuery

/-! # Every step produces two smaller nonempty regions

A balanced cut of the tests need not split the region. In that case
it has compressed the tests enough to peel a vertex immediately.
-/

namespace HasseJump.Clique.Search.Probe
open Finset Cuts

structure Division (V : Type) where
  left : Finset V
  right : Finset V
  first : Finset V
  second : Finset V

variable {n : ℕ}

def peel (S T : Finset (Fin n)) : Division (Fin n) :=
  match Frontier.Exact.row S with
  | [] => ⟨∅,∅,∅,∅⟩
  | v :: _ => ⟨{v},S \ {v},∅,insert v T⟩

def cut (S T : Finset (Fin n)) (a : Answer (Fin n)) : Division (Fin n) :=
  let L := S ∩ a.side
  let R := S ∩ (univ \ a.side)
  let U := (T ∩ a.side) ∪ a.near
  let W := (T ∩ (univ \ a.side)) ∪ a.far
  if L = ∅ then peel S W else if R = ∅ then peel S U else ⟨L,R,U,W⟩

def divide (ask : Oracle (Fin n)) (S T : Finset (Fin n)) :=
  if 2 ≤ T.card then cut S T (query ask T) else peel S T

structure Split (G : Fin n → Fin n → Prop) (k : ℕ) (S : Finset (Fin n))
    (d : Division (Fin n)) : Prop where
  cover : d.left ∪ d.right = S
  sep : Disjoint d.left d.right
  left : d.left.Nonempty
  right : d.right.Nonempty
  first : Tests G d.left d.first
  second : Tests G d.right d.second
  small : d.first.card ≤ 3*k+1
  short : d.second.card ≤ 3*k+1

variable {G : Fin n → Fin n → Prop} {k b : ℕ} {S T : Finset (Fin n)}

theorem peel_spec (big : 2 ≤ S.card) (h : Tests G S T) (lim : T.card ≤ 3*k) :
    Split G k S (peel S T) := by
  unfold peel
  cases e : Frontier.Exact.row S with
  | nil =>
    have := Frontier.Exact.row_length S
    rw [e,List.length_nil] at this
    omega
  | cons v xs =>
    have m : v ∈ S := by
      rw [← Frontier.Exact.row_set S,List.mem_toFinset,e]
      exact List.mem_cons_self ..
    have sub : {v} ⊆ S := singleton_subset_iff.mpr m
    refine ⟨union_sdiff_of_subset sub,disjoint_left.mpr (fun _ a c => (mem_sdiff.mp c).2 a),
      singleton_nonempty v,?_,one _ _,h.peel v,by simp,?_⟩
    · change (S \ {v}).Nonempty
      rw [← card_pos,card_sdiff_of_subset sub,card_singleton]
      omega
    · exact (card_insert_le v T).trans (Nat.succ_le_succ lim)

theorem cut_spec (big : 2 ≤ S.card) (h : Tests G S T) (lim : T.card ≤ 3*k+1)
    {a : Answer (Fin n)} (bal : Balanced T a.side) (ok : Sound G a) (low : a.price ≤ k) :
    Split G k S (cut S T a) := by
  have l := h.restrict ok.1
  have r := h.restrict ok.2
  obtain ⟨b₁,b₂⟩ := bal
  obtain ⟨p₁,p₂⟩ := max_le_iff.mp low
  have u : ((T ∩ a.side) ∪ a.near).card ≤ 3*k :=
    (card_union_le _ _).trans (by omega)
  have w : ((T ∩ (univ \ a.side)) ∪ a.far).card ≤ 3*k :=
    (card_union_le _ _).trans (by omega)
  have cover : (S ∩ a.side) ∪ (S ∩ (univ \ a.side)) = S := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff,mem_univ,true_and]
    tauto
  dsimp only [cut]
  split
  · rename_i e
    rw [e,empty_union] at cover
    rw [cover] at r
    exact peel_spec big r w
  rename_i ne
  split
  · rename_i e
    rw [e,union_empty] at cover
    rw [cover] at l
    exact peel_spec big l u
  rename_i other
  refine ⟨cover,?_,nonempty_iff_ne_empty.mpr ne,nonempty_iff_ne_empty.mpr other,
    l,r,Nat.le_succ_of_le u,Nat.le_succ_of_le w⟩
  exact disjoint_left.mpr fun _ x y => (mem_sdiff.mp (mem_inter.mp y).2).2 (mem_inter.mp x).2

variable [DecidableRel G] {ask : Oracle (Fin n)}

theorem divide_spec (p : Plan G k b univ) (pos : 0 < k) (ok : Separates G ask)
    (big : 2 ≤ S.card) (h : Tests G S T) (lim : T.card ≤ 3*k+1) :
    Split G k S (divide ask S T) := by
  unfold divide
  split
  · rename_i many
    obtain ⟨bal,good,le⟩ := query_spec p ok T many
    exact cut_spec big h lim bal good le
  · exact peel_spec big h (by omega)

end HasseJump.Clique.Search.Probe
