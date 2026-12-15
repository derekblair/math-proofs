import MathProofs.C6Sharp.Regular
import MathProofs.C6Sharp.Exceptions
import MathProofs.C6Sharp.Core

/-! Apply the checked charts to an arbitrary largest matching in the selected graph. -/

open Finset

namespace C6Skeleton
open C6MaxMatching Ports Finset ContactMask
set_option maxHeartbeats 0
set_option maxRecDepth 50000

private theorem indexed_prefix {V : Type*} {k : ℕ} (pos : 0 < k)
    (e : Fin k → Bool → V)
    (inj : Function.Injective (fun p : Fin k × Bool => e p.1 p.2)) :
    ∃ s : Nat → V, InjectiveOnPrefix s (2*k) ∧
      (∀ i : Fin k, s (2*i.val) = e i false ∧ s (2*i.val+1) = e i true) := by
  let pair (i : Nat) : Fin k × Bool := ⟨⟨(i/2)%k,Nat.mod_lt _ pos⟩,decide (i%2=1)⟩
  let s (i : Nat) := e (pair i).1 (pair i).2
  refine ⟨s, ?_, ?_⟩
  · intro i j hi hj h
    have he : pair i = pair j := inj h
    have p := congrArg (fun x : Fin k × Bool => x.1.val) he
    have b := congrArg Prod.snd he
    change (i/2)%k = (j/2)%k at p
    change decide (i%2=1) = decide (j%2=1) at b
    rw [Nat.mod_eq_of_lt (by omega : i/2<k),Nat.mod_eq_of_lt (by omega : j/2<k)] at p
    by_cases ai : i%2=1 <;> by_cases aj : j%2=1
    · omega
    · simp [ai,aj] at b
    · simp [ai,aj] at b
    · omega
  · intro i
    have a : 2*i.val/2=i.val := by omega
    have b : (2*i.val+1)/2=i.val := by omega
    have c : (2*i.val)%2=0 := by omega
    have d : (2*i.val+1)%2=1 := by omega
    simp [s,pair,a,b,c,d,Nat.mod_eq_of_lt i.isLt]

section
variable {V : Type} [Fintype V] [DecidableEq V]
  (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
  (sub : H ≤ G) (strong : StrongEdges G H)
  (free : ¬ ∃ x : V, ∃ p : G.Walk x x, p.IsCycle ∧ p.length = 6)
include sub strong free

private theorem count3_0 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[0]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_0
      (fun p hp => List.all_eq_true.mp pathsSound3_0 p hp) regular_3_0_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_0
      (fun p hp => List.all_eq_true.mp pathsSound3_0 p hp) regular_3_0_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_0
      (fun p hp => List.all_eq_true.mp pathsSound3_0 p hp) regular_3_0_7
private theorem count3_1 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[1]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_1
      (fun p hp => List.all_eq_true.mp pathsSound3_1 p hp) regular_3_1_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_1
      (fun p hp => List.all_eq_true.mp pathsSound3_1 p hp) regular_3_1_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_1
      (fun p hp => List.all_eq_true.mp pathsSound3_1 p hp) regular_3_1_7
private theorem count3_2 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[2]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_2
      (fun p hp => List.all_eq_true.mp pathsSound3_2 p hp) regular_3_2_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_2
      (fun p hp => List.all_eq_true.mp pathsSound3_2 p hp) regular_3_2_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_2
      (fun p hp => List.all_eq_true.mp pathsSound3_2 p hp) regular_3_2_7
private theorem count3_3 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[3]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_3
      (fun p hp => List.all_eq_true.mp pathsSound3_3 p hp) regular_3_3_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_3
      (fun p hp => List.all_eq_true.mp pathsSound3_3 p hp) regular_3_3_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_3
      (fun p hp => List.all_eq_true.mp pathsSound3_3 p hp) regular_3_3_7
private theorem count3_4 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[4]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_4
      (fun p hp => List.all_eq_true.mp pathsSound3_4 p hp) regular_3_4_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_4
      (fun p hp => List.all_eq_true.mp pathsSound3_4 p hp) regular_3_4_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_4
      (fun p hp => List.all_eq_true.mp pathsSound3_4 p hp) regular_3_4_7
private theorem count3_5 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[5]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_5
      (fun p hp => List.all_eq_true.mp pathsSound3_5 p hp) regular_3_5_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_5
      (fun p hp => List.all_eq_true.mp pathsSound3_5 p hp) regular_3_5_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_5
      (fun p hp => List.all_eq_true.mp pathsSound3_5 p hp) regular_3_5_7
private theorem count3_6 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[6]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_6
      (fun p hp => List.all_eq_true.mp pathsSound3_6 p hp) regular_3_6_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_6
      (fun p hp => List.all_eq_true.mp pathsSound3_6 p hp) regular_3_6_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_6
      (fun p hp => List.all_eq_true.mp pathsSound3_6 p hp) regular_3_6_7
private theorem count3_7 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[7]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_7
      (fun p hp => List.all_eq_true.mp pathsSound3_7 p hp) regular_3_7_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_7
      (fun p hp => List.all_eq_true.mp pathsSound3_7 p hp) regular_3_7_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_7
      (fun p hp => List.all_eq_true.mp pathsSound3_7 p hp) regular_3_7_7
private theorem count3_8 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[8]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_8
      (fun p hp => List.all_eq_true.mp pathsSound3_8 p hp) regular_3_8_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_8
      (fun p hp => List.all_eq_true.mp pathsSound3_8 p hp) regular_3_8_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_8
      (fun p hp => List.all_eq_true.mp pathsSound3_8 p hp) regular_3_8_7
private theorem count3_9 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[9]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_9
      (fun p hp => List.all_eq_true.mp pathsSound3_9 p hp) regular_3_9_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_9
      (fun p hp => List.all_eq_true.mp pathsSound3_9 p hp) regular_3_9_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_9
      (fun p hp => List.all_eq_true.mp pathsSound3_9 p hp) regular_3_9_7
private theorem count3_10 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[10]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_10
      (fun p hp => List.all_eq_true.mp pathsSound3_10 p hp) regular_3_10_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_10
      (fun p hp => List.all_eq_true.mp pathsSound3_10 p hp) regular_3_10_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_10
      (fun p hp => List.all_eq_true.mp pathsSound3_10 p hp) regular_3_10_7
private theorem count3_11 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[11]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_11
      (fun p hp => List.all_eq_true.mp pathsSound3_11 p hp) regular_3_11_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_11
      (fun p hp => List.all_eq_true.mp pathsSound3_11 p hp) regular_3_11_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_11
      (fun p hp => List.all_eq_true.mp pathsSound3_11 p hp) regular_3_11_7
private theorem count3_12 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[12]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_12
      (fun p hp => List.all_eq_true.mp pathsSound3_12 p hp) regular_3_12_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_12
      (fun p hp => List.all_eq_true.mp pathsSound3_12 p hp) regular_3_12_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_12
      (fun p hp => List.all_eq_true.mp pathsSound3_12 p hp) regular_3_12_7
private theorem count3_13 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[13]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_13
      (fun p hp => List.all_eq_true.mp pathsSound3_13 p hp) regular_3_13_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_13
      (fun p hp => List.all_eq_true.mp pathsSound3_13 p hp) regular_3_13_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_13
      (fun p hp => List.all_eq_true.mp pathsSound3_13 p hp) regular_3_13_7
private theorem count3_14 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[14]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_14
      (fun p hp => List.all_eq_true.mp pathsSound3_14 p hp) regular_3_14_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_14
      (fun p hp => List.all_eq_true.mp pathsSound3_14 p hp) regular_3_14_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_14
      (fun p hp => List.all_eq_true.mp pathsSound3_14 p hp) regular_3_14_7
private theorem count3_15 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[15]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_15
      (fun p hp => List.all_eq_true.mp pathsSound3_15 p hp) regular_3_15_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_15
      (fun p hp => List.all_eq_true.mp pathsSound3_15 p hp) regular_3_15_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_15
      (fun p hp => List.all_eq_true.mp pathsSound3_15 p hp) regular_3_15_7
private theorem count3_16 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[16]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_16
      (fun p hp => List.all_eq_true.mp pathsSound3_16 p hp) regular_3_16_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_16
      (fun p hp => List.all_eq_true.mp pathsSound3_16 p hp) regular_3_16_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_16
      (fun p hp => List.all_eq_true.mp pathsSound3_16 p hp) regular_3_16_7
private theorem count3_17 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[17]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_17
      (fun p hp => List.all_eq_true.mp pathsSound3_17 p hp) regular_3_17_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_17
      (fun p hp => List.all_eq_true.mp pathsSound3_17 p hp) regular_3_17_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_17
      (fun p hp => List.all_eq_true.mp pathsSound3_17 p hp) regular_3_17_7
private theorem count3_18 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[18]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_18
      (fun p hp => List.all_eq_true.mp pathsSound3_18 p hp) regular_3_18_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_18
      (fun p hp => List.all_eq_true.mp pathsSound3_18 p hp) regular_3_18_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_18
      (fun p hp => List.all_eq_true.mp pathsSound3_18 p hp) regular_3_18_7
private theorem count3_19 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[19]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_19
      (fun p hp => List.all_eq_true.mp pathsSound3_19 p hp) regular_3_19_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_19
      (fun p hp => List.all_eq_true.mp pathsSound3_19 p hp) regular_3_19_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_19
      (fun p hp => List.all_eq_true.mp pathsSound3_19 p hp) regular_3_19_7
private theorem count3_20 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[20]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_20
      (fun p hp => List.all_eq_true.mp pathsSound3_20 p hp) regular_3_20_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_20
      (fun p hp => List.all_eq_true.mp pathsSound3_20 p hp) regular_3_20_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_20
      (fun p hp => List.all_eq_true.mp pathsSound3_20 p hp) regular_3_20_7
private theorem count3_21 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[21]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_21
      (fun p hp => List.all_eq_true.mp pathsSound3_21 p hp) regular_3_21_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_21
      (fun p hp => List.all_eq_true.mp pathsSound3_21 p hp) regular_3_21_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_21
      (fun p hp => List.all_eq_true.mp pathsSound3_21 p hp) regular_3_21_7
private theorem count3_22 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[22]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_22
      (fun p hp => List.all_eq_true.mp pathsSound3_22 p hp) regular_3_22_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_22
      (fun p hp => List.all_eq_true.mp pathsSound3_22 p hp) regular_3_22_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_22
      (fun p hp => List.all_eq_true.mp pathsSound3_22 p hp) regular_3_22_7
private theorem count3_23 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[23]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_23
      (fun p hp => List.all_eq_true.mp pathsSound3_23 p hp) regular_3_23_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_23
      (fun p hp => List.all_eq_true.mp pathsSound3_23 p hp) regular_3_23_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_23
      (fun p hp => List.all_eq_true.mp pathsSound3_23 p hp) regular_3_23_7
private theorem count3_24 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[24]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_24
      (fun p hp => List.all_eq_true.mp pathsSound3_24 p hp) regular_3_24_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_24
      (fun p hp => List.all_eq_true.mp pathsSound3_24 p hp) regular_3_24_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_24
      (fun p hp => List.all_eq_true.mp pathsSound3_24 p hp) regular_3_24_7
private theorem count3_25 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[25]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_25
      (fun p hp => List.all_eq_true.mp pathsSound3_25 p hp) regular_3_25_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_25
      (fun p hp => List.all_eq_true.mp pathsSound3_25 p hp) regular_3_25_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_25
      (fun p hp => List.all_eq_true.mp pathsSound3_25 p hp) regular_3_25_7
private theorem count3_26 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[26]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_26
      (fun p hp => List.all_eq_true.mp pathsSound3_26 p hp) regular_3_26_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_26
      (fun p hp => List.all_eq_true.mp pathsSound3_26 p hp) regular_3_26_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_26
      (fun p hp => List.all_eq_true.mp pathsSound3_26 p hp) regular_3_26_7
private theorem count3_27 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[27]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_27
      (fun p hp => List.all_eq_true.mp pathsSound3_27 p hp) regular_3_27_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_27
      (fun p hp => List.all_eq_true.mp pathsSound3_27 p hp) regular_3_27_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_27
      (fun p hp => List.all_eq_true.mp pathsSound3_27 p hp) regular_3_27_7
private theorem count3_28 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[28]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths3_28
      (fun p hp => List.all_eq_true.mp pathsSound3_28 p hp) regular_3_28_5
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths3_28
      (fun p hp => List.all_eq_true.mp pathsSound3_28 p hp) regular_3_28_6
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_28
      (fun p hp => List.all_eq_true.mp pathsSound3_28 p hp) regular_3_28_7
private theorem count3_29 (c : Fin 6 ↪ V)
    (amb : ∀ i r : Fin 6, adj supportBank3[29]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 3, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 7) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K3R29Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact ContactMask.C6K3R29Cap6.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 3) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths3_29
      (fun p hp => List.all_eq_true.mp pathsSound3_29 p hp) regular_3_29_7
theorem count_matching3 (e : Fin 3 → Bool → V)
    (inject : Function.Injective (fun p : Fin 3 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 3)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) : H.edgeFinset.card ≤ 5*Δ-10 := by
  by_cases hi : Δ ≤ 7
  · obtain ⟨s,inj,same⟩ := indexed_prefix (by decide : 0 < 3) e inject
    have sp (j : Nat) (hj : j < 3) : H.Adj (s (2*j)) (s (2*j+1)) := by
      obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
      rw [h1,h2]
      exact edges ⟨j,hj⟩
    have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 6 ∧ x = s j := by
      obtain ⟨i,b,rfl⟩ := h
      have il := i.isLt
      cases b
      · exact ⟨2*i.val, by omega, (same i).1.symm⟩
      · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
    have hm := reps_matching inject edges
    have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
      intro N h
      rw [reps_card inject]
      exact maximum N h
    obtain ⟨j,hj,c,amb,pr,range⟩ := normalized_support3 G H s inj sp sub strong free
    have pairH (q : Fin 3) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
      simpa [pairEnd, Bool.toNat] using pr q
    have cover ⦃x y : V⦄ (hxy : H.Adj x y) : x ∈ Set.range c ∨ y ∈ Set.range c := by
      by_contra! no
      have left := (reps_unmatched_iff e x).2 (fun h => no.1 ((range x).2 (one h)))
      have right := (reps_unmatched_iff e y).2 (fun h => no.2 ((range y).2 (one h)))
      exact unmatched_independent hm hmax left right hxy.ne hxy
    have all : ∀ i : Fin 30,
        (∀ a b : Fin 6, adj supportBank3[i.val]! a.val b.val = true ↔ G.Adj (c a) (c b)) →
        H.edgeFinset.card ≤ 5*Δ-10 := by
      intro i ha
      fin_cases i
      · exact count3_0 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_1 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_2 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_3 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_4 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_5 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_6 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_7 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_8 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_9 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_10 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_11 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_12 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_13 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_14 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_15 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_16 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_17 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_18 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_19 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_20 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_21 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_22 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_23 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_24 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_25 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_26 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_27 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_28 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count3_29 G H sub strong free c ha pairH cover maximum Δ cap lo hi
    exact all ⟨j,hj⟩ amb
  · have h := edge_count_of_maximum G H 3 Δ e sub cap inject edges maximum
    have hc : (3 : ℕ).choose 2 = 3 := by decide +kernel
    rw [hc] at h
    omega

private theorem count4_0 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[0]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R0Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_0
      (fun p hp => List.all_eq_true.mp pathsSound4_0 p hp) regular_4_0_19
private theorem count4_1 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[1]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R1Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_1
      (fun p hp => List.all_eq_true.mp pathsSound4_1 p hp) regular_4_1_19
private theorem count4_2 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[2]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R2Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_2
      (fun p hp => List.all_eq_true.mp pathsSound4_2 p hp) regular_4_2_19
private theorem count4_3 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[3]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_3
      (fun p hp => List.all_eq_true.mp pathsSound4_3 p hp) regular_4_3_19
private theorem count4_4 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[4]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R4Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_4
      (fun p hp => List.all_eq_true.mp pathsSound4_4 p hp) regular_4_4_19
private theorem count4_5 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[5]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_5
      (fun p hp => List.all_eq_true.mp pathsSound4_5 p hp) regular_4_5_19
private theorem count4_6 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[6]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact ContactMask.C6K4R6Cap5.upper G H c amb pairH sub strong maximum cover free cap
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_6
      (fun p hp => List.all_eq_true.mp pathsSound4_6 p hp) regular_4_6_19
private theorem count4_7 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[7]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_7
      (fun p hp => List.all_eq_true.mp pathsSound4_7 p hp) regular_4_7_19
private theorem count4_8 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[8]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_8
      (fun p hp => List.all_eq_true.mp pathsSound4_8 p hp) regular_4_8_19
private theorem count4_9 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[9]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_9
      (fun p hp => List.all_eq_true.mp pathsSound4_9 p hp) regular_4_9_19
private theorem count4_10 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[10]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_10
      (fun p hp => List.all_eq_true.mp pathsSound4_10 p hp) regular_4_10_19
private theorem count4_11 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[11]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_11
      (fun p hp => List.all_eq_true.mp pathsSound4_11 p hp) regular_4_11_19
private theorem count4_12 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[12]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_12
      (fun p hp => List.all_eq_true.mp pathsSound4_12 p hp) regular_4_12_19
private theorem count4_13 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[13]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_13
      (fun p hp => List.all_eq_true.mp pathsSound4_13 p hp) regular_4_13_19
private theorem count4_14 (c : Fin 8 ↪ V)
    (amb : ∀ i r : Fin 8, adj supportBank4[14]! i.val r.val = true ↔ G.Adj (c i) (c r))
    (pairH : ∀ q : Fin 4, H.Adj (c (pairEnd q false)) (c (pairEnd q true)))
    (cover : ∀ ⦃x y⦄, H.Adj x y → x ∈ Set.range c ∨ y ∈ Set.range c)
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) (hi : Δ ≤ 19) : H.edgeFinset.card ≤ 5*Δ-10 := by
  interval_cases Δ
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 5 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_5
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 6 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_6
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 7 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_7
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 8 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_8
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 9 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_9
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 10 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_10
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 11 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_11
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 12 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_12
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 13 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_13
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 14 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_14
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 15 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_15
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 16 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_16
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 17 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_17
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 18 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_18
  · exact graph_admitted_pair_stocks (k := 4) _ c amb (by decide +kernel) (by decide +kernel)
      pairH sub strong maximum free 19 _ cap paths4_14
      (fun p hp => List.all_eq_true.mp pathsSound4_14 p hp) regular_4_14_19
theorem count_matching4 (e : Fin 4 → Bool → V)
    (inject : Function.Injective (fun p : Fin 4 × Bool => e p.1 p.2))
    (edges : ∀ i, H.Adj (e i false) (e i true))
    (maximum : ∀ N : Finset (V × V), IsMatching H.Adj N → N.card ≤ 4)
    (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) : H.edgeFinset.card ≤ 5*Δ-10 := by
  by_cases hi : Δ ≤ 19
  · obtain ⟨s,inj,same⟩ := indexed_prefix (by decide : 0 < 4) e inject
    have sp (j : Nat) (hj : j < 4) : H.Adj (s (2*j)) (s (2*j+1)) := by
      obtain ⟨h1,h2⟩ := same ⟨j,hj⟩
      rw [h1,h2]
      exact edges ⟨j,hj⟩
    have one {x : V} (h : ∃ i b, x = e i b) : ∃ j, j < 8 ∧ x = s j := by
      obtain ⟨i,b,rfl⟩ := h
      have il := i.isLt
      cases b
      · exact ⟨2*i.val, by omega, (same i).1.symm⟩
      · exact ⟨2*i.val+1, by omega, (same i).2.symm⟩
    have hm := reps_matching inject edges
    have hmax : ∀ N, IsMatching H.Adj N → N.card ≤ (reps e).card := by
      intro N h
      rw [reps_card inject]
      exact maximum N h
    obtain ⟨j,hj,c,amb,pr,range⟩ := normalized_support4 G H s inj sp sub strong free
    have pairH (q : Fin 4) : H.Adj (c (pairEnd q false)) (c (pairEnd q true)) := by
      simpa [pairEnd, Bool.toNat] using pr q
    have cover ⦃x y : V⦄ (hxy : H.Adj x y) : x ∈ Set.range c ∨ y ∈ Set.range c := by
      by_contra! no
      have left := (reps_unmatched_iff e x).2 (fun h => no.1 ((range x).2 (one h)))
      have right := (reps_unmatched_iff e y).2 (fun h => no.2 ((range y).2 (one h)))
      exact unmatched_independent hm hmax left right hxy.ne hxy
    have all : ∀ i : Fin 15,
        (∀ a b : Fin 8, adj supportBank4[i.val]! a.val b.val = true ↔ G.Adj (c a) (c b)) →
        H.edgeFinset.card ≤ 5*Δ-10 := by
      intro i ha
      fin_cases i
      · exact count4_0 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_1 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_2 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_3 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_4 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_5 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_6 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_7 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_8 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_9 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_10 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_11 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_12 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_13 G H sub strong free c ha pairH cover maximum Δ cap lo hi
      · exact count4_14 G H sub strong free c ha pairH cover maximum Δ cap lo hi
    exact all ⟨j,hj⟩ amb
  · have h := edge_count_of_maximum G H 4 Δ e sub cap inject edges maximum
    have hc : (4 : ℕ).choose 2 = 6 := by decide +kernel
    rw [hc] at h
    omega

/-- The sharp repaired-range upper bound, for arbitrary ambient and selected graphs. -/
theorem strong_clique_c6_upper (Δ : Nat) (cap : ∀ v, G.degree v ≤ Δ) (lo : 5 ≤ Δ) :
    H.edgeFinset.card ≤ 5*Δ-10 := by
  obtain ⟨k,e,inject,edges,maximum⟩ := exists_maximum_indexed H
  have six : k ≤ 5 := by
    by_contra! high
    obtain ⟨s,inj,same⟩ := indexed_prefix (by omega : 0 < k) e inject
    apply no_six_pairs G H s _ _ sub strong free
    · intro i j hi hj eq
      exact inj i j (by omega) (by omega) eq
    · intro i hi
      have hk : i < k := by omega
      obtain ⟨h0,h1⟩ := same ⟨i,hk⟩
      rw [h0,h1]
      exact edges ⟨i,hk⟩
  have h := edge_count_of_maximum G H k Δ e sub cap inject edges maximum
  interval_cases k
  · have hC : (0 : ℕ).choose 2 = 0 := by decide +kernel
    rw [hC] at h
    omega
  · have hC : (1 : ℕ).choose 2 = 0 := by decide +kernel
    rw [hC] at h
    omega
  · have hC : (2 : ℕ).choose 2 = 1 := by decide +kernel
    rw [hC] at h
    omega
  · exact count_matching3 G H sub strong free e inject edges maximum Δ cap lo
  · exact count_matching4 G H sub strong free e inject edges maximum Δ cap lo
  · exact card_edges_le_of_matching_five G H sub strong free e inject edges Δ (by omega) cap
end
end C6Skeleton
