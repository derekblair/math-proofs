module

public import K4D9U6.W
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
K4D9U6.Count — soundness item S7 (R4, R5, W-supply; LEAN_PLAN rev 16; K4D9U6 copy by nu3/mknu.py; native, Neon review pending). Mathlib.
* `deg_ok`: |lam a| + deg_C[Q](a) ≤ 9 (R4 degree), and `cnt_cap`: #{a : u ∈ lam a} ≤ cap_u (R4 cap).
* `nW_le`: m_u − #{a : u ∈ lam a} ≤ |N^C(uu u) ∩ W|.
* `r5`: for W0 ⊆ N^C(uu u) ∩ W, |W0| · min_{S ∈ adm} |S| ≤ Σ_b (9 − |lam b| − deg_C[Q] b) (R5, per u).
-/

@[expose] public section
namespace K4D9U6
open SimpleGraph K4D9C6 K4D10M Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G C : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] {uu e : Nat → V} {q : Nat}
  {cq F : List (Nat × Nat)} {m : List Nat}

theorem len_le_card {α : Type} (l : List α) (f : α → V) (S : Finset V) (hnd : l.Nodup) (hS : ∀ x ∈ l, f x ∈ S)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : l.length ≤ S.card := by
  have h1 : (l.map f).toFinset ⊆ S := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz; exact hS x hx
  have h2 := card_le_card h1
  rw [List.toFinset_card_of_nodup (List.Nodup.map_on hinj hnd), List.length_map] at h2
  exact h2

def degQb (q : Nat) (cq : List (Nat × Nat)) (b : Nat) : Nat := ((List.range q).filter fun c => adjQ cq b c).length

theorem getL_degQ (b : Nat) (hb : b < q) : getL (mkCtx q cq F m).degQ b = degQb q cq b := by
  simp only [getL, mkCtx]; rw [getD_map_range _ _ _ _ hb]; rfl

theorem UQ_disj (H : Hyp G C uu e q cq F m) : Disjoint (Uset uu) (Qset e q) := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  obtain ⟨w, hw, rfl⟩ := mem_Uset.1 hz
  simp only [Qset, mem_image, mem_range] at hz'
  obtain ⟨a, ha, he⟩ := hz'
  exact H.ue w hw a ha he.symm

theorem popc_lam_le (H : Hyp G C uu e q cq F m) (a : Nat) :
    popc 6 (lamN G uu e a) ≤ (G.neighborFinset (e a) ∩ Uset uu).card := by
  rw [popc_eq]
  apply len_le_card _ uu _ (List.Nodup.filter _ List.nodup_range)
  · intro x hx
    simp only [List.mem_filter, List.mem_range] at hx
    obtain ⟨hx4, hadj⟩ := (mem_lamN a x).1 hx.2
    exact mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 hadj, mem_Uset.2 ⟨x, hx4, rfl⟩⟩
  · intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range] at hx hy
    exact H.uinj x hx.1 y hy.1 hxy

theorem degQb_le (H : Hyp G C uu e q cq F m) (a : Nat) (ha : a < q) :
    degQb q cq a ≤ (G.neighborFinset (e a) ∩ Qset e q).card := by
  unfold degQb
  apply len_le_card _ e _ (List.Nodup.filter _ List.nodup_range)
  · intro b hb
    simp only [List.mem_filter, List.mem_range] at hb
    have := H.sc.1 ((H.cQ a ha b hb.1).2 hb.2)
    exact mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 this, mem_image.2 ⟨b, mem_range.2 hb.1, rfl⟩⟩
  · intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range] at hx hy
    exact H.einj x hx.1 y hy.1 hxy

/-- the three parts of N(e a): in U, in Q, elsewhere -/
theorem nbr_split (H : Hyp G C uu e q cq F m) (a : Nat) (ha : a < q) :
    (G.neighborFinset (e a) \ (Uset uu ∪ Qset e q)).card + popc 6 (lamN G uu e a) + degQb q cq a ≤ 9 := by
  have h1 := card_sdiff_add_card_inter (G.neighborFinset (e a)) (Uset uu ∪ Qset e q)
  have h2 : G.neighborFinset (e a) ∩ (Uset uu ∪ Qset e q) =
      (G.neighborFinset (e a) ∩ Uset uu) ∪ (G.neighborFinset (e a) ∩ Qset e q) := inter_union_distrib_left _ _ _
  have h3 : Disjoint (G.neighborFinset (e a) ∩ Uset uu) (G.neighborFinset (e a) ∩ Qset e q) :=
    Disjoint.mono inter_subset_right inter_subset_right (UQ_disj H)
  have h4 := card_union_of_disjoint h3
  have h5 := H.deg (e a)
  rw [← card_neighborFinset_eq_degree] at h5
  have h6 := popc_lam_le H a
  have h7 := degQb_le H a ha
  rw [h2, h4] at h1
  omega

theorem deg_ok (H : Hyp G C uu e q cq F m) (a : Nat) (ha : a < q) :
    popc 6 (lamN G uu e a) + getL (mkCtx q cq F m).degQ a ≤ 9 := by
  rw [getL_degQ a ha]; have := nbr_split H a ha; omega

theorem cnt_eq (asg : List (Nat × Nat)) (hlk : ∀ a < q, lookup asg a = lamN G uu e a) (u : Nat) :
    ((List.range q).filter fun a => mem (lookup asg a) u) = ((List.range q).filter fun a => mem (lamN G uu e a) u) := by
  apply List.filter_congr
  intro a ha; rw [hlk a (List.mem_range.1 ha)]

theorem cnt_cap (H : Hyp G C uu e q cq F m) (u : Nat) (hu : u < 6) :
    ((List.range q).filter fun a => mem (lamN G uu e a) u).length ≤ capU F u := by
  refine Nat.le_trans ?_ (NO_cap H.toU u hu)
  apply len_le_card _ e _ (List.Nodup.filter _ List.nodup_range)
  · intro a ha
    simp only [List.mem_filter, List.mem_range] at ha
    obtain ⟨_, hadj⟩ := (mem_lamN a u).1 ha.2
    simp only [NO, mem_sdiff, mem_neighborFinset]
    refine ⟨hadj.symm, fun hU => ?_⟩
    obtain ⟨w, hw, hwe⟩ := mem_Uset.1 hU
    exact H.ue w hw a ha.1 hwe
  · intro x hx y hy hxy
    simp only [List.mem_filter, List.mem_range] at hx hy
    exact H.einj x hx.1 y hy.1 hxy

theorem nW_le (H : Hyp G C uu e q cq F m) (u : Nat) (hu : u < 6) :
    m.getD u 0 - ((List.range q).filter fun a => mem (lamN G uu e a) u).length ≤ (NWC C uu e q u).card := by
  have h1 := card_sdiff_add_card_inter (C.neighborFinset (uu u) \ Uset uu) (Qset e q)
  have h2 := H.nbig u hu
  have h3 : ((C.neighborFinset (uu u) \ Uset uu) ∩ Qset e q).card ≤
      ((List.range q).filter fun a => mem (lamN G uu e a) u).length := by
    have hsub : (C.neighborFinset (uu u) \ Uset uu) ∩ Qset e q ⊆
        (((List.range q).filter fun a => mem (lamN G uu e a) u).map e).toFinset := by
      intro z hz
      simp only [mem_inter, mem_sdiff, mem_neighborFinset, Qset, mem_image, mem_range] at hz
      obtain ⟨⟨hC, _⟩, a, ha, rfl⟩ := hz
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨a, ⟨ha, (mem_lamN a u).2 ⟨hu, (H.sc.1 hC).symm⟩⟩, rfl⟩
    exact Nat.le_trans (card_le_card hsub) (List.toFinset_card_le _ |>.trans (by simp))
  unfold NWC
  omega

theorem popc_sum (S : Nat) : ∀ n, popc n S = ∑ a ∈ Finset.range n, if mem S a = true then 1 else 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [popc, ih, Finset.sum_range_succ]

theorem foldl_sum (f : Nat → Nat) : ∀ n init, (List.range n).foldl (fun s b => s + f b) init = init + ∑ b ∈ Finset.range n, f b := by
  intro n
  induction n with
  | zero => intro init; simp
  | succ n ih =>
    intro init
    rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]; omega

theorem foldl_min_le : ∀ (xs : List Nat) (x : Nat), xs.foldl min x ≤ x ∧ ∀ y ∈ xs, xs.foldl min x ≤ y := by
  intro xs
  induction xs with
  | nil => intro x; simp
  | cons z zs ih =>
    intro x
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (min x z)
    refine ⟨Nat.le_trans h1 (Nat.min_le_left _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Nat.le_trans h1 (Nat.min_le_right _ _)
    · exact h2 y hy

theorem minL_le {l : List Nat} {y : Nat} (h : y ∈ l) : minL l ≤ y := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    obtain ⟨h1, h2⟩ := foldl_min_le xs x
    rcases List.mem_cons.1 h with rfl | hy
    · exact h1
    · exact h2 y hy

/-- R5 (per u) -/
theorem r5 (H : Hyp G C uu e q cq F m) (v0 : V) (asg : List (Nat × Nat)) (hlk : ∀ a < q, lookup asg a = lamN G uu e a)
    (u : Nat) (hu : u < 6) (W0 : Finset V) (hW : W0 ⊆ NWC C uu e q u) :
    W0.card * minL (((mkCtx q cq F m).adm asg u).map (popc q)) ≤
      ∑ b ∈ Finset.range q, (9 - popc 6 (lamN G uu e b) - degQb q cq b) := by
  have step1 : ∀ t ∈ W0, minL (((mkCtx q cq F m).adm asg u).map (popc q)) ≤
      ∑ a ∈ Finset.range q, if G.Adj t (e a) then 1 else 0 := by
    intro t ht
    obtain ⟨T, hT, hsub⟩ := adm_sub H v0 asg hlk hu (hW ht)
    have h1 := minL_le (List.mem_map_of_mem (f := popc q) hT)
    have h2 := popc_mono hsub q
    have h4 := popc_sum (St G e q t) q
    have h3 : (∑ a ∈ Finset.range q, if mem (St G e q t) a = true then 1 else 0) =
        ∑ a ∈ Finset.range q, if G.Adj t (e a) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have := mem_St (G := G) (e := e) (q := q) t a
      by_cases hadj : G.Adj t (e a)
      · rw [if_pos (this.2 ⟨mem_range.1 ha, hadj⟩), if_pos hadj]
      · rw [if_neg (fun h => hadj (this.1 h).2), if_neg hadj]
    omega
  have step2 : W0.card * minL (((mkCtx q cq F m).adm asg u).map (popc q)) ≤
      ∑ t ∈ W0, ∑ a ∈ Finset.range q, if G.Adj t (e a) then 1 else 0 := by
    have := Finset.sum_le_sum step1
    rw [Finset.sum_const, smul_eq_mul] at this; exact this
  rw [Finset.sum_comm] at step2
  refine Nat.le_trans step2 (Finset.sum_le_sum ?_)
  intro a ha
  have ha' := mem_range.1 ha
  rw [← Finset.card_filter]
  have hsub : W0.filter (fun t => G.Adj t (e a)) ⊆ G.neighborFinset (e a) \ (Uset uu ∪ Qset e q) := by
    intro t ht
    simp only [mem_filter] at ht
    have htN := hW ht.1
    simp only [mem_sdiff, mem_union, mem_neighborFinset, not_or]
    refine ⟨ht.2.symm, ?_, ?_⟩
    · intro hU; obtain ⟨w, hw, rfl⟩ := mem_Uset.1 hU; exact notU_of_NWC htN w hw rfl
    · intro hQ
      simp only [Qset, mem_image, mem_range] at hQ
      obtain ⟨b, hb, rfl⟩ := hQ
      exact notQ_of_NWC htN b hb rfl
  have := card_le_card hsub
  have := nbr_split H a ha'
  omega

end K4D9U6
end
