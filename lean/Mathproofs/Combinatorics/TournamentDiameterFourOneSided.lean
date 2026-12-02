import Mathproofs.Combinatorics.TournamentDiameterFourDriver

/-! Sharp actual one-sided fully crossed median-order base. -/
namespace Sumner.DiameterFour

open scoped BigOperators
open Sumner.MedianOrders
open Sumner.SignedWing (Frame exists_frame)

variable {V : Type*} [DecidableEq V]
variable (A : V → V → Prop) [DecidableRel A]

/-- Allocating from largest rank to smallest: rank i may have a deficit
    of i relative to total demand, since i positive jobs remain after it. -/
theorem allocate_rank_deficit (n : ℕ) (d : Fin n → ℕ) (P : Fin n → Finset V)
    (pos : ∀ i, 0 < d i)
    (room : ∀ i, (∑ j : Fin n, d j) ≤ (P i).card+i.val) :
    ∃ g : Fin n → Finset V, (∀ i, g i ⊆ P i ∧ (g i).card = d i) ∧
      Pairwise (fun i j => Disjoint (g i) (g j)) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    let j := Fin.last n
    let tot := ∑ i : Fin n, d i.castSucc
    have split : (∑ i : Fin (n+1), d i) = tot+d j := Fin.sum_univ_castSucc d
    have totLower : n ≤ tot := by
      calc
        _ = ∑ _ : Fin n, (1:ℕ) := by simp
        _ ≤ tot := by
          apply Finset.sum_le_sum
          intro i _
          exact pos i.castSucc
    have need : d j ≤ (P j).card := by
      have h := room j
      rw [split] at h
      change tot + d j ≤ (P j).card + n at h
      omega
    obtain ⟨S,hS,cS⟩ := Finset.exists_subset_card_eq need
    have room' (i : Fin n) : tot ≤ (P i.castSucc \ S).card+i.val := by
      have h := room i.castSucc
      rw [split,Fin.val_castSucc] at h
      have loss : (P i.castSucc).card ≤ (P i.castSucc \ S).card+S.card :=
        Finset.card_le_card_sdiff_add_card
      omega
    obtain ⟨R,hR,dR⟩ := ih (fun i => d i.castSucc) (fun i => P i.castSucc \ S)
      (fun i => pos i.castSucc) room'
    let g : Fin (n+1) → Finset V := Fin.lastCases S R
    have gz : g (Fin.last n) = S := by simp [g]
    have gs (i : Fin n) : g i.castSucc = R i := by simp [g]
    have dis (i : Fin n) : Disjoint S (R i) := by
      refine Finset.disjoint_left.mpr ?_
      intro z hz hw
      exact (Finset.mem_sdiff.mp ((hR i).1 hw)).2 hz
    refine ⟨g,?_,?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [gz]
        exact ⟨hS,cS⟩
      · rw [gs]
        exact ⟨(fun z hz => (Finset.mem_sdiff.mp ((hR i).1 hz)).1),(hR i).2⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · intro hn; exact (hn rfl).elim
        · intro _
          simpa only [gz,gs] using dis k
      · intro k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · intro _
          simpa only [gz,gs] using (dis i).symm
        · intro hn
          simpa only [gs] using dR (fun e => hn (congrArg Fin.castSucc e))

/-- Integer rank bound for selecting one distinct representative from
    each pool of at least rank+1 seats. Reverse the rank-driven allocator. -/
theorem choose_ranked_representatives (n : ℕ) (P : Fin n → Finset V)
    (room : ∀ i, i.val+1 ≤ (P i).card) :
    ∃ f : Fin n ↪ V, ∀ i, f i ∈ P i := by
  classical
  have rooms (i : Fin n) : (∑ _j : Fin n, (1:ℕ)) ≤ (P i.rev).card+i.val := by
    have hi := room i.rev
    rw [Fin.val_rev] at hi
    have ilt := i.isLt
    simp
    omega
  obtain ⟨g,hg,hd⟩ := allocate_rank_deficit n (fun _ => 1) (fun i => P i.rev)
    (fun _ => by decide) rooms
  have existsV (i : Fin n) : ∃ z, z ∈ g i.rev :=
    Finset.card_pos.mp (by rw [(hg i.rev).2]; decide)
  let v (i : Fin n) := Classical.choose (existsV i)
  have vm (i : Fin n) : v i ∈ g i.rev := Classical.choose_spec (existsV i)
  have vi : Function.Injective v := by
    intro i j h
    by_contra ne
    have nr : i.rev ≠ j.rev := fun e => ne (by simpa only [Fin.rev_rev] using congrArg Fin.rev e)
    exact Finset.disjoint_left.mp (hd nr) (vm i) (h.symm ▸ vm j)
  refine ⟨⟨v,vi⟩,?_⟩
  intro i
  have hh := (hg i.rev).1 (vm i)
  simpa only [Fin.rev_rev] using hh

private theorem list_out_card (c : V) (l : List V) (nd : l.Nodup) :
    (outPool A l.toFinset c).card = fromCount A c l := by
  rw [outPool,List.filter_toFinset]
  exact List.toFinset_card_of_nodup (List.Nodup.filter (fun z => decide (A c z)) nd)

/-- The center and r-th distinct successor can be chosen with that
    successor at a middle offset at most 2r+1. It is stated using
    actual list decompositions instead of relying on sorted offsets. -/
theorem middle_successor_deadlines (T : Tournament A) {L R b : ℕ}
    (F : Frame A (2*b) L R) (hb : 0 < b) :
    ∃ c : V, ∃ r : Fin b ↪ V,
      c ∈ F.middle ∧ (∀ i, r i ∈ F.middle ∧ A c (r i)) ∧
      (∀ i, ∃ p q : List V, F.middle = p ++ r i :: q ∧ p.length ≤ 2*i.val+1) := by
  have nonempty : F.middle ≠ [] := by
    intro he
    have h := F.mLength
    simp [he] at h
    omega
  cases hSplit : F.middle with
  | nil => exact (nonempty hSplit).elim
  | cons c rest =>
    have len : rest.length+1 = 2*b := by
      have h := F.mLength
      rwa [hSplit,List.length_cons] at h
    have midd : (c :: rest).Nodup := hSplit ▸ F.simple.of_append_right.of_append_left
    let P (i : Fin b) := outPool A (rest.take (2*i.val+1)).toFinset c
    have rooms (i : Fin b) : i.val+1 ≤ (P i).card := by
      let p := rest.take (2*i.val+1)
      let q := rest.drop (2*i.val+1)
      have hpq : p ++ q = rest := List.take_append_drop _ _
      have hcP : c ∉ p := by
        intro hz
        apply midd.notMem
        rw [← hpq]
        exact List.mem_append.mpr (Or.inl hz)
      have pN : p.Nodup := by
        have hh := midd.of_cons
        rw [← hpq] at hh
        exact hh.of_append_left
      have pLen : p.length = 2*i.val+1 := by
        have ilt := i.isLt
        change (rest.take (2*i.val+1)).length = _
        rw [List.length_take,min_eq_left (by omega)]
      have sm : F.middle = (c::p) ++ q := by
        rw [hSplit,List.cons_append,hpq]
      have mo : MaxForward A (F.left ++ ((c::p) ++ (q ++ F.right))) := by
        simpa only [sm,List.append_assoc] using F.optimal
      have mf := maxForward_interval A F.left (c::p) (q++F.right) mo
      have count := maxForward_first A T c p hcP mf
      rw [pLen,← list_out_card A c p pN] at count
      change 2*i.val+1 ≤ 2*(P i).card at count
      omega
    obtain ⟨r,hr⟩ := choose_ranked_representatives b P rooms
    have mr (i : Fin b) :
        r i ∈ rest.take (2*i.val+1) ∧ A c (r i) := by
      have h := Finset.mem_filter.mp (hr i)
      exact ⟨List.mem_toFinset.mp h.1,h.2⟩
    refine ⟨c,r,by simp [hSplit],?_,?_⟩
    · intro i
      have hm := (mr i).1
      refine ⟨?_,(mr i).2⟩
      rw [hSplit,List.mem_cons]
      apply Or.inr
      rw [← List.take_append_drop (2*i.val+1) rest]
      exact List.mem_append.mpr (Or.inl hm)
    · intro i
      obtain ⟨p,q,hp⟩ := List.mem_iff_append.mp (mr i).1
      have hpq := List.take_append_drop (2*i.val+1) rest
      rw [hp] at hpq
      refine ⟨c::p,q ++ rest.drop (2*i.val+1),?_,?_⟩
      · calc
          F.middle = c::rest := hSplit
          _ = c::((p ++ r i :: q) ++ rest.drop (2*i.val+1)) :=
            congrArg (List.cons c) hpq.symm
          _ = _ := by simp only [List.cons_append,List.append_assoc]
      · have lenP : (rest.take (2*i.val+1)).length ≤ 2*i.val+1 := by
          rw [List.length_take]
          exact min_le_left _ _
        rw [hp,List.length_append,List.length_cons] at lenP
        simp only [List.length_cons]
        omega

/-- One-sided all-sink base at exact sharp size. The center and every
    sink are chosen from a real window; each incoming leaf is placed
    in the actual exterior left wing. -/
theorem sink_only_host_embedding (T : Tournament A) (host : Finset V)
    (b : ℕ) (x : Fin b → ℕ) (y : Fin 0 → ℕ)
    (hb : 0 < b) (xp : ∀ i, 0 < x i)
    (size : host.card = hostOrder (∑ i : Fin b, x i) 0 0 b) :
    CrossedHostCopy A host x y := by
  classical
  let I := ∑ i : Fin b, x i
  have frameSize : host.card = 2*I+2*b+0 := by
    rw [size]
    simp only [hostOrder,half,arms,zero_add,add_zero]
    dsimp [I]
    omega
  obtain ⟨F,perm⟩ := exists_frame A host (2*b) (2*I) 0 frameSize
  obtain ⟨c,r,hc,hr,hdeadline⟩ := middle_successor_deadlines A T F hb
  have mHost (z : V) (hz : z ∈ F.middle) : z ∈ host :=
    Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_append.mpr
      (Or.inr (List.mem_append.mpr (Or.inl hz)))))
  have lHost (z : V) (hz : z ∈ F.left) : z ∈ host :=
    Finset.mem_toList.mp (perm.mem_iff.mp (List.mem_append.mpr (Or.inl hz)))
  have leftMid (z : V) (hz : z ∈ F.left) : z ∉ F.middle := by
    intro hm
    exact F.simple.disjoint hz (List.mem_append.mpr (Or.inl hm))
  let P (i : Fin b) := inPool A F.left.toFinset (r i)
  have room (i : Fin b) : (∑ j : Fin b, x j) ≤ (P i).card+i.val := by
    obtain ⟨p,q,hSplit,hLen⟩ := hdeadline i
    have hopt : MaxForward A ([] ++ (((F.left ++ p) ++ [r i]) ++ (q ++ F.right))) := by
      simpa only [hSplit,List.nil_append,List.cons_append,List.append_assoc,
        List.singleton_append] using F.optimal
    have hsimple : ((F.left ++ p) ++ r i :: (q ++ F.right)).Nodup := by
      simpa only [hSplit,List.cons_append,List.append_assoc] using F.simple
    have hNot : r i ∉ F.left ++ p := by
      intro h
      exact (List.nodup_middle.mp hsimple).notMem
        (List.mem_append.mpr (Or.inl h))
    have hFeedback := left_exterior_finset_feedback A T [] F.left p (q ++ F.right)
      (r i) hopt hNot F.simple.of_append_left
    rw [F.lLength] at hFeedback
    change (↑(2*I) : ℤ) - (2*(toCount A (r i) p : ℤ)-(p.length : ℤ)) ≤
      2*((P i).card : ℤ) at hFeedback
    have hd : toCount A (r i) p ≤ p.length := List.length_filter_le _ _
    change I ≤ (P i).card+i.val
    omega
  obtain ⟨leaves,hLeaves,leafDis⟩ := allocate_rank_deficit b x P xp room
  let Q := host.erase c
  have rootQ (i : Fin b) : r i ∈ Q := by
    refine Finset.mem_erase.mpr ⟨?_,mHost _ (hr i).1⟩
    intro he
    exact T.irrefl c (he ▸ (hr i).2)
  have leafInfo (i : Fin b) (z : V) (hz : z ∈ leaves i) :
      z ∈ F.left ∧ A z (r i) := by
    have h := Finset.mem_filter.mp ((hLeaves i).1 hz)
    exact ⟨List.mem_toFinset.mp h.1,h.2⟩
  have leavesQ (i : Fin b) : leaves i ⊆ Q := by
    intro z hz
    have h := (leafInfo i z hz).1
    refine Finset.mem_erase.mpr ⟨?_,lHost z h⟩
    intro he
    exact leftMid z h (he.symm ▸ hc)
  have rootFree (i j : Fin b) : r i ∉ leaves j := by
    intro h
    exact leftMid _ (leafInfo j _ h).1 (hr i).1
  have usedDis : Pairwise (fun i j => Disjoint (insert (r i) (leaves i))
      (insert (r j) (leaves j))) := by
    intro i j hn
    refine Finset.disjoint_left.mpr ?_
    intro z h₁ h₂
    rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
      rcases Finset.mem_insert.mp h₂ with h₂ | h₂
    · exact hn (r.injective (h₁.symm.trans h₂))
    · exact rootFree i j (h₁ ▸ h₂)
    · exact rootFree j i (h₂ ▸ h₁)
    · exact Finset.disjoint_left.mp (leafDis hn) h₁ h₂
  let Fs : IndexedForest A true (∅ : Finset V) y :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
  let Fq : IndexedForest A false Q x :=
    ⟨r,leaves,rootQ,leavesQ,(fun i => rootFree i i),(fun i => (hLeaves i).2),
      (fun i z hz => (leafInfo i z hz).2),usedDis⟩
  obtain ⟨W⟩ := attach_forests_by_occupied_regions A host ∅ Q x y c (mHost c hc)
    Fs Fq (by simp) (fun _ h => (Finset.mem_erase.mp h).2)
    (fun i => Fin.elim0 i) (fun i => (hr i).2)
    (by simp) (by simp [Q]) (by simp)
  exact W.toEmbedding

/-- The corresponding source-only base is the same actual construction
    transported along the verified arc reversal. -/
theorem source_only_host_embedding (T : Tournament A) (host : Finset V)
    (a : ℕ) (x : Fin 0 → ℕ) (y : Fin a → ℕ)
    (ha : 0 < a) (yp : ∀ i, 0 < y i)
    (size : host.card = hostOrder 0 (∑ i : Fin a, y i) a 0) :
    CrossedHostCopy A host x y := by
  let B := oppositeArc A
  letI : DecidableRel B := oppositeArc_decidable A
  have TB : Tournament B := oppositeTournament T
  have hre : host.card = hostOrder (∑ i : Fin a, y i) 0 0 a := by
    simpa [hostOrder,half,arms] using size
  exact embedding_of_opposite A host x y
    (sink_only_host_embedding B TB host a y x ha yp hre)

#print axioms Sumner.DiameterFour.allocate_rank_deficit
#print axioms Sumner.DiameterFour.choose_ranked_representatives
#print axioms Sumner.DiameterFour.middle_successor_deadlines
#print axioms Sumner.DiameterFour.sink_only_host_embedding
#print axioms Sumner.DiameterFour.source_only_host_embedding

end Sumner.DiameterFour
