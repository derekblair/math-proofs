import MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric.State

/-!
# Excluding a set of neighbours with one path

After checking a simple prefix starting at `u`, every neighbour of its last vertex
outside the prefix completes a simple path. At prefix lengths 2, 6 and 14 an edge
back to `u` would close a dyadic cycle. The checker returns a mask of these endpoints.
Invalid prefixes contribute the empty mask. Packed data need no well-formedness
assumptions, since only the paths actually read by the checker are used.
-/

namespace MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric

open SimpleGraph Completion

/-- Read `k` six-bit labels, least significant first. `seen` includes the current vertex. -/
noncomputable def endpoints (n P k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
    (fun cur seen _ => Nat.land (row n P cur) (Nat.xor (fullM n) seen))
    (fun _ next cur seen bits =>
      let x := Nat.land bits 63
      cond (Nat.blt x n && pb n P cur x && !(tb seen x))
        (next x (Nat.lor seen (Nat.shiftLeft 1 x)) (Nat.shiftRight bits 6)) 0) k

/-- Union of the masks for a block of fixed-length prefixes. -/
noncomputable def block (n P u k count : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ next bits => Nat.lor (endpoints n P k u (Nat.shiftLeft 1 u) bits)
      (next (Nat.shiftRight bits (Nat.mul k 6)))) count

/-- The low six bits give the number of prefixes in the block. -/
noncomputable def packed (n P u k bits : ℕ) : ℕ :=
  block n P u k (Nat.land bits 63) (Nat.shiftRight bits 6)

noncomputable def finish (n P A S u x y a b c : ℕ) : Bool :=
  (Nat.blt u n && Nat.blt x n && pb n P u x) &&
    Nat.beq (Nat.land (poss n P A S u) (Nat.xor (fullM n)
      (Nat.lor (listMask [x,y]) (Nat.lor (packed n P u 2 a)
        (Nat.lor (packed n P u 6 b) (packed n P u 14 c)))))) 0

variable {n P Q A S D k count : ℕ} {G : SimpleGraph (Fin n)}

/-- The extra mask `Q` permits the closing edge to be added after reading the prefix. -/
private theorem endpoints_spec {v : Fin n}
    (sub : ∀ i j : Fin n, pb n P i j = true → pb n Q i j = true)
    {cur seen bits : ℕ} (hc : cur < n)
    (h : tb (endpoints n P k cur seen bits) v = true) :
    tb seen v = false ∧ ∃ l : List ℕ, l.length = k ∧ l.Nodup ∧ v.val ∉ l ∧
      (∀ i ∈ l, i < n ∧ tb seen i = false) ∧ pathEdgesB n Q v cur l = true := by
  induction k generalizing cur seen bits with
  | zero =>
    change tb (Nat.land (row n P cur) (Nat.xor (fullM n) seen)) v = true at h
    rw [tb_land, tb_row P cur v.isLt, tb_xor, tb_fullM, decide_eq_true v.isLt,
      Bool.and_eq_true] at h
    exact ⟨by simpa using h.2, [], rfl, List.nodup_nil, by simp, by simp, sub ⟨cur,hc⟩ v h.1⟩
  | succ k ih =>
    let x := Nat.land bits 63
    change tb (cond (Nat.blt x n && pb n P cur x && !(tb seen x))
      (endpoints n P k x (Nat.lor seen (Nat.shiftLeft 1 x)) (Nat.shiftRight bits 6)) 0) v = true at h
    cases he : (Nat.blt x n && pb n P cur x && !(tb seen x)) with
    | false => simp [he, tb_zero] at h
    | true =>
      rw [he, Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at he
      obtain ⟨⟨hx, hp⟩, hs⟩ := he
      obtain ⟨hv,l,hl,hnd,hvl,hm,hp'⟩ := ih hx h
      simp only [tb_lor, tb_one_shiftLeft, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at hv hm
      refine ⟨hv.1, x :: l, by simp [hl], List.nodup_cons.mpr ⟨?_,hnd⟩,
        ?_, List.forall_mem_cons.mpr ⟨⟨hx,hs⟩, fun i hi => ⟨(hm i hi).1,(hm i hi).2.1⟩⟩, ?_⟩
      · exact fun hx' => (hm x hx').2.2 rfl
      · exact fun h' => (List.mem_cons.mp h').elim (Ne.symm hv.2) hvl
      · exact (Bool.and_eq_true _ _).mpr ⟨sub ⟨cur,hc⟩ ⟨x,hx⟩ hp,hp'⟩

private theorem block_spec {u v : Fin n} {bits : ℕ}
    (h : tb (block n P u k count bits) v = true) :
    ∃ b, tb (endpoints n P k u (Nat.shiftLeft 1 u) b) v = true := by
  induction count generalizing bits with
  | zero => exact absurd h (by change tb 0 v ≠ true; simp [tb_zero])
  | succ m ih =>
    change tb (Nat.lor (endpoints n P k u (Nat.shiftLeft 1 u) bits)
      (block n P u k m (Nat.shiftRight bits (Nat.mul k 6)))) v = true at h
    rw [tb_lor, Bool.or_eq_true] at h
    exact h.elim (fun hp => ⟨bits,hp⟩) ih

/-- If a closing edge is present, a successful prefix yields its exact cycle length. -/
theorem packed_cycle (hI : Inv G P A S) {u v : Fin n} {bits : ℕ} (hk : 1 ≤ k)
    (h : tb (packed n P u k bits) v = true) (huv : G.Adj u v) :
    HasCycleOfLength G (k + 2) := by
  let Q := addPair n P v u
  have sub (i j : Fin n) (hp : pb n P i j = true) : pb n Q i j = true := by
    unfold Q
    rw [pb_addPair P v.isLt u.isLt i.isLt j.isLt, hp]
    rfl
  obtain ⟨_,hb⟩ := block_spec (u := u) (v := v) h
  obtain ⟨_,l,hl,hnd,hv,hm,hp⟩ := endpoints_spec (v := v) sub u.isLt hb
  have hu : u.val ∉ l := by
    intro h'
    have := (hm _ h').2
    rw [tb_one_shiftLeft] at this; simp at this
  have hnd' : (v.val :: u.val :: l).Nodup :=
    List.nodup_cons.mpr ⟨fun h' => (List.mem_cons.mp h').elim
      (fun e => huv.ne (Fin.ext e.symm)) hv, List.nodup_cons.mpr ⟨hu,hnd⟩⟩
  have hedge : pb n Q v u = true := by
    unfold Q
    rw [pb_addPair P v.isLt u.isLt v.isLt u.isLt]
    simp
  have hc := hasCycleOfLength_of_cycleEdgesB (hI.addPair_pos huv.symm)
    (l := v.val :: u.val :: l) (by simp; omega)
    (List.forall_mem_cons.mpr ⟨v.isLt, List.forall_mem_cons.mpr
      ⟨u.isLt, fun i hi => (hm i hi).1⟩⟩) hnd' ((Bool.and_eq_true _ _).mpr ⟨hedge,hp⟩)
  simp only [List.length_cons, hl] at hc
  exact hc

theorem packed_excludes [DecidableRel G.Adj] (hG : Candidate D G) (hI : Inv G P A S)
    {u v : Fin n} {bits : ℕ} (hk : k = 2 ∨ k = 6 ∨ k = 14)
    (h : tb (packed n P u k bits) v = true) : ¬G.Adj u v := by
  intro huv
  have hc := packed_cycle (u := u) (v := v) (k := k) hI (by omega) h huv
  apply hG.avoids
  rcases hk with rfl | rfl | rfl
  · exact ⟨2,hc⟩
  · exact ⟨3,hc⟩
  · exact ⟨4,hc⟩

theorem finish_sound [DecidableRel G.Adj] (hG : Candidate D G) (hI : Inv G P A S)
    {u x y a b c : ℕ} (h : finish n P A S u x y a b c = true) : False := by
  simp only [finish, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hu,hx⟩,hw⟩,hz⟩ := h
  let w : Fin n := ⟨u,hu⟩
  have hsub : G.neighborFinset w ⊆ finsetOf n [x,y] := by
    intro v hv
    have he := (G.mem_neighborFinset _ _).mp hv
    have hp := poss_sound hI he
    have h0 := congrArg (fun m => tb m v) hz
    simp only [tb_zero, tb_land, tb_xor, tb_fullM, tb_lor, decide_eq_true v.isLt,
      show tb (poss n P A S u) v = true from hp] at h0
    have h1 : tb (listMask [x,y]) v = true ∨ tb (packed n P u 2 a) v = true ∨
        tb (packed n P u 6 b) v = true ∨ tb (packed n P u 14 c) v = true := by
      simpa only [Bool.true_and, Bool.true_bne, Bool.not_eq_false', Bool.or_eq_true] using h0
    simp only [finsetOf, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h1 with h' | h' | h' | h'
    · exact (tb_listMask _ _).mp h'
    · exact absurd he (packed_excludes (u := w) (v := v) hG hI (by decide) h')
    · exact absurd he (packed_excludes (u := w) (v := v) hG hI (by decide) h')
    · exact absurd he (packed_excludes (u := w) (v := v) hG hI (by decide) h')
  have hcard := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree] at hcard
  exact Nat.not_lt_of_le ((hG.lower w ⟨x,hx⟩ (hI.pos _ _ hw)).trans
    (hcard.trans (card_finsetOf_le n [x,y]))) (by simp)

end MathProofs.ErdosGyarfas.DiameterFour.DucoffeDumitru.Symmetric
