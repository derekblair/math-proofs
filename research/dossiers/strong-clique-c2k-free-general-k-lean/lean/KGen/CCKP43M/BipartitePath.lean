module

public import KGen.CCKP43M.Defs_B

/-
  `CCKP43/BipartitePath.lean`: Rédei's Hamiltonian path theorem for semicomplete relations
  (`insertChain_spec`, `redei_hamiltonian_path`), alternating path construction (`altList`),
  and CCKP Lemma 2.1 Part 1 closed with `x` (`bipartite_matching_cycle`).
-/

namespace KGen.CCKP43M

open scoped Classical
open SimpleGraph

@[expose] public section

/-! ### 1. Rédei's Theorem for Semicomplete Relations (Theorem 2.1) -/

/-- Insert `a` into an `R`-chain `L` at the first position where `R a b` holds. -/
noncomputable def insertChain {α : Type*} (R : α → α → Prop) (a : α) : List α → List α
  | [] => [a]
  | b :: t => if R a b then a :: b :: t else b :: insertChain R a t

lemma insertChain_spec {α : Type*} (R : α → α → Prop) (a : α) :
    ∀ L : List α,
      a ∉ L → L.Nodup → L.IsChain R → (∀ b ∈ L, R a b ∨ R b a) →
      (insertChain R a L).Nodup ∧
      (insertChain R a L).length = L.length + 1 ∧
      (∀ x, x ∈ insertChain R a L ↔ x = a ∨ x ∈ L) ∧
      (insertChain R a L).IsChain R ∧
      (∀ y ∈ (insertChain R a L).head?, y = a ∨ y ∈ L.head?)
  | [], _, _, _, _ => by
    refine ⟨List.nodup_singleton a, rfl, fun x => by simp [insertChain], .singleton a, ?_⟩
    intro y hy
    simp only [insertChain, List.head?, Option.mem_some_iff] at hy
    exact Or.inl hy.symm
  | b :: t, ha_not, hnd, hch, hsemi => by
    have hab_not : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
    have ha_t : a ∉ t := fun h => ha_not (List.mem_cons_of_mem b h)
    have hb_not_t : b ∉ t := (List.nodup_cons.mp hnd).1
    have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
    have hch_t : t.IsChain R := hch.tail
    by_cases hab : R a b
    · have heq : insertChain R a (b :: t) = a :: b :: t := by simp [insertChain, hab]
      rw [heq]
      refine ⟨List.nodup_cons.mpr ⟨ha_not, hnd⟩, rfl, fun x => by simp, ?_, ?_⟩
      · exact List.isChain_cons_cons.mpr ⟨hab, hch⟩
      · intro y hy
        simp only [List.head?, Option.mem_some_iff] at hy
        exact Or.inl hy.symm
    · have heq : insertChain R a (b :: t) = b :: insertChain R a t := by simp [insertChain, hab]
      rw [heq]
      have hsemi_t : ∀ c ∈ t, R a c ∨ R c a := fun c hc => hsemi c (List.mem_cons_of_mem b hc)
      obtain ⟨ih_nd, ih_len, ih_mem, ih_ch, ih_head⟩ :=
        insertChain_spec R a t ha_t hnd_t hch_t hsemi_t
      have hb_not_ins : b ∉ insertChain R a t := by
        rw [ih_mem]
        rintro (rfl | hbt)
        · exact hab_not rfl
        · exact hb_not_t hbt
      have hba : R b a := (hsemi b List.mem_cons_self).resolve_left hab
      refine ⟨List.nodup_cons.mpr ⟨hb_not_ins, ih_nd⟩, by simp [ih_len], fun x => ?_, ?_, ?_⟩
      · simp only [List.mem_cons, ih_mem]
        tauto
      · refine List.isChain_cons.mpr ⟨?_, ih_ch⟩
        intro y hy
        rcases ih_head y hy with rfl | hy_t
        · exact hba
        · exact (List.isChain_cons.mp hch).1 y hy_t
      · intro y hy
        simp only [List.head?, Option.mem_some_iff] at hy
        exact Or.inr (by simp [hy])

/-- Theorem 2.1 (Rédei's theorem for semicomplete relations): any finite set with a
    semicomplete relation admits a duplicate-free Hamiltonian chain covering all elements. -/
theorem redei_hamiltonian_path {α : Type*} (R : α → α → Prop) (S : Finset α)
    (hsemi : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → R a b ∨ R b a) :
    ∃ L : List α, L.Nodup ∧ L.length = S.card ∧ (∀ a, a ∈ L ↔ a ∈ S) ∧ L.IsChain R := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[], .nil, rfl, fun a => by simp, .nil⟩
  | @insert a S ha ih =>
    have hsemi_S : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v ∨ R v u :=
      fun u hu v hv => hsemi u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
    obtain ⟨L, hL_nd, hL_len, hL_mem, hL_ch⟩ := ih hsemi_S
    have ha_not_L : a ∉ L := fun h => ha ((hL_mem a).mp h)
    have ha_semi : ∀ b ∈ L, R a b ∨ R b a := by
      intro b hb
      have hbS : b ∈ S := (hL_mem b).mp hb
      have hne : a ≠ b := fun h => ha (h ▸ hbS)
      exact hsemi a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hbS) hne
    obtain ⟨h_nd, h_len, h_mem, h_ch, _⟩ :=
      insertChain_spec R a L ha_not_L hL_nd hL_ch ha_semi
    refine ⟨insertChain R a L, h_nd, ?_, fun x => ?_, h_ch⟩
    · rw [h_len, hL_len, Finset.card_insert_of_notMem ha]
    · simp only [h_mem, hL_mem, Finset.mem_insert]

/-! ### 2. Alternating Path `altList` and Bipartite Matching Cycle (Lemma 2.2 & Corollary 2.3) -/

/-- Interleave `L = [u₁, u₂, ..., u_k]` with `f` into `[u₁, f u₁, u₂, f u₂, ..., u_k]`. -/
def altList {V : Type*} (f : V → V) : List V → List V
  | [] => []
  | [u] => [u]
  | u :: v :: t => u :: f u :: altList f (v :: t)

lemma altList_ne_nil {V : Type*} (f : V → V) :
    ∀ {L : List V}, L ≠ [] → altList f L ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | _ :: _ :: _, _ => List.cons_ne_nil _ _

lemma altList_length {V : Type*} (f : V → V) :
    ∀ {L : List V}, L ≠ [] → (altList f L).length = 2 * L.length - 1
  | [], h => absurd rfl h
  | [_], _ => rfl
  | u :: v :: t, _ => by
    have ih := altList_length f (L := v :: t) (List.cons_ne_nil v t)
    change (u :: f u :: altList f (v :: t)).length = 2 * (u :: v :: t).length - 1
    simp only [List.length_cons] at ih ⊢
    omega

lemma altList_head? {V : Type*} (f : V → V) :
    ∀ (L : List V), (altList f L).head? = L.head?
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

lemma altList_getLast? {V : Type*} (f : V → V) :
    ∀ (L : List V), (altList f L).getLast? = L.getLast?
  | [] => rfl
  | [_] => rfl
  | u :: v :: t => by
    have hne_vt : v :: t ≠ [] := List.cons_ne_nil v t
    have hne_alt : altList f (v :: t) ≠ [] := altList_ne_nil f hne_vt
    have ih := altList_getLast? f (v :: t)
    change (u :: f u :: altList f (v :: t)).getLast? = (u :: v :: t).getLast?
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _),
      List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons hne_alt,
      List.getLast_cons hne_vt]
    have ih' : (altList f (v :: t)).getLast hne_alt = (v :: t).getLast hne_vt := by
      rw [List.getLast?_eq_some_getLast hne_alt, List.getLast?_eq_some_getLast hne_vt,
        Option.some.injEq] at ih
      exact ih
    rw [ih']

lemma altList_mem_subset {V : Type*} (f : V → V) :
    ∀ {L : List V} {x : V}, x ∈ altList f L → x ∈ L ∨ ∃ u ∈ L, x = f u
  | [], _, hx => by simp [altList] at hx
  | [u], x, hx => by
    simp only [altList, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact Or.inl (by simp [hx])
  | u :: v :: t, x, hx => by
    change x ∈ u :: f u :: altList f (v :: t) at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hmem
    · exact Or.inl List.mem_cons_self
    · exact Or.inr ⟨u, List.mem_cons_self, rfl⟩
    · rcases altList_mem_subset f hmem with hx' | ⟨w, hw, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem u hx')
      · exact Or.inr ⟨w, List.mem_cons_of_mem u hw, rfl⟩

lemma altList_isChain {V : Type*} {G : SimpleGraph V} (f : V → V) :
    ∀ {L : List V},
      L.IsChain (fun u v => G.Adj (f u) v) → (∀ u ∈ L, G.Adj u (f u)) →
      (altList f L).IsChain G.Adj
  | [], _, _ => .nil
  | [_], _, _ => .singleton _
  | u :: v :: t, hch, hadj => by
    have huv : G.Adj (f u) v := (List.isChain_cons_cons.mp hch).1
    have hch_vt : (v :: t).IsChain (fun a b => G.Adj (f a) b) := (List.isChain_cons_cons.mp hch).2
    have hadj_u : G.Adj u (f u) := hadj u List.mem_cons_self
    have hadj_vt : ∀ w ∈ v :: t, G.Adj w (f w) := fun w hw => hadj w (List.mem_cons_of_mem u hw)
    have ih := altList_isChain f hch_vt hadj_vt
    change (u :: f u :: altList f (v :: t)).IsChain G.Adj
    refine List.isChain_cons_cons.mpr ⟨hadj_u, List.isChain_cons.mpr ⟨?_, ih⟩⟩
    intro c hc
    rw [altList_head? f (v :: t)] at hc
    simp only [List.head?, Option.mem_some_iff] at hc
    exact hc ▸ huv

lemma altList_nodup {V : Type*} (f : V → V) :
    ∀ {L : List V},
      L.Nodup →
      (∀ u ∈ L, ∀ v ∈ L, f u = f v → u = v) →
      (∀ u ∈ L, ∀ v ∈ L, u ≠ f v) →
      (altList f L).Nodup
  | [], _, _, _ => .nil
  | [u], _, _, _ => List.nodup_singleton u
  | u :: v :: t, hnd, hinj, hdisj => by
    have hu_not : u ∉ v :: t := (List.nodup_cons.mp hnd).1
    have hnd_vt : (v :: t).Nodup := (List.nodup_cons.mp hnd).2
    have hinj_vt : ∀ a ∈ v :: t, ∀ b ∈ v :: t, f a = f b → a = b :=
      fun a ha b hb => hinj a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb)
    have hdisj_vt : ∀ a ∈ v :: t, ∀ b ∈ v :: t, a ≠ f b :=
      fun a ha b hb => hdisj a (List.mem_cons_of_mem u ha) b (List.mem_cons_of_mem u hb)
    have ih := altList_nodup f hnd_vt hinj_vt hdisj_vt
    have hu_not_alt : u ∉ altList f (v :: t) := by
      intro hmem
      rcases altList_mem_subset f hmem with h | ⟨w, hw, heq⟩
      · exact hu_not h
      · exact hdisj u List.mem_cons_self w (List.mem_cons_of_mem u hw) heq
    have hfu_not_alt : f u ∉ altList f (v :: t) := by
      intro hmem
      rcases altList_mem_subset f hmem with h | ⟨w, hw, heq⟩
      · exact hdisj (f u) (List.mem_cons_of_mem u h) u List.mem_cons_self rfl
      · exact hu_not (hinj u List.mem_cons_self w (List.mem_cons_of_mem u hw) heq ▸ hw)
    change (u :: f u :: altList f (v :: t)).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hfu_not_alt, ih⟩⟩
    simp only [List.mem_cons, not_or]
    exact ⟨hdisj u List.mem_cons_self u List.mem_cons_self, hu_not_alt⟩

/-- Corollary 2.3 (CCKP Lemma 2.1 Part 1 closed with `x`): if `k ≥ 3`, `W` is a valid
    `x`-transversal of size `k`, and both `W` and `W'` are independent, `G` has a `C_{2k}`. -/
theorem bipartite_matching_cycle {V : Type*} {G : SimpleGraph V} {M : Finset (Sym2 V)}
    {x : V} {W : Finset V} {k : ℕ}
    (hk : 3 ≤ k) (hM : IsMatchingSet G M) (hS : IsStrongCliqueSet G M)
    (hx : x ∈ MVerts M)
    (hW_sub : ∀ u ∈ W, u ∈ MVerts (M.erase s(x, mate M x)) ∧ G.Adj x u)
    (hW_one : ∀ u ∈ W, ∀ v ∈ W, s(u, mate M u) = s(v, mate M v) → u = v)
    (hW_card : W.card = k)
    (hW_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v)
    (hW'_indep : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj (mate M u) (mate M v)) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  let R : V → V → Prop := fun u v => G.Adj (mate M u) v
  have hsemi : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → R u v ∨ R v u := by
    intro u hu v hv huv
    have hu_mv : u ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW_sub u hu).1).1
    have hv_mv : v ∈ MVerts M := ((mem_MVerts_erase_iff hM hx).mp (hW_sub v hv).1).1
    have hne : s(u, mate M u) ≠ s(v, mate M v) := fun heq => huv (hW_one u hu v hv heq)
    rcases strongAdj_matching_edges hM hS hu_mv hv_mv hne with h | h | h | h
    · exact absurd h (hW_indep u hu v hv)
    · exact Or.inr h.symm
    · exact Or.inl h
    · exact absurd h (hW'_indep u hu v hv)
  obtain ⟨L, hL_nd, hL_len, hL_mem, hL_ch⟩ := redei_hamiltonian_path R W hsemi
  have hL_ne : L ≠ [] := by
    intro h
    simp [h, hW_card] at hL_len
    omega
  have hL_mv : ∀ u ∈ L, u ∈ MVerts M := fun u hu =>
    ((mem_MVerts_erase_iff hM hx).mp (hW_sub u ((hL_mem u).mp hu)).1).1
  have hinj : ∀ u ∈ L, ∀ v ∈ L, mate M u = mate M v → u = v :=
    fun u hu v hv heq => mate_injOn hM (hL_mv u hu) (hL_mv v hv) heq
  have hdisj : ∀ u ∈ L, ∀ v ∈ L, u ≠ mate M v := by
    intro u hu v hv heq
    have huW : u ∈ W := (hL_mem u).mp hu
    have hvW : v ∈ W := (hL_mem v).mp hv
    have hsame : s(u, mate M u) = s(v, mate M v) := by
      rw [heq, mate_mate hM (hL_mv v hv), Sym2.eq_swap]
    have huv := hW_one u huW v hvW hsame
    exact mate_ne hM (hL_mv v hv) (huv ▸ heq).symm
  let P := altList (mate M) L
  have hP_len : P.length = 2 * k - 1 := by
    dsimp [P]
    rw [altList_length (mate M) hL_ne, hL_len, hW_card]
  have hP_nd : P.Nodup := altList_nodup (mate M) hL_nd hinj hdisj
  have hP_ch : P.IsChain G.Adj :=
    altList_isChain (mate M) hL_ch (fun u hu => mate_adj hM (hL_mv u hu))
  let u₁ := L.head hL_ne
  let u_k := L.getLast hL_ne
  have hu₁_W : u₁ ∈ W := (hL_mem u₁).mp (List.head_mem hL_ne)
  have huk_W : u_k ∈ W := (hL_mem u_k).mp (List.getLast_mem hL_ne)
  have hP_head : P.head? = some u₁ := by
    dsimp [P, u₁]
    rw [altList_head? (mate M) L, List.head?_eq_some_head hL_ne]
  have hP_last : P.getLast? = some u_k := by
    dsimp [P, u_k]
    rw [altList_getLast? (mate M) L, List.getLast?_eq_some_getLast hL_ne]
  have hx_not_P : ∀ q ∈ [x], q ∉ P := by
    intro q hq hqP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    rcases altList_mem_subset (mate M) hqP with h | ⟨u, hu, heq⟩
    · exact ((mem_MVerts_erase_iff hM hx).mp (hW_sub q ((hL_mem q).mp h)).1).2.1 rfl
    · have hu_mv := hL_mv u hu
      have hmu : u = mate M q := by rw [heq, mate_mate hM hu_mv]
      have hqm : q = mate M u := heq
      have hu_er := (mem_MVerts_erase_iff hM hx).mp (hW_sub u ((hL_mem u).mp hu)).1
      exact hu_er.2.2 hmu
  obtain ⟨u, p, hp, hplen⟩ := glue_path_cycle P [x] (by simp [hP_len]; omega) hP_head hP_last hP_nd hP_ch
    (List.cons_ne_nil x []) (List.nodup_singleton x) (.singleton x) hx_not_P
    (hW_sub u_k huk_W).2.symm (hW_sub u₁ hu₁_W).2
  exact ⟨u, p, hp, by simp [hplen, hP_len]; omega⟩

#print axioms insertChain_spec
#print axioms redei_hamiltonian_path
#print axioms altList_length
#print axioms altList_isChain
#print axioms altList_nodup
#print axioms bipartite_matching_cycle


end

end KGen.CCKP43M
