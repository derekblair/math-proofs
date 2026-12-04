module

public import K4D9Q.Sound

/-!
K4D9Q.Step — `witOK` soundness and the classification step `level_step` (native, Neon review pending).
-/

@[expose] public section
namespace K4D9Q
open K4D9C K4D9P

theorem nodupB_iff : ∀ l : List Nat, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | x :: t => by
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ← nodupB_iff t]
    simp

theorem getD_of_lt (l : List Nat) {i : Nat} (hi : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_of_ge (l : List Nat) {i : Nat} (hi : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_inj {l : List Nat} (hl : nodupB l = true) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (h : l.getD i 0 = l.getD j 0) : i = j := by
  rw [getD_of_lt l hi, getD_of_lt l hj] at h
  exact ((nodupB_iff l).1 hl).getElem_inj_iff.1 h

theorem getD_lt {l : List Nat} {m : Nat} (hl : allLt m l = true) (hm : 0 < m) (i : Nat) : l.getD i 0 < m := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [getD_of_lt l hi]
    exact of_decide_eq_true (List.all_eq_true.1 hl _ (List.getElem_mem hi))
  · rw [getD_of_ge l hi]; exact hm

theorem all_range {p : Nat → Bool} {m : Nat} (h : (List.range m).all p = true) {a : Nat} (ha : a < m) : p a = true :=
  List.all_eq_true.1 h a (List.mem_range.2 ha)

theorem exists_bit {S m : Nat} (h0 : 0 < S) (hS : S < 2 ^ m) : ∃ a < m, mem S a = true := by
  by_contra hn
  push_neg at hn
  have : S = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    rcases Nat.lt_or_ge i m with hi | hi
    · have := hn i hi; rw [mem_iff_testBit] at this; simpa using this
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) hi))
  omega

theorem exists_nbit {S m : Nat} (hS : S < 2 ^ m) (h1 : S + 1 < 2 ^ m) : ∃ b < m, mem S b = false := by
  by_contra hn
  push_neg at hn
  have : S = 2 ^ m - 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    rcases Nat.lt_or_ge i m with hi | hi
    · have := hn i hi; rw [mem_iff_testBit] at this; simp [hi]; simpa using this
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hS (Nat.pow_le_pow_right (by decide) hi))]; simp; omega
  omega

theorem witOK_good {m : Nat} {cores : List Core} {L : List (List Nat)} {disc : Bool} {G : List Nat} {w : Wit}
    (hm : 0 < m) (hw : witOK m cores L disc G w = true) {h : Nat → Nat → Bool}
    (hG : ∀ a < m, ∀ b < m, adjR G a b = h a b) : Good m cores L disc h := by
  cases w with
  | c8 l =>
    simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hlen, hlt⟩, hnd⟩, hcyc⟩ := hw
    refine Or.inr (Or.inl ⟨fun i => l.getD i 0, ⟨fun i _ => getD_lt hlt hm i,
      fun i hi j hj h => getD_inj hnd (by omega) (by omega) h⟩, fun i hi => ?_⟩)
    have := all_range hcyc (a := i) (by omega)
    rw [hlen] at this
    rw [← hG _ (getD_lt hlt hm _) _ (getD_lt hlt hm _)]; exact this
  | core c φl =>
    simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hc, hlen⟩, hlt⟩, hnd⟩, he⟩ := hw
    refine Or.inl ⟨c, hc, fun i => φl.getD i 0, ⟨fun i _ => getD_lt hlt hm i,
      fun i hi j hj h => getD_inj hnd (by omega) (by omega) h⟩, fun p hp => ?_⟩
    rw [← hG _ (getD_lt hlt hm _) _ (getD_lt hlt hm _)]; exact List.all_eq_true.1 he p hp
  | cls j σl =>
    simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hj, hlen⟩, hlt⟩, hnd⟩, hiso⟩ := hw
    refine Or.inr (Or.inr (Or.inr ⟨j, hj, fun a => σl.getD a 0, ⟨fun a _ => getD_lt hlt hm a,
      fun a ha b hb h => getD_inj hnd (by omega) (by omega) h⟩, fun a ha b hb => ?_⟩))
    have := all_range (all_range hiso ha) hb
    rw [beq_iff_eq] at this
    rw [this, hG _ (getD_lt hlt hm _) _ (getD_lt hlt hm _)]
  | disc S =>
    simp only [witOK, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨⟨hd, hS⟩, h0⟩, h1⟩, hcut⟩ := hw
    refine Or.inr (Or.inr (Or.inl ⟨hd, fun a => mem S a, exists_bit h0 hS, exists_nbit hS h1, ?_⟩))
    intro a ha b hb hPa hPb
    simp only at hPa hPb
    have := all_range (all_range hcut ha) hb
    rw [hPa, hPb] at this
    rw [← hG a ha b hb]; simpa using this

/-! ### masks and rows -/

theorem mem_maskOf_iff (p : Nat → Bool) : ∀ q b, b < q → mem (maskOf q p) b = p b := by
  intro q
  induction q with
  | zero => intro b hb; omega
  | succ q ih =>
    intro b hb
    rw [mem_iff_testBit, maskOf_succ]
    have hl := maskOf_lt p q
    rcases Nat.lt_or_ge b q with hbq | hbq
    · have := ih b hbq
      rw [mem_iff_testBit] at this
      split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hbq, this]
      · rw [Nat.add_zero, this]
    · have hbq' : b = q := by omega
      subst hbq'
      split
      · rename_i hp; rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hl, hp]; rfl
      · rename_i hp; rw [Nat.add_zero, Nat.testBit_lt_two_pow hl]; simpa using hp

theorem adjR_append_lt {g : List Nat} {n : Nat} (hg : g.length = n) (N : Nat) {a b : Nat} (ha : a < n) (hb : b < n) :
    adjR (g ++ [N]) a b = adjR g a b := by
  unfold adjR
  have e1 : (g ++ [N]).getD b 0 = g.getD b 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  have e2 : (g ++ [N]).getD a 0 = g.getD a 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rw [e1, e2]

theorem adjR_append_last {g : List Nat} {n : Nat} (hg : g.length = n) (N : Nat) {a : Nat} (ha : a < n) :
    adjR (g ++ [N]) a n = mem N a ∧ adjR (g ++ [N]) n a = mem N a := by
  have e : (g ++ [N]).getD n 0 = N := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp [hg]
  refine ⟨?_, ?_⟩ <;> (unfold adjR; rw [e]; simp [ha, Nat.not_lt.2 (Nat.le_of_lt ha)])

theorem adjR_self (g : List Nat) (a : Nat) : adjR g a a = false := by simp [adjR]

/-! ### the step -/

theorem level_step (n th Emax thp Emaxp : Nat) (cores : List Core) (Lp L : List (List Nat)) (disc : Bool)
    (hIH : ∀ h, Sym h n → Irr h n → thp ≤ ec h n → ec h n ≤ Emaxp → Good n cores Lp false h)
    (hchk : ∀ j < Lp.length, (Lp.getD j []).length = n ∧ ∃ wit, extOK n th Emax cores L disc (Lp.getD j []) wit = true)
    (hth : ∀ E d, th ≤ E → (n + 1) * d ≤ 2 * E → thp ≤ E - d) (hE : Emax ≤ Emaxp) :
    ∀ h, Sym h (n + 1) → Irr h (n + 1) → th ≤ ec h (n + 1) → ec h (n + 1) ≤ Emax → Good (n + 1) cores L disc h := by
  intro h hs hi hlo hhi
  obtain ⟨v, hv, hmin⟩ := exists_min (dg h (n + 1)) (n + 1) (by omega)
  -- move v to label n
  let sw : Nat → Nat := fun a => if a = v then n else if a = n then v else a
  have hsw : Bij sw (n + 1) := by
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · show (if a = v then n else if a = n then v else a) < n + 1
      split_ifs <;> omega
    · change (if a = v then n else if a = n then v else a) = (if b = v then n else if b = n then v else b) at hab
      split_ifs at hab <;> omega
  have hswn : sw n = v := by
    show (if n = v then n else if n = n then v else n) = v
    split_ifs <;> omega
  let h1 := rl h sw
  have hs1 : Sym h1 (n + 1) := hs.rl hsw
  have hi1 : Irr h1 (n + 1) := hi.rl hsw
  have hec1 : ec h1 (n + 1) = ec h (n + 1) := ec_rl h hsw hs
  have hdg1 : ∀ a < n + 1, dg h1 (n + 1) a = dg h (n + 1) (sw a) := fun a ha => dg_rl h hsw ha
  have hmin1 : ∀ a < n + 1, dg h1 (n + 1) n ≤ dg h1 (n + 1) a := by
    intro a ha; rw [hdg1 n (by omega), hdg1 a ha, hswn]; exact hmin _ (hsw.1 a ha)
  -- edge count of the deleted graph
  have hsplit : ec h1 (n + 1) = ec h1 n + dg h1 (n + 1) n := by rw [dg_last h1 n hs1]; rfl
  have hhs := handshake h1 (n + 1) hs1
  have hge := sumR_ge (dg h1 (n + 1)) (dg h1 (n + 1) n) (n + 1) hmin1
  have hlo' : thp ≤ ec h1 n := by
    have := hth (ec h1 (n + 1)) (dg h1 (n + 1) n) (by omega) (by omega); omega
  have hs1' : Sym h1 n := fun a ha b hb => hs1 a (by omega) b (by omega)
  have hi1' : Irr h1 n := fun a ha => hi1 a (by omega)
  suffices hg1 : Good (n + 1) cores L disc h1 from Good.of_rl hsw hg1
  rcases hIH h1 hs1' hi1' hlo' (by omega) with ⟨c, hc, φ, hφ, he⟩ | ⟨φ, hφ, he⟩ | ⟨hd, _⟩ | ⟨j, hj, σ1, hσ1, hiso⟩
  · exact Or.inl ⟨c, hc, φ, ⟨fun i hi => by have := hφ.1 i hi; omega, hφ.2⟩, he⟩
  · exact Or.inr (Or.inl ⟨φ, ⟨fun i hi => by have := hφ.1 i hi; omega, hφ.2⟩, he⟩)
  · exact absurd hd (by decide)
  obtain ⟨hlen, wit, hext⟩ := hchk j hj
  let g := Lp.getD j []
  let σ2 : Nat → Nat := fun a => if a = n then n else σ1 a
  have hσ2 : Bij σ2 (n + 1) := by
    refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_⟩
    · simp only [σ2]; split
      · omega
      · have := hσ1.1 a (by omega); omega
    · simp only [σ2] at hab
      split at hab <;> split at hab
      · omega
      · have := hσ1.1 b (by omega); omega
      · have := hσ1.1 a (by omega); omega
      · exact hσ1.2 a (by omega) b (by omega) hab
  let N := maskOf n (fun a => h1 (σ1 a) n)
  let h2 := rl h1 σ2
  have hσ2n : σ2 n = n := by simp [σ2]
  have hσ2a : ∀ a < n, σ2 a = σ1 a := fun a ha => by simp [σ2, Nat.ne_of_lt ha]
  have hG : ∀ a < n + 1, ∀ b < n + 1, adjR (g ++ [N]) a b = h2 a b := by
    intro a ha b hb
    show adjR (g ++ [N]) a b = h1 (σ2 a) (σ2 b)
    rcases Nat.lt_or_ge a n with han | han <;> rcases Nat.lt_or_ge b n with hbn | hbn
    · rw [hσ2a a han, hσ2a b hbn, adjR_append_lt hlen N han hbn]; exact hiso a han b hbn
    · obtain rfl : b = n := by omega
      rw [hσ2a a han, hσ2n, (adjR_append_last hlen N han).1, mem_maskOf_iff _ b a han]
    · obtain rfl : a = n := by omega
      rw [hσ2n, hσ2a b hbn, (adjR_append_last hlen N hbn).2, mem_maskOf_iff _ a b hbn,
        hs1 _ (by have := hσ1.1 b hbn; omega) a (by omega)]
    · obtain rfl : a = n := by omega
      obtain rfl : b = a := by omega
      rw [hσ2n, adjR_self, hi1 b (by omega)]
  have hs2 : Sym h2 (n + 1) := hs1.rl hσ2
  have hec2 : ec (adjR (g ++ [N])) (n + 1) = ec h (n + 1) := by
    rw [ec_congr _ h2 (n + 1) hG, ec_rl h1 hσ2 hs1, hec1]
  have hdg2 : ∀ a < n + 1, dg (adjR (g ++ [N])) (n + 1) a = dg h1 (n + 1) (σ2 a) := by
    intro a ha
    rw [dg_congr _ h2 (n + 1) a (fun b hb => hG a ha b hb), dg_rl h1 hσ2 ha]
  have hrej : rej n th Emax g N = false := by
    simp only [rej, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt, List.any_eq_false, List.mem_range]
    refine ⟨⟨by omega, by omega⟩, fun a ha => ?_⟩
    rw [hdg2 a (by omega), hdg2 n (by omega)]
    rw [hσ2n, decide_eq_true_eq]; exact Nat.not_lt.2 (hmin1 _ (hσ2.1 a (by omega)))
  simp only [extOK, Bool.and_eq_true, beq_iff_eq] at hext
  obtain ⟨hlist, hall⟩ := hext
  have hNmem : N ∈ (List.range (2 ^ n)).filter fun N => !rej n th Emax g N := by
    simp only [List.mem_filter, List.mem_range, hrej, Bool.not_false, and_true]
    exact maskOf_lt _ n
  rw [hlist, List.mem_map] at hNmem
  obtain ⟨w, hw, hwN⟩ := hNmem
  have hwok := List.all_eq_true.1 hall w hw
  rw [hwN] at hwok
  exact Good.of_rl hσ2 (witOK_good (by omega) hwok hG)

theorem Good.mono_cores {n : Nat} {cores cores' : List Core} {L : List (List Nat)} {disc : Bool} {h : Nat → Nat → Bool}
    (hg : Good n cores L disc h) (hl : cores.length ≤ cores'.length)
    (hc : ∀ c < cores.length, cores'.getD c (0, []) = cores.getD c (0, [])) : Good n cores' L disc h := by
  rcases hg with ⟨c, hcl, φ, hφ, he⟩ | hg | hg | hg
  · exact Or.inl ⟨c, by omega, φ, by rw [hc c hcl]; exact hφ, by rw [hc c hcl]; exact he⟩
  · exact Or.inr (Or.inl hg)
  · exact Or.inr (Or.inr (Or.inl hg))
  · exact Or.inr (Or.inr (Or.inr hg))

/-- level 1: the one-vertex graph -/
theorem level_one (cores : List Core) : ∀ h, Sym h 1 → Irr h 1 → Good 1 cores [[0]] false h := by
  intro h _ hi
  refine Or.inr (Or.inr (Or.inr ⟨0, by decide, fun a => a, ⟨fun a ha => ha, fun a _ b _ h => h⟩, fun a ha b hb => ?_⟩))
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  rw [adjR_self, hi 0 (by omega)]

end K4D9Q
end
