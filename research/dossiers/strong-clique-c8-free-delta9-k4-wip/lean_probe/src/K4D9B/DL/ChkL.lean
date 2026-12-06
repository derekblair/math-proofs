module

public import K4D9B.DL.Chk

/-!
K4D9B.DL.ChkL — the DeltaLe tree checker with a general minimum-degree threshold `L` and a `D`-capped `.few` leaf
(for n = 12, 13; native, Neon review pending; core Lean). As K4D9B.DL.Chk with `.lo v`: deg + allowed < L, and
`.few`: Σ_v min(D, deg + allowed) < 2E (every final degree is ≤ D by the max-degree normalisation).
-/

@[expose] public section
namespace K4D9B.DL
open K4D10S.CS

def chkL (n L D E : Nat) : DT → Nat → Nat → Bool
  | .split v w t1 t2, A, F => decide (v < n) && decide (w < n) && chkL n L D E t1 (add A v w) F && chkL n L D E t2 A (add F v w)
  | .lo v, A, F => decide (v < n) && decide (deg n A v + (allowed n A F v).length < L)
  | .hi v, A, _ => decide (v < n) && decide (D < deg n A v)
  | .cyc c, A, _ => cycF n (has A) c
  | .k4 a b, A, _ => k4F n (has A) a b
  | .k53 a b, A, _ => k53F n (has A) a b
  | .d7 s, A, _ => d7F n (has A) s
  | .few, A, F => decide (((List.range n).map (fun v => min D (deg n A v + (allowed n A F v).length))).sum < 2 * E)

theorem chkL_sound (n L D E : Nat) (hn : n ≤ 16) (g : Nat → Nat → Bool) (hsym : ∀ a b, g a b = g b a)
    (hloop : ∀ a, g a a = false) (hlo : ∀ v, v < n → L ≤ ((List.range n).filter (g v)).length)
    (hhi : ∀ v, v < n → ((List.range n).filter (g v)).length ≤ D)
    (hcyc : ∀ c, cycF n g c = true → False) (hk4 : ∀ a b, k4F n g a b = true → False)
    (hk53 : ∀ a b, k53F n g a b = true → False) (hd7 : ∀ s, d7F n g s = true → False)
    (hE : 2 * E ≤ ((List.range n).map (fun v => ((List.range n).filter (g v)).length)).sum) :
    ∀ (t : DT) (A F : Nat), Inv g A F → chkL n L D E t A F = true → False := by
  intro t
  induction t with
  | split v w t1 t2 ih1 ih2 =>
    intro A F hI h
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hvn, hwn⟩, h1⟩, h2⟩ := h
    exact K4D10S.CS.split_comb g hsym (Nat.lt_of_lt_of_le hvn hn) (Nat.lt_of_lt_of_le hwn hn)
      (fun hI' => ih1 _ _ hI' h1) (fun hI' => ih2 _ _ hI' h2) hI
  | lo v =>
    intro A F hI h
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    have := gdeg_le n hn g hloop hI v h.1
    have := hlo v h.1
    omega
  | few =>
    intro A F hI h
    simp only [chkL, decide_eq_true_eq] at h
    have := sum_map_mono (List.range n) _ _ (fun v hv => Nat.le_min.2 ⟨hhi v (List.mem_range.1 hv),
      gdeg_le n hn g hloop hI v (List.mem_range.1 hv)⟩)
    omega
  | hi v =>
    intro A F hI h
    simp only [chkL, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hvn, hlt⟩ := h
    have hv16 : v < 16 := Nat.lt_of_lt_of_le hvn hn
    have hm : deg n A v ≤ ((List.range n).filter (g v)).length := K4D9B.filter_len_mono (fun w hw hA =>
      (hI v w hv16 (Nat.lt_of_lt_of_le (List.mem_range.1 hw) hn)).1 hA)
    have := hhi v hvn
    omega
  | cyc c =>
    intro A F hI h
    exact hcyc c (cycF_mono (fun x y hx hy => (hI x y hx hy).1) hn h)
  | k4 a b =>
    intro A F hI h
    exact hk4 a b (k4F_mono (fun x y hx hy => (hI x y hx hy).1) hn h)
  | k53 a b =>
    intro A F hI h
    exact hk53 a b (k53F_mono (fun x y hx hy => (hI x y hx hy).1) hn h)
  | d7 s =>
    intro A F hI h
    exact hd7 s (d7F_mono (fun x y hx hy => (hI x y hx hy).1) hn h)

structure DHypL (n L D E : Nat) (g : Nat → Nat → Bool) : Prop where
  symm : ∀ a b, g a b = g b a
  loop : ∀ a, g a a = false
  lo : ∀ v, v < n → L ≤ ((List.range n).filter (g v)).length
  hi : ∀ v, v < n → ((List.range n).filter (g v)).length ≤ D
  cyc : ∀ c, cycF n g c = true → False
  k4 : ∀ a b, k4F n g a b = true → False
  k53 : ∀ a b, k53F n g a b = true → False
  d7 : ∀ s, d7F n g s = true → False
  esum : 2 * E ≤ ((List.range n).map (fun v => ((List.range n).filter (g v)).length)).sum

def RefL (n L D E A F : Nat) : Prop := ∀ g : Nat → Nat → Bool, DHypL n L D E g → Inv g A F → False

theorem ref_of_chkL {n L D E A F : Nat} (t : DT) (hn : n ≤ 16) (h : chkL n L D E t A F = true) : RefL n L D E A F :=
  fun g hg hI => chkL_sound n L D E hn g hg.symm hg.loop hg.lo hg.hi hg.cyc hg.k4 hg.k53 hg.d7 hg.esum t A F hI h

theorem ref_splitL {n L D E A F A' F' v w : Nat} (hv : v < 16) (hw : w < 16) (hA : add A v w = A') (hF : add F v w = F')
    (h1 : RefL n L D E A' F) (h2 : RefL n L D E A F') : RefL n L D E A F := by
  intro g hg hI
  subst hA hF
  exact split_comb g hg.symm hv hw (h1 g hg) (h2 g hg) hI

end K4D9B.DL
end
