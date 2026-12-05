module

public import K4D9Q.Defs
public import K4D9P.Cell43.Count

/-!
K4D9R.Count — `e(H − U)` as the label edge count `K4D9Q.ec` (cell (3,4) bridge; native, Neon review pending).
`ec_card`: `ec h n` counts the pairs `a < b < n` with `h a b`. `avoid_eq_ec`: if the labels `e 0, …, e (q-1)` are
distinct, avoid `U`, and cover every endpoint of a `C`-edge avoiding `U`, then the number of such edges is `ec h q` for
any `h` with `h a b ↔ s(e a, e b) ∈ C`.
-/

@[expose] public section
namespace K4D9R
open K4D9Q

def PS (h : Nat → Nat → Bool) (n : Nat) : Finset (Nat × Nat) :=
  (Finset.range n ×ˢ Finset.range n).filter fun p => p.1 < p.2 ∧ h p.1 p.2 = true

theorem cnt_card (f : Nat → Bool) : ∀ n, cnt f n = ((Finset.range n).filter fun a => f a = true).card
  | 0 => rfl
  | n + 1 => by
    have ih := cnt_card f n
    unfold cnt at ih ⊢
    rw [sumR, ih, Finset.range_add_one, Finset.filter_insert]
    by_cases hf : f n = true
    · rw [if_pos hf, if_pos hf, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg hf, if_neg hf]; rfl

theorem PS_succ (h : Nat → Nat → Bool) (n : Nat) :
    PS h (n + 1) = PS h n ∪ ((Finset.range n).filter fun a => h a n = true).image fun a => (a, n) := by
  ext ⟨a, b⟩
  simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union, Finset.mem_image,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb⟩, hab, hh⟩
    by_cases hbn : b < n
    · exact Or.inl ⟨⟨by omega, hbn⟩, hab, hh⟩
    · have : b = n := by omega
      subst this
      exact Or.inr ⟨a, ⟨by omega, hh⟩, rfl, rfl⟩
  · rintro (⟨⟨ha, hb⟩, hab, hh⟩ | ⟨x, ⟨hx, hh⟩, rfl, rfl⟩)
    · exact ⟨⟨by omega, by omega⟩, hab, hh⟩
    · exact ⟨⟨by omega, by omega⟩, hx, hh⟩

theorem ec_card (h : Nat → Nat → Bool) : ∀ n, ec h n = (PS h n).card
  | 0 => rfl
  | n + 1 => by
    rw [ec, PS_succ, Finset.card_union_of_disjoint, ec_card h n, cnt_card, Finset.card_image_of_injective]
    · intro x y hxy; exact (Prod.mk.inj hxy).1
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h2
      have : b = n := (Prod.mk.inj hx).2.symm
      omega

theorem avoid_eq_ec {V : Type*} [Fintype V] [DecidableEq V] (C : Finset (Sym2 V)) (U : Finset V) (hloop : ∀ v, s(v, v) ∉ C)
    (e : Nat → V) (q : Nat) (einj : ∀ a < q, ∀ b < q, e a = e b → a = b)
    (hW : ∀ v w, s(v, w) ∈ C → v ∉ U → w ∉ U → ∃ a < q, e a = v) (heU : ∀ a < q, e a ∉ U)
    (h : Nat → Nat → Bool) (hh : ∀ a b, h a b = true ↔ s(e a, e b) ∈ C) :
    (C.filter fun x => ∀ v ∈ x, v ∉ U).card = ec h q := by
  rw [ec_card]
  symm
  refine Finset.card_bij (fun p _ => s(e p.1, e p.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    obtain ⟨⟨ha, hb⟩, -, hab⟩ := hp
    refine Finset.mem_filter.2 ⟨(hh a b).1 hab, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact heU _ ha
    · exact heU _ hb
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' heq
    simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp hp'
    obtain ⟨⟨ha, hb⟩, hlt, -⟩ := hp
    obtain ⟨⟨ha', hb'⟩, hlt', -⟩ := hp'
    rcases Sym2.eq_iff.1 heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := einj _ ha _ ha' h1; have := einj _ hb _ hb' h2
      simp_all
    · have := einj _ ha _ hb' h1; have := einj _ hb _ ha' h2
      omega
  · intro x hx
    obtain ⟨hxC, hall⟩ := Finset.mem_filter.1 hx
    induction x using Sym2.ind with
    | _ v w =>
      have hv := hall v (Sym2.mem_mk_left v w)
      have hw := hall w (Sym2.mem_mk_right v w)
      obtain ⟨a, ha, rfl⟩ := hW v w hxC hv hw
      obtain ⟨b, hb, rfl⟩ := hW w (e a) (by rw [Sym2.eq_swap]; exact hxC) hw hv
      have hab : a ≠ b := fun hh' => by subst hh'; exact hloop _ hxC
      rcases Nat.lt_or_gt_of_ne hab with hl | hl
      · refine ⟨(a, b), ?_, rfl⟩
        simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨ha, hb⟩, hl, (hh a b).2 hxC⟩
      · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
        simp only [PS, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hb, ha⟩, hl, (hh b a).2 (by rw [Sym2.eq_swap]; exact hxC)⟩

end K4D9R
end
