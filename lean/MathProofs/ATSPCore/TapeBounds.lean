import MathProofs.ATSPCore.TapeRun

/-! From binary strings to attained tour costs. The polynomial now uses
the length before any sign extension or replication of price bits. -/
namespace ATSPCore.Tape
open Circuit Meter
variable {V I J : Type} {b n k m : ℕ}

noncomputable section
open Finset
open scoped Classical
variable {L : ℕ}

lemma plain_rep {N : Network V I} {S : Finset V} {w D : V → V → ℤ} {E : V → V → Prop}
    (h : Factors N S w) (no : ∀ x y, ¬ E x y) :
    (N.overlay w S E D).represents w := by
  intro u v ne
  constructor
  · by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · obtain ⟨i,a,b,c⟩ := (h u hu v hv ne).1
        exact ⟨some i,⟨⟨hu,a⟩,⟨hv,b⟩⟩,c⟩
      exact ⟨none,.inr (.inl hv),by simp [Network.charge,Network.overlay,hv]⟩
    exact ⟨none,.inl hu,by simp [Network.charge,Network.overlay,hu]⟩
  rintro (_|i) ok
  · have sep : ¬ (u ∈ S ∧ v ∈ S) := by
      rintro ⟨a,b⟩
      exact no u v (((show u ∉ S ∨ v ∉ S ∨ E u v from ok).resolve_left (not_not.mpr a)).resolve_left
        (not_not.mpr b))
    simp [Network.charge,Network.overlay,sep]
  exact (h _ ok.1.1 _ ok.2.1 ne).2 i ok.1.2 ok.2.2

variable [Fintype V] [Fintype I] [Nontrivial V]
local notation "N₀" => Fintype.card V
local notation "A₀" => Fintype.card I

theorem cost {e : ℕ} (poly : Within e) (c : Kit V I b L) (v : Emit.Order V) (a : Emit.Order I)
    (d : Table V I) (sz : (writeTable v a d).length ≤ b) (depth : L ≤ N₀)
    (rep : ((Table.N d).overlay (Table.w d) (Table.S d) (Table.E d) (Table.D d)).represents (Table.w d))
    (hd : starts (Table.E d) (Table.S d) (L+1) = ∅)
    (hp : 2*((L+1)*(univ \ Table.S d).card) ≤ (Table.S d).card)
    (B : ℚ) (bound : ∀ r s, r ≤ (univ \ Table.S d).card → r+s ≤ (L+1)*(univ \ Table.S d).card →
      branch (Table.S d).card (univ \ Table.S d).card r s ≤ B) :
    Solved (b := b) d (run v a c (writeTable v a d))
      (B*(allowance N₀ A₀ L (levels (Table.S d) L) : ℚ)) ((b+2)^e) := by
  obtain ⟨hn,ha,h⟩ := input_size v a d sz
  have pos : 1 < N₀ := Fintype.one_lt_card
  have eq := card_sdiff_add_card_inter (univ : Finset V) (Table.S d)
  rw [univ_inter,card_univ] at eq
  have big : (L+1)*(univ \ Table.S d).card < (Table.S d).card := by
    have t : (univ \ Table.S d).card ≤ (L+1)*(univ \ Table.S d).card := factor (by omega) _
    omega
  apply transfer v a c h sz
  · have le : 1 ≤ B := by
      apply le_trans _ (bound 0 0 (by omega) (by simp))
      simp [branch]
      exact one_le_pow₀ (by norm_num)
    apply one_le_mul_of_one_le_of_one_le le
    exact_mod_cast (load_pos N₀ A₀ L (levels (Table.S d) L)).trans (allowance_ok (by omega) ..)
  · exact large_run (semantic d h) (Table.S d) c (Stream.overlay_optimum hd big rep) B bound le_rfl
  exact poly _ _ _ _ _ _ hn ha le_rfl depth (card_le_univ _)

/-- One exponent before all dimensions. The program can depend on the
length of the tape, but not on the core, field boundaries or signed values. -/
theorem plain_time :
    ∃ e : ℕ, ∀ (V I : Type) [Fintype V] [Fintype I] [Nontrivial V] (b : ℕ),
      ∃ c : Kit V I b 0, ∀ (v : Emit.Order V) (a : Emit.Order I) (d : Table V I),
        let l := writeTable v a d
        let p := (Table.S d).card
        let m := (univ \ Table.S d).card
        l.length = b → Table.Plain d → 2*m ≤ p →
          Solved (b := b) d (run v a c l)
            (p.choose m * (36:ℚ)^m * (allowance (Fintype.card V) (Fintype.card I)
              0 (Nat.clog 2 (2*m)) : ℚ)) ((l.length+2)^e) := by
  obtain ⟨e,h⟩ := polynomial
  refine ⟨e,?_⟩
  intro V I fv fi nt b
  obtain ⟨c⟩ := toolkit V I b 0
  refine ⟨c,?_⟩
  intro v a d
  dsimp only
  intro sz rep hp
  rw [sz]
  refine cost h c v a d sz.le (by omega) (plain_rep rep.1 rep.2) ?_ (by simpa using hp)
    ((Table.S d).card.choose (univ \ Table.S d).card * (36:ℚ)^(univ \ Table.S d).card)
    (fun _ _ _ h => plain hp (by simpa using h))
  simp [starts,rep.2]

theorem overlay_time {e : ℕ} (poly : Within e) (c : Kit V I b L) (v : Emit.Order V) (a : Emit.Order I)
    (d : Table V I) (sz : (writeTable v a d).length = b) (depth : L ≤ N₀)
    (rep : ((Table.N d).overlay (Table.w d) (Table.S d) (Table.E d) (Table.D d)).represents (Table.w d))
    (hd : starts (Table.E d) (Table.S d) (L+1) = ∅)
    (hp : 2*((L+1)*(univ \ Table.S d).card) ≤ (Table.S d).card) {t : ℚ} (ht : 0 < t) :
    let l := writeTable v a d
    let m := (univ \ Table.S d).card
    let h := (L+1)*m
    Solved (b := b) d (run v a c l)
      ((Table.S d).card.choose h * (4:ℚ)^(m+h) * (1+t)^h * (1+1/(4*t))^m *
        (allowance N₀ A₀ L (levels (Table.S d) L) : ℚ)) ((l.length+2)^e) := by
  dsimp only
  rw [sz]
  exact cost poly c v a d sz.le depth rep hd hp _
    (fun _ _ hm hh => branch_tilt hp hh hm ht)

end

end ATSPCore.Tape
