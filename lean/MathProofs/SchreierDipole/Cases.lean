import MathProofs.SchreierDipole.Markings

/-! Use the small lattice table on the actual graphs. An obstruction
survives a change of labels, so the final chart may use any gauge. -/
namespace SchreierDipole.Strip
open Palette

variable {G : Type*} [Group G] {H : Subgroup G} {x y : G} {f : Site → Site}

theorem read_exchange (h : Reads (periods H x y) f) :
    Reads (periods H y x) (f ∘ flip) := by
  intro z
  change marked y x z ∈ stabilizerImage H ↔ f (flip z) = 0
  rw [← h, show marked y x z = marked x y (flip z) from mul_comm _ _]
  rfl

theorem read_rebase (h : Reads (periods H x y) f) :
    Reads (periods H x⁻¹ (y*x⁻¹)) (f ∘ Radius.swap) := by
  intro z
  change marked x⁻¹ (y*x⁻¹) z ∈ stabilizerImage H ↔ f (Radius.swap z) = 0
  rw [← h, Radius.transport]
  rfl

theorem slit {L : AddSubgroup Site} (r : Reads L f)
    (h : f (0,1) = 0 ∧ f (1,0) ≠ 0 ∧ f (2,0) ≠ 0) : Long L := by
  refine ⟨⟨0,1,2⟩,by decide,⟨(r _).mpr h.1,?_⟩,?_⟩
  · change ∀ j : ℤ, 0 < j → j < 1 → _
    intros
    omega
  · change ClearTo L 1 2
    intro i hi he j hj ht mem
    have hm := (r _).mp mem
    rw [show j = 0 by omega] at hm
    rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
    · exact h.2.1 hm
    · exact h.2.2 hm

theorem classify [Finite (Coset H)]
    (gen : Subgroup.closure ({x,y} : Set G) = ⊤) (pr : Proper H x y)
    (form : Normalized H x y)
    (solve : ∀ a b, Subgroup.closure ({a,b} : Set G) = ⊤ → Proper H a b →
      Contractible H a b ∨ Long (periods H a b) ∨ Small (periods H a b) → Dyadic (Edge H a b)) :
    Dyadic (Edge H x y) := by
  rcases split _ form with wide | ⟨m,hm,readout⟩
  · exact solve x y gen pr (.inr (.inl wide))
  by_contra hn
  have o : Obstruction H x y 0 := ⟨gen,pr,hn,(periods H x y).zero_mem⟩
  have use {a b : G} {d : Site} {g : Site → Site} (z : Obstruction H a b d)
      (r : Reads (periods H a b) g) (pass : Hits g) : False := by
    apply z.missing (solve a b z.gen z.proper ?_)
    rcases pass with sl | ⟨u,hu,ok⟩ | ⟨p,hp,ok⟩
    · exact .inr (.inl (slit r sl))
    · exact .inr (.inr ⟨u,hu,exact_of_check _ _ r ok⟩)
    · exact .inl (Radius.from_roster H a b (List.mem_of_mem_take hp) (exact_of_check _ _ r ok))
  rcases table m hm with h|h|h|h|h|h
  · exact use o readout h
  · exact use o.exchange (read_exchange readout) h
  · exact use o.rebase (read_rebase readout) h
  · exact use o.rebase.exchange (read_exchange (read_rebase readout)) h
  · exact use o.exchange.rebase (read_rebase (read_exchange readout)) h
  · exact use o.rebase.exchange.rebase (read_rebase (read_exchange (read_rebase readout))) h

end SchreierDipole.Strip
