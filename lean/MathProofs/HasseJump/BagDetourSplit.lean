import MathProofs.HasseJump.BagDetourEnvelope

/-! # Splitting an envelope at a clique

A clique of the divided relation lies on one closed side. Restrict the
connected region asking for a pivot to that same side. Any excursion
into the discarded side can be replaced by an edge of the separator.
-/

namespace HasseJump.Frontier.Detour
open Finset Exact.Completion

variable {n k : ℕ}

def divide (H : Fin n → Fin n → Prop) (S : Area n) (f : Fin n → Bool)
    (x y : Fin n) : Prop :=
  H x y ∧ (x ∈ S ∨ y ∈ S ∨ f x = f y)

variable {G : Fin n → Fin n → Bool} {H : Fin n → Fin n → Prop}
    {S C B : Area n} {f : Fin n → Bool} {t : Bool} {x y : Fin n}

def half (C S : Area n) (f : Fin n → Bool) (t : Bool) :=
  C.filter fun u => u ∈ S ∨ f u = t

theorem half_step (edge : divide H S f x y ∨ divide H S f y x)
    (m : x ∈ half C S f t) (out : x ∉ S) (my : y ∈ C) : y ∈ half C S f t := by
  refine mem_filter.mpr ⟨my,or_iff_not_imp_left.mpr fun off => ?_⟩
  have tx := (mem_filter.mp m).2.resolve_left out
  rcases edge with e | e
  · exact ((e.2.resolve_left out).resolve_left off).symm.trans tx
  exact ((e.2.resolve_left off).resolve_left out).trans tx

theorem half_connected (cl : CliqueOn H S) (con : ConnectedSet (divide H S f) C) :
    ConnectedSet H (half C S f t) := by
  intro P seed step
  obtain ⟨a,ma,pa⟩ := seed
  have ca := (mem_filter.mp ma).1
  have old {u v} (e : divide H S f u v ∨ divide H S f v u) : H u v ∨ H v u :=
    e.imp And.left And.left
  by_cases hit : ∃ s ∈ half C S f t, s ∈ S ∧ P s
  · obtain ⟨s,ms,ss,ps⟩ := hit
    have all : ∀ x ∈ C, x ∈ half C S f t → P x := by
      refine con (fun x => x ∈ half C S f t → P x) ⟨a,ca,fun _ => pa⟩ ?_
      intro u cu v cv pu e mv
      by_cases onS : v ∈ S
      · exact step s ms v mv ps (.inl (cl s ss v onS))
      have mu := half_step (Or.symm e) mv onS cu
      exact step u mu v mv (pu mu) (old e)
    exact fun u mu => all u (mem_filter.mp mu).1 mu
  have all : ∀ x ∈ C, x ∈ half C S f t ∧ P x := by
    refine con (fun x => x ∈ half C S f t ∧ P x) ⟨a,ca,ma,pa⟩ ?_
    intro u _ v cv pu e
    have off : u ∉ S := fun us => hit ⟨u,pu.1,us,pu.2⟩
    have mv := half_step e pu.1 off cv
    exact ⟨mv,step u pu.1 v mv pu.2 (old e)⟩
  exact fun u mu => (all u (mem_filter.mp mu).1).2

theorem half_touches (cl : CliqueOn H S) (con : ConnectedSet (divide H S f) C)
    (ne : (half C S f t).Nonempty) (side : y ∈ S ∨ f y = t)
    (hit : ∃ x ∈ C, divide H S f x y) :
    ∃ x ∈ half C S f t, H x y := by
  obtain ⟨u,cu,e⟩ := hit
  by_cases sy : y ∈ S
  · by_cases meet : ∃ s ∈ C, s ∈ S
    · obtain ⟨s,cs,ss⟩ := meet
      exact ⟨s,mem_filter.mpr ⟨cs,.inl ss⟩,cl s ss y sy⟩
    obtain ⟨a,ma⟩ := ne
    have all : ∀ z ∈ C, z ∈ half C S f t := by
      refine con (fun z => z ∈ half C S f t) ⟨a,(mem_filter.mp ma).1,ma⟩ ?_
      exact fun v cv _ cw mv d => half_step d mv (fun sv => meet ⟨v,cv,sv⟩) cw
    exact ⟨u,all u cu,e.1⟩
  have ty := side.resolve_left sy
  exact ⟨u,mem_filter.mpr ⟨cu,e.2.imp_right fun p => (p.resolve_left sy).trans ty⟩,e.1⟩

theorem Envelope.divide_ok (e : Envelope G k H) (cl : CliqueOn H S)
    (sep : Rigid (fun x y => G x y = true) S f) :
    Envelope G k (divide H S f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u v edge
    exact ⟨e.contains _ _ edge,or_iff_not_imp_left.mpr fun a =>
      or_iff_not_imp_left.mpr fun b => sep u v edge a b⟩
  · intro u v d
    refine ⟨e.sym _ _ d.1,?_⟩
    rcases d.2 with m | m | eq
    · exact .inr (.inl m)
    · exact .inl m
    exact .inr (.inr eq.symm)
  · intro A a
    exact e.small (B := A) (fun u mu v mv => (a u mu v mv).1)
  intro D A con ne clique touch
  obtain ⟨t,side,part⟩ : ∃ t, (∀ y ∈ A, y ∈ S ∨ f y = t) ∧ (half D S f t).Nonempty := by
    by_cases sub : A ⊆ S
    · obtain ⟨z,mz⟩ := ne
      exact ⟨f z,fun y my => .inl (sub my),z,mem_filter.mpr ⟨mz,.inr rfl⟩⟩
    obtain ⟨b,mb,off⟩ : ∃ b ∈ A, b ∉ S := by
      by_contra none
      exact sub fun b mb => Classical.byContradiction fun off => none ⟨b,mb,off⟩
    obtain ⟨z,mz,d⟩ := touch b mb
    exact ⟨f b,fun y my => (clique y my b mb).2.imp_right fun p => p.resolve_left off,
      z,mem_filter.mpr ⟨mz,d.2.imp_right fun p => p.resolve_left off⟩⟩
  have old : CliqueOn H A := fun u mu v mv => (clique u mu v mv).1
  obtain ⟨z,mz,fit⟩ := e.pivot (half_connected cl con) part old
    (fun b mb => half_touches cl con part (side b mb) (touch b mb))
  have same : ∀ u ∈ insert z A, u ∈ S ∨ f u = t := by
    intro u mu
    rcases mem_insert.mp mu with rfl | m
    · exact (mem_filter.mp mz).2
    exact side _ m
  refine ⟨z,(mem_filter.mp mz).1,fun u mu v mv => ⟨fit u mu v mv,?_⟩⟩
  exact or_iff_not_imp_left.mpr fun a => or_iff_not_imp_left.mpr fun b =>
    ((same u mu).resolve_left a).trans ((same v mv).resolve_left b).symm

end HasseJump.Frontier.Detour
