import URMIncTests

namespace URMForestLift.Reduction.Incidence
open Finset
variable {E V U W : Type} [LinearOrder E] [LinearOrder V]
    {g : Tree E V} {x y : V} {i : E} {f : V → U} {s : E → Prop} {w : E → W}

def other (g : Tree E V) (x : V) (i : E) :=
  if (g.ends i).1 = x then (g.ends i).2 else (g.ends i).1

omit [LinearOrder E] in
theorem around (hi : i ∈ incident g x) :
    g.ends i = (x,other g x i) ∨ g.ends i = (other g x i,x) := by
  have inc := (mem_filter.mp hi).2
  unfold other
  split
  · exact .inl (Prod.ext (by assumption) rfl)
  · exact .inr (Prod.ext rfl (inc.resolve_left (by assumption)))

omit [LinearOrder E] in
theorem away (hi : i ∈ incident g x) : other g x i ≠ x := by
  have d := distinct g i (mem_filter.mp hi).1
  rcases around hi with a|a <;> rw [a] at d
  · exact d.symm
  · exact d

def part (g : Tree E V) (w : E → W) (s : E → Prop) (f : V → U) :=
  net g.ends w (fun i => i ∈ g.edges ∧ s i) f

def whole (g : Tree E V) (w : E → W) (f : V → U) :=
  net g.ends w (fun i => i ∈ g.edges) f

omit [LinearOrder E] [LinearOrder V] in
theorem free_net {p : E → V × V} {z : U}
    (h : ∀ i, s i → f (p i).1 ≠ z ∧ f (p i).2 ≠ z) :
    Free (net p w s f) z := by
  rintro a b q ⟨i,hi,rfl,eq⟩
  have d := h i hi
  rcases eq with eq|eq <;> obtain ⟨ha,hb⟩ := Prod.ext_iff.mp eq
  · exact ⟨fun e => d.1 (ha.trans e),fun e => d.2 (hb.trans e)⟩
  · exact ⟨fun e => d.2 (hb.trans e),fun e => d.1 (ha.trans e)⟩

omit [LinearOrder E] [LinearOrder V] in
theorem Free.plus {F G : Net U W} {z} (h : Free F z) (k : Free G z) :
    Free (Incidence.plus F G) z := fun a b q e => e.elim (h a b q) (k a b q)

omit [LinearOrder E] [LinearOrder V] in
theorem part_free {z : U} (off : ∀ v ∈ g.vertices, f v ≠ z) :
    Free (part g w s f) z := by
  apply free_net
  exact fun i hi => ⟨off _ (g.inside i hi.1).1,off _ (g.inside i hi.1).2⟩

variable {G : Net U W} {B S ok : U → Prop} {t : W → Prop} {c : Paint U}

omit [LinearOrder E] in
theorem thin (inj : Function.Injective f) (off : Free G (f x))
    (size : (incident g x).card ≤ 2) :
    ¬ Fork (plus (part g w s f) G) S (f x) := by
  apply no_fork
  intro d
  let colors := (incident g x).image (fun j => d (f (other g x j)))
  have few : colors.card ≤ 2 := card_image_le.trans size
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, k ∉ colors := by
    by_contra! h
    have all : (univ : Finset (Fin 3)) ⊆ colors := fun j _ => h j
    have le := card_le_card all
    simp only [card_univ,Fintype.card_fin] at le
    omega
  refine ⟨k,?_⟩
  rintro a b q (⟨j,⟨hj,_⟩,rfl,eq⟩|ext)
  · have atX : a = f x ∨ b = f x → j ∈ incident g x := by
      intro hit
      apply mem_filter.mpr
      refine ⟨hj,?_⟩
      rcases eq with eq|eq <;> obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp eq
      · exact hit.imp (fun h => inj (e₁.trans h)) (fun h => inj (e₂.trans h))
      · exact hit.symm.imp (fun h => inj (e₁.trans h)) (fun h => inj (e₂.trans h))
    have use (hit : a = f x ∨ b = f x) :
        d (f (other g x j)) ≠ k ∧ (f (other g x j) = a ∨ f (other g x j) = b) := by
      have m := atX hit
      refine ⟨fun e => hk (mem_image.mpr ⟨j,m,e⟩),?_⟩
      rcases around m with u|u <;> rcases eq with eq|eq <;>
        simp only [u,Prod.map,Prod.swap,Prod.mk.injEq] at eq <;> tauto
    constructor
    · intro eq ne
      obtain ⟨miss,h⟩ := use (.inl eq)
      have e := h.resolve_left (fun a' => away (atX (.inl eq)) (inj (a'.trans eq)))
      rwa [e] at miss
    · intro eq ne
      obtain ⟨miss,h⟩ := use (.inr eq)
      have e := h.resolve_right (fun b' => away (atX (.inr eq)) (inj (b'.trans eq)))
      rwa [e] at miss
  · exact ⟨fun h => ((off a b q ext).1 h).elim,fun h => ((off a b q ext).2 h).elim⟩

variable [LinearOrder W]

theorem project_color (hi : i ∈ g.edges) (ends : g.ends i = (x,y) ∨ g.ends i = (y,x))
    (keep : s i) (best : ∀ j ∈ incident g x, w j ≤ w i)
    (onX : ok (f x)) (ht : Monotone t)
    (h : Legal (part g w s f) ok t c) :
    Legal (part (contract g i hi x y ends) w s f) ok t c := by
  have old := legal_net.mp h
  apply legal_net.mpr
  intro j hj a b q
  have mem : j ∈ g.edges := (mem_erase.mp hj.1).2
  have d := old j ⟨mem,hj.2⟩
  have follow (v : V) (ev : (g.ends j).1 = v ∨ (g.ends j).2 = v)
      (hv : ok (f (squash x y v))) : ok (f v) ∧ c (f (squash x y v)) = c (f v) := by
    by_cases e : v = x
    · subst v
      simp only [squash,if_pos rfl] at hv ⊢
      have step := old i ⟨hi,keep⟩
      have top : t (w i) := ht (best j (mem_filter.mpr ⟨mem,ev⟩)) q
      rcases ends with u|u <;> rw [u] at step
      · exact ⟨onX,(step onX hv top).symm⟩
      · exact ⟨onX,step hv onX top⟩
    · simp only [squash,if_neg e] at hv ⊢
      exact ⟨hv,rfl⟩
  obtain ⟨a',ea⟩ := follow _ (.inl rfl) a
  obtain ⟨b',eb⟩ := follow _ (.inr rfl) b
  exact ea.trans ((d a' b' q).trans eb.symm)

end URMForestLift.Reduction.Incidence
#print axioms URMForestLift.Reduction.Incidence.around
#print axioms URMForestLift.Reduction.Incidence.away
#print axioms URMForestLift.Reduction.Incidence.free_net
#print axioms URMForestLift.Reduction.Incidence.Free.plus
#print axioms URMForestLift.Reduction.Incidence.part_free
#print axioms URMForestLift.Reduction.Incidence.thin
#print axioms URMForestLift.Reduction.Incidence.project_color
