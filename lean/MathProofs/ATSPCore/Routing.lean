import MathProofs.ATSPCore.Physical

/-! Transport the port witness through a physical cover. A path can
be replaced freely as long as its required endpoints stay paired. -/
noncomputable section
namespace ATSPCore
open Finset Equiv
open scoped Classical
variable {V I : Type}

/-- Follow the successor only while in the indicated set of rows. -/
inductive Route (D : Finset V) (g : V → V) (s : V) : V → Prop
  | nil : Route D g s s
  | step {x} (p : Route D g s x) (hx : x ∈ D) : Route D g s (g x)

variable {D : Finset V} {g f : V → V} {x y z : V}

lemma Route.trans (p : Route D g x y) (q : Route D g y z) : Route D g x z := by
  induction q with
  | nil => exact p
  | step _ h ih => exact .step ih h

lemma Route.change (p : Route D g x y) (h : ∀ x ∈ D, f x = g x) : Route D f x y := by
  induction p with
  | nil => exact .nil
  | @step u _ hu ih => rw [← h u hu]; exact .step ih hu

lemma Route.compare (p : Route D g x y) (q : Route D g x z) :
    Route D g y z ∨ Route D g z y := by
  induction p generalizing z with
  | nil => exact .inl q
  | @step v _ hv ih =>
    rcases ih q with h|h
    · suffices aux : ∀ u, Route D g v u → u = v ∨ Route D g (g v) u by
        rcases aux z h with rfl|a
        · exact .inr (.step .nil hv)
        exact .inl a
      intro u hu
      induction hu with
      | nil => exact .inl rfl
      | step _ a b =>
        right
        rcases b with rfl|r
        · exact .nil
        exact .step r a
    exact .inr (.step h hv)

lemma Route.stop (p : Route D g x y) (h : x ∉ D) : x = y := by
  induction p with
  | nil => rfl
  | step _ hu ih => exact (h (ih.symm ▸ hu)).elim

lemma Route.unique (p : Route D g x y) (q : Route D g x z) (hy : y ∉ D) (hz : z ∉ D) :
    y = z := (p.compare q).elim (fun h => h.stop hy) (fun h => (h.stop hz).symm)

variable {P : Parts V} {m : V → Option I} {B C : Finset (V × V)} {i j : I}

/-- A link is visible to the matching if the only missing segment,
when one exists, has endpoints in B. -/
inductive Signal (P : Parts V) (m : V → Option I) (f : V → V)
    (B : Finset (V × V)) (i : I) : V → Prop
  | start {u} (hr : u ∈ P.R) (hi : m u = some i) (ha : f u ∈ P.R) :
    Signal P m f B i (f u)
  | jump {u t} (hr : u ∈ P.R) (hi : m u = some i) (pair : (f u,t) ∈ B)
      (ht : t ∈ P.R) : Signal P m f B i t
  | step {v} (s : Signal P m f B i v) (hm : m v = none) (ha : f v ∈ P.R) :
    Signal P m f B i (f v)

lemma Signal.inside (h : Signal P m f B i x) : x ∈ P.R := by
  cases h <;> assumption

lemma Signal.mono (h : Signal P m f B i x) (sub : B ⊆ C) : Signal P m f C i x := by
  induction h with
  | start a b c => exact .start a b c
  | jump a b c d => exact .jump a b (sub c) d
  | step _ b c ih => exact .step ih b c

def Forced (P : Parts V) (m : V → Option I) (f : V → V)
    (B : Finset (V × V)) (i j : I) := ∃ v, Signal P m f B i v ∧ m v = some j

variable [Fintype V] {N : Network V I} {σ : Perm V}

structure Cover (N : Network V I) (P : Parts V) (B : Finset (V × V)) (g : V → V) : Prop where
  bij : Bij g P.rows P.letters
  direct : ∀ x ∈ P.rows, N.direct x (g x)
  rooted : ∀ x ∈ P.rows, ∃ e ∈ P.exits, Route P.rows g e x
  pins : ∀ b ∈ B, Route P.rows g b.1 b.2

def Proper (P : Parts V) (B : Finset (V × V)) :=
  ∀ b ∈ B, b.1 ∈ P.exits ∧ b.2 ∈ P.sinks

lemma mem_rows : x ∈ P.rows ↔ x ∉ P.R := by simp [Parts.rows]
lemma mem_letters : x ∈ P.letters ↔ x ∉ P.U := by simp [Parts.letters]

omit [Fintype V] in
lemma Matching.column (h : Matching N P m σ) (x : V) : σ x ∈ P.U ↔ x ∈ P.R := by
  constructor
  · intro hu
    obtain ⟨v,a,b⟩ := h.bij.onto _ hu
    exact σ.injective b ▸ a
  exact h.bij.into x

theorem cover_of_tour (h : Matching N P m σ) (hv : N.valid m σ) (ht : Tour σ)
    (hn : P.R.Nonempty) (pins : ∀ b ∈ B, Route P.rows σ b.1 b.2) : Cover N P B σ := by
  have cross (x : V) : σ x ∈ P.letters ↔ x ∈ P.rows := by
    rw [mem_letters,mem_rows,h.column]
  refine ⟨⟨fun x => (cross x).mpr,fun _ _ _ _ e => σ.injective e,?_⟩,?_,?_,pins⟩
  · intro y hy
    obtain ⟨x,rfl⟩ := σ.surjective y
    exact ⟨x,(cross x).mp hy,rfl⟩
  · intro x hx
    have := hv x
    rw [h.marks _ (mem_rows.mp hx),Network.allowed] at this
    exact this
  intro x
  obtain ⟨u,hu⟩ := hn
  obtain ⟨k,rfl⟩ := tour_iff_reaches.mp ht u x
  induction k with
  | zero => exact fun h0 => (mem_rows.mp h0 hu).elim
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro hx
    by_cases hc : (σ^[k]) u ∈ P.R
    · exact ⟨_,mem_sdiff.mpr ⟨(h.column _).mpr hc,mem_rows.mp hx⟩,.nil⟩
    have hr := mem_rows.mpr hc
    obtain ⟨e,he,p⟩ := ih hr
    exact ⟨e,he,.step p hr⟩

def Arrives (m : V → Option I) (σ : Perm V) (x : V) (i : I) :=
  ∃ v, σ v = x ∧ Origin m σ v i

lemma Arrives.along (h : Matching N P m σ) (p : Route P.rows σ x y)
    (a : Arrives m σ x i) : Arrives m σ y i := by
  induction p with
  | nil => exact a
  | @step u _ hu ih =>
    obtain ⟨v,he,hv⟩ := ih
    exact ⟨u,rfl,he ▸ hv.next (he.symm ▸ h.marks u (mem_rows.mp hu))⟩

theorem forced_link (h : Matching N P m σ) (p : ∀ b ∈ B, Route P.rows σ b.1 b.2)
    (eq : ∀ x ∈ P.R, σ x = f x) (e : Forced P m f B i j) : Link m σ i j := by
  obtain ⟨v,s,hj⟩ := e
  have a : Arrives m σ v i := by
    clear hj
    induction s with
    | @start u hr hi _ => exact ⟨u,eq _ hr,.here hi⟩
    | @jump u t hr hi pair _ => exact Arrives.along h (p (f u,t) pair) ⟨u,eq _ hr,.here hi⟩
    | @step u s hm _ ih =>
      obtain ⟨r,he,hv⟩ := ih
      exact ⟨u,eq _ s.inside,he ▸ hv.next (he.symm ▸ hm)⟩
  obtain ⟨u,rfl,hu⟩ := a
  exact ⟨u,hu,hj⟩

end ATSPCore
