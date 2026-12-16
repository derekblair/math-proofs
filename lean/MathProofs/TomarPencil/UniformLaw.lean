import MathProofs.TomarPencil.ChartLatin

/-! The same ternary coordinates describe a cell of the array and the
points of an affine column. The first two coordinates are prescribed. -/
namespace TomarPencil.Uniform
open Finset Mixed

abbrev Col := Fin 4
abbrev Cell := Ix × Ix
abbrev Row := Cell × Cell

theorem four (c : Col) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 :=
  (by decide : ∀ i : Col, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) c

def form (c : Col) (z : Cell) : Ix :=
  if c = 0 then z.1 else if c = 1 then z.2 else if c = 2 then z.2 + z.1 else z.2 + 2*z.1

def act (s : Bool) (x : Ix) : Ix := if s then x else 2*x

structure Law where
  u : Bool
  w : Bool
  x : Bool
  q : Ix
  r : Ix
  deriving DecidableEq

def Law.digit (f : Law) (c : Col) (z : Cell) : Ix :=
  if c = 0 then z.1 else if c = 1 then z.2 else
  if c = 2 then act f.w (z.2 + act f.u z.1) + f.q
  else act f.x (z.2 + act (!f.u) z.1) + f.r

set_option maxHeartbeats 4000000 in
theorem latin_rule {f : Ix → Ix → Ix} (h : LatinMap f) :
    ∃ u w q, ∀ a b, f a b = act w (b + act u a) + q := by
  obtain ⟨r,k,e⟩ := affine h.latin
  have all : rules.all (fun s => decide (∃ u w : Bool, ∃ q : Ix, ∀ a b : Ix,
      read3 (read3 (sheet s) a) b = (act w (b + act u a) + q).val)) = true := by
    decide +kernel
  obtain ⟨u,w,q,g⟩ := of_decide_eq_true (List.all_eq_true.mp all r (Rule.mem k))
  refine ⟨u,w,q,fun a b => Fin.ext ?_⟩
  specialize g a b
  rw [← e] at g
  simpa only [labelsOf,read_arr,vec] using g

/-- Two independent Latin entries must have opposite ratios of
coefficients. Otherwise (0,0) and (1,-u) agree in both entries. -/
theorem law {f g : Ix → Ix → Ix} (h : LatinMap f) (k : LatinMap g)
    (pair : ∀ a b i j, f a b = f i j → g a b = g i j → a = i) :
    ∃ p : Law, ∀ a b, f a b = p.digit 2 (a,b) ∧ g a b = p.digit 3 (a,b) := by
  obtain ⟨u,w,q,m⟩ := latin_rule h
  obtain ⟨v,x,r,n⟩ := latin_rule k
  have ne : v ≠ u := by
    rintro rfl
    have eq : (0 : Ix) + act v 0 = act v 2 + act v 1 := by cases v <;> decide
    have := pair 0 0 1 (act v 2) (by rw [m,m,eq]) (by rw [n,n,eq])
    contradiction
  have e : v = !u := by cases u <;> cases v <;> first | rfl | contradiction
  subst v
  exact ⟨⟨u,w,x,q,r⟩,fun a b => ⟨m a b,n a b⟩⟩

def Law.perm (p : Law) (c : Col) (i : Ix) : Ix :=
  if c = 0 then i else if c = 1 then act p.u i else
  if c = 2 then act p.w (act p.u i) + p.q else act p.x (act p.u i) + p.r

theorem Law.change (p : Law) (c : Col) (z : Cell) :
    p.digit c (z.1,act p.u z.2) = p.perm c (form c z) := by
  have a : ∀ (u : Bool) (i j : Ix), act u j + act u i = act u (j+i) := by decide
  have b : ∀ (u : Bool) (i j : Ix), act u j + act (!u) i = act u (j+2*i) := by decide
  rcases four c with rfl|rfl|rfl|rfl
  · rfl
  · rfl
  · exact congrArg (fun t => act p.w t + p.q) (a _ _ _)
  exact congrArg (fun t => act p.x t + p.r) (b _ _ _)

theorem Law.injective (p : Law) (c : Col) : Function.Injective (p.perm c) := by
  have a : ∀ (u : Bool) (i j : Ix), act u i = act u j → i = j := by decide
  have b : ∀ (u : Bool) (i j k : Ix), act u i + k = act u j + k → i = j := by decide
  intro i j e
  unfold perm at e
  split_ifs at e
  · exact e
  · exact a _ _ _ e
  · exact a _ _ _ (b _ _ _ _ e)
  exact a _ _ _ (b _ _ _ _ e)

variable {α : Type*}

structure Net (A : Finset α) where
  atCol : Col → α → Ix
  separate : ∀ c d, c ≠ d → ∀ x ∈ A, ∀ y ∈ A,
    atCol c x = atCol c y → atCol d x = atCol d y → x = y

theorem Net.read {A : Finset α} (f : Net A) (n : A.card = 9) :
    ∃ g : Cell → α, ∃ p : Law, (∀ z, g z ∈ A) ∧
      ∀ c z, f.atCol c (g z) = p.digit c z := by
  let b (x) := (f.atCol 0 x, f.atCol 1 x)
  have inj : Set.InjOn b A := fun _ i _ j e =>
    f.separate 0 1 (by decide) _ i _ j (congrArg Prod.fst e) (congrArg Prod.snd e)
  have all : A.image b = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [card_image_iff.mpr inj,n]; decide)
  have ex (z : Cell) : ∃ x ∈ A, b x = z :=
    mem_image.mp (show z ∈ A.image b by rw [all]; exact mem_univ _)
  choose g sub coord using ex
  have one (z) : f.atCol 0 (g z) = z.1 := congrArg Prod.fst (coord z)
  have two (z) : f.atCol 1 (g z) = z.2 := congrArg Prod.snd (coord z)
  let t (c) (a b : Ix) := f.atCol c (g (a,b))
  have latin (c) (i : c ≠ 0) (j : c ≠ 1) : LatinMap (t c) := by
    constructor
    · intro a x y e
      have s := f.separate c 0 i _ (sub (a,x)) _ (sub (a,y)) e (by rw [one,one])
      exact (two (a,x)).symm.trans (s ▸ two (a,y))
    intro a x y e
    have s := f.separate c 1 j _ (sub (x,a)) _ (sub (y,a)) e (by rw [two,two])
    exact (one (x,a)).symm.trans (s ▸ one (y,a))
  obtain ⟨p,h⟩ := law (latin 2 (by decide) (by decide)) (latin 3 (by decide) (by decide))
    (fun a b i j e k => (one (a,b)).symm.trans
      ((congrArg (f.atCol 0) (f.separate 2 3 (by decide) _ (sub (a,b)) _ (sub (i,j)) e k)).trans
        (one (i,j))))
  refine ⟨g,p,sub,?_⟩
  rintro c ⟨a,b⟩
  rcases four c with rfl|rfl|rfl|rfl
  · exact one _
  · exact two _
  · exact (h a b).1
  exact (h a b).2

end TomarPencil.Uniform
