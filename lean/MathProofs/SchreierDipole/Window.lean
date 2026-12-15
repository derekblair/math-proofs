import MathProofs.SchreierDipole.Polynomials

/-! Finite windows of an affine graph. Coordinates may be in
an infinite abelian group. Number the sites of the second row 3,4,5.
The offset indices start at 96 to allow twelve inverse translates. -/
namespace SchreierDipole.Affine

inductive Shape where
  | line | rise | band | rail | slit

namespace Shape

def allowed : Shape → Bool → ℕ → Bool
  | slit, _, i => i < 2
  | rail, _, i => i < 4
  | line, _, i => i < 3
  | rise, false, i => i < 5
  | rise, true, i => 1 ≤ i && i < 6
  | band, _, i => i < 6

def horizontal : Shape → ℕ → ℕ
  | rail, i => i+2
  | _, i => i+1

def east : Shape → ℕ → Bool
  | slit, i => i == 0
  | rail, i => i < 2
  | band, i => i != 2
  | _, _ => true

def dark : Shape → ℕ → Bool
  | rail, i => i == 1
  | _, _ => false

def lamps : Shape → ℕ
  | slit => 2
  | rail => 4
  | line => 3
  | rise => 4
  | band => 6

def dest : Shape → ℕ → ℕ
  | rail, i => if i % 2 == 0 then i+1 else i-1
  | slit, i => i
  | line, i => i
  | rise, i => i+2
  | band, i => if i < 3 then i+3 else i-3

def twist : Shape → ℕ → Bool
  | rail, i => i % 2 == 0
  | band, i => 3 ≤ i
  | _, _ => true

def targets : Shape → List Row
  | slit => [⟨[0],[]⟩,⟨[1],[]⟩,⟨[0,0],[1]⟩,⟨[1,1],[0]⟩]
  | rail => [⟨[0],[]⟩,⟨[2,3],[]⟩]
  | line => [⟨[0],[]⟩,⟨[1],[]⟩,⟨[2],[]⟩]
  | rise => [⟨[0,2],[1]⟩,⟨[1,3],[2]⟩,⟨[0],[]⟩,⟨[1],[]⟩,⟨[2],[]⟩,⟨[3],[]⟩]
  | band => [⟨[0,3],[]⟩,⟨[1,4],[]⟩,⟨[2,5],[]⟩]

end Shape

universe u
variable {S F : Type u} [AddCommGroup F] {E : Vertex S → Vertex S → Prop} {d : Shape}

structure Window (E : Vertex S → Vertex S → Prop) (d : Shape) (v : Values F) where
  site : ℕ → F → S
  sep : ∀ {b i j a c}, d.allowed b i → d.allowed b j →
    site i a = site j c → i = j ∧ a = c
  symm : ∀ {a b}, E a b → E b a
  stay : ∀ i a, E (false, site i a) (true, site i a)
  east : ∀ i a, d.east i → E (false, site i a) (true, site (d.horizontal i) a)
  up : ∀ i a, i < d.lamps → E (false, site i a)
    (true, site (d.dest i) ((if d.twist i then v.T a else a) + (if d.dark i then 0 else v.f (96+i))))

/-- A putative counterexample. The projection only needs invariance
and the nonvanishing tests. -/
structure Bad (d : Shape) where
  {F S Q : Type u}
  [fiber : AddCommGroup F]
  [groupQ : AddCommGroup Q]
  v : Values F
  π : F →+ Q
  inv : ∀ a, π (v.T a) = π a
  avoid : ∀ r ∈ d.targets, π (r.val v.f) ≠ 0
  E : Vertex S → Vertex S → Prop
  w : Window E d v
  no : ¬Dyadic E

attribute [instance] Bad.fiber Bad.groupQ

structure Point where
  right : Bool
  site : ℕ
  row : Row

namespace Point

def link (d : Shape) (i j : ℕ) (a b : Pack) : Bool :=
  ((i == j || (d.east i && d.horizontal i == j)) && a.agrees b) ||
  (decide (i < d.lamps) && d.dest i == j &&
    ((if d.twist i then a.shift 8 else a).plus (if d.dark i then .zero else .atom (96+i))).agrees b)

def check (d : Shape) (p q : Point) : Bool :=
  p.right != q.right && if p.right then link d q.site p.site q.row.pack p.row.pack
    else link d p.site q.site p.row.pack q.row.pack

def path (d : Shape) (last : Point) : List Point → Bool
  | [] => true
  | [p] => d.allowed p.right p.site && check d p last
  | p :: q :: l => d.allowed p.right p.site && check d p q && path d last (q :: l)

variable {v : Values F} (w : Window E d v)

def read (p : Point) : Vertex S := (p.right, w.site p.site (p.row.val v.f))

theorem link_sound {i j : ℕ} {a b : Row} (h : link d i j a.pack b.pack) :
    E (false, w.site i (a.val v.f)) (true, w.site j (b.val v.f)) := by
  simp only [link, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨e,ha⟩ | ⟨⟨hl,rfl⟩,hb⟩
  · rw [← (a.valid v.f).eq (b.valid _) ha]
    rcases e with rfl | ⟨he,rfl⟩
    · exact w.stay _ _
    · exact w.east _ _ he
  · have ht : Pack.Valid v.f (if d.twist i then a.pack.shift 8 else a.pack)
        (if d.twist i then v.T (a.val v.f) else a.val v.f) := by
      split
      · exact (a.valid _).shift 8 v.T v.step
      · exact a.valid _
    have hv : Pack.Valid v.f (if d.dark i then .zero else .atom (96+i))
        (if d.dark i then 0 else v.f (96+i)) := by
      split
      · exact Pack.valid_zero
      · exact Pack.valid_atom _
    rw [← (ht.plus hv).eq (b.valid _) hb]
    exact w.up _ _ hl

theorem check_sound {p q : Point} (h : check d p q) : E (p.read w) (q.read w) := by
  obtain ⟨_|_,i,a⟩ := p <;> obtain ⟨_|_,j,b⟩ := q <;> simp [check] at h
  · exact link_sound w h
  · exact w.symm (link_sound w h)

theorem walk {p z : Point} {l : List Point} (h : path d z (p::l)) :
    Walk E (p.read w) ((p::l).map (read w)) (z.read w) := by
  induction l generalizing p with
  | nil =>
    simp only [path, Bool.and_eq_true] at h
    exact .cons (check_sound w h.2) (.nil _)
  | cons q l ih =>
    simp only [path, Bool.and_eq_true] at h
    exact .cons (check_sound w h.1.2) (ih h.2)

theorem allowed {z : Point} {l : List Point} (h : path d z l) :
    ∀ p ∈ l, d.allowed p.right p.site := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases l with
    | nil => simpa using (Bool.and_eq_true_iff.mp (show _ && _ = true from h)).1
    | cons q l =>
      simp only [path, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨h.1.1, ih h.2⟩

end Point
end SchreierDipole.Affine
