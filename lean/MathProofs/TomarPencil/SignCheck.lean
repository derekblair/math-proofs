import MathProofs.TomarPencil.SignProbe

/-! Refining a mask by a list of constant relations. Each terminal
group must fail one checked projection. The tape gives the index of
the projection, and carries no mathematical assumption. -/
namespace TomarPencil.Uniform.Sign
open Finset Mixed Cover

structure Test where
  keys : List Vec
  probes : List Probe
  tape : ℕ

def fetch (f : Vec → Eqn) : List Probe → ℕ → ℕ
  | [], _ => low 4096
  | q::_, 0 => hit f q
  | _::t, i+1 => fetch f t i

def tree (f : Vec → Eqn) (A : Test) : List Vec → ℕ → ℕ → Bool
  | [], m, i => m &&& fetch f A.probes (field A.tape 8 i) == 0
  | w::t, m, i =>
    let a := f w
    let g := tree f A t
    m == 0 || (decide (a.base = Vec.zero) &&
      g (m &&& mask a.rhs 0) (3*i) &&
      g (m &&& mask a.rhs 1) (3*i+1) &&
      g (m &&& mask a.rhs 2) (3*i+2))

def check (f : Vec → Eqn) (A : Test) (m : ℕ) := tree f A A.keys m 0

variable {f : Vec → Eqn} {m : ℕ} {v : Data} {A : Test}

theorem fetching (h : Available f v m) (l : List Probe) (i : ℕ) : m &&& fetch f l i ≠ 0 := by
  induction l generalizing i with
  | nil =>
    obtain ⟨n,b,_,t,_⟩ := h ⟨.zero,.zero,(0,0),0,0,0,0⟩
    exact fun d => disjoint_bit d t (low_bit.mpr b)
  | cons q l ih =>
    cases i with
    | zero =>
      obtain ⟨n,_,_,t,u⟩ := h q
      exact fun d => disjoint_bit d t u
    | succ i => exact ih i

theorem contradiction (h : Available f v m) (g : check f A m = true) : False := by
  suffices ∀ l i n, Available f v n → tree f A l n i = true → False from this _ 0 m h g
  intro l
  induction l with
  | nil =>
    intro i n u t
    exact fetching u _ _ (beq_iff_eq.mp t)
  | cons w l ih =>
    intro i n u t
    simp only [tree,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at t
    rcases t with e|⟨⟨⟨a,r⟩,s⟩,k⟩
    · obtain ⟨x,_,_,b,_⟩ := u ⟨.zero,.zero,(0,0),0,0,0,0⟩
      simp [e] at b
    have q := restrict u _ (fun _ b d => fixed b d a)
    rcases three ((f w).off.dot 36 v) with e|e|e <;> rw [e] at q
    · exact ih _ _ q r
    · exact ih _ _ q s
    exact ih _ _ q k

def localTags : Tags := fun p d => Vec.atom (4*number p + d.val)
def stuff (O : Tint) (i : ℕ) := O (point (i/4)) ⟨i%4,by omega⟩

theorem impossible {S : Paint} (g : check (relation S localTags) A (low 4096) = true) :
    ¬ Possible S := by
  rintro ⟨O,h⟩
  have e : O = values localTags (stuff O) := by
    funext p d
    rw [values,localTags,Vec.dot_atom _ _ _ (by unfold number; omega)]
    have u : ∀ p d, point ((4*number p + (d : Col).val)/4) = p ∧
        (⟨(4*number p + d.val)%4,by omega⟩ : Col) = d := by decide
    simp only [stuff,(u p d).1,(u p d).2]
  rw [e] at h
  exact contradiction (start h) g

/-- Prove an offset form zero or nonzero by rejecting the other case. -/
def condition (f : Vec → Eqn) (A : Test) (w : Vec) (nz : Bool) :=
  let r := f w
  let z := mask r.rhs 0
  decide (r.base = Vec.zero) && check f A (low 4096 &&& (if nz then z else cut (low 4096) z))

theorem constrained {S T w nz} (h : Full S (values T v)) (g : condition (relation S T) A w nz = true) :
    ((relation S T w).off.dot 36 v = 0 ↔ nz = false) := by
  simp only [condition,Bool.and_eq_true,decide_eq_true_eq] at g
  have u := start h
  generalize hf : relation S T = f' at *
  cases nz
  · refine iff_of_true ?_ rfl
    by_contra d
    refine contradiction (restrict u _ ?_) g.2
    intro n b r
    have x := (in_mask b _ _).mp (fixed b r g.1)
    exact cut_bit.mpr ⟨low_bit.mpr b,Bool.eq_false_iff.mpr fun a =>
      d (x.symm.trans ((in_mask b _ _).mp a))⟩
  refine iff_of_false ?_ (by decide)
  intro d
  refine contradiction (restrict u _ ?_) g.2
  intro n b r
  have x := fixed b r g.1
  rw [d] at x
  exact x

end TomarPencil.Uniform.Sign
