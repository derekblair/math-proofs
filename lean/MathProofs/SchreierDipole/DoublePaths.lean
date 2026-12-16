import MathProofs.SchreierDipole.Bivariate

/-! Seven residues with marks 0,1,−2. A vertical edge at residue 0 or 1
is checked after applying U to both sides of its fiber equation. -/
namespace SchreierDipole.Double
open Affine

universe u

def Route {F : Type u} [AddCommGroup F] (s : Space F) (c i j : ℕ) (a b : F) : Prop :=
  match c with
  | 0 => j = i ∧ b = a
  | 1 => j = (i+1)%7 ∧ b = (if i = 6 then s.U a + (Poly.var 7).val s else a)
  | _+2 => j = (i+5)%7 ∧
      b = (if i < 2 then s.U.symm (s.V a) else s.V a) + (Poly.var i).val s

structure Diagram {S F : Type u} [AddCommGroup F] (s : Space F)
    (E : Vertex S → Vertex S → Prop) where
  site : ℕ → F → S
  sep : ∀ {i j a b}, i < 7 → j < 7 → site i a = site j b → i = j ∧ a = b
  symm : ∀ {p q}, E p q → E q p
  link : ∀ {i j a b}, i < 7 → ∀ c, Route s c i j a b → E (false,site i a) (true,site j b)

structure Bad where
  {F S : Type u}
  [fiber : AddCommGroup F]
  s : Space F
  E : Vertex S → Vertex S → Prop
  diagram : Diagram s E
  no : ¬Dyadic E

attribute [instance] Bad.fiber

structure Cell where
  right : Bool
  i : ℕ
  r : Poly

def link (c i j : ℕ) (a b : Poly) : Bool :=
  match c with
  | 0 => j == i && a.pack.agrees b.pack
  | 1 => j == (i+1)%7 && (if i == 6 then
      ((a.move 1 0).pack.plus (Poly.var 7).pack).agrees b.pack else a.pack.agrees b.pack)
  | _+2 =>
    let t := if i < 2 then 1 else 0
    j == (i+5)%7 && ((a.move 0 1).pack.plus ((Poly.var i).move t 0).pack).agrees
      (b.move t 0).pack

def near (p q : Cell) : Bool :=
  let c := fun i j => if j == i then 0 else if j == (i+1)%7 then 1 else 2
  p.right != q.right && if p.right then link (c q.i p.i) q.i p.i q.r p.r
    else link (c p.i q.i) p.i q.i p.r q.r

def chain (z : Cell) : List Cell → Bool
  | [] => true
  | [p] => decide (p.i < 7) && near p z
  | p::q::l => decide (p.i < 7) && near p q && chain z (q::l)

variable {F S : Type u} [AddCommGroup F] {s : Space F} {E : Vertex S → Vertex S → Prop}

theorem link_sound (s : Space F) {c i j : ℕ} {a b : Poly} (h : link c i j a b) :
    Route s c i j (a.val s) (b.val s) := by
  match c with
  | 0 =>
    simp only [link,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨h.1,((a.valid s).eq (b.valid s) h.2).symm⟩
  | 1 =>
    simp only [link,Bool.and_eq_true,beq_iff_eq] at h
    refine ⟨h.1,?_⟩
    split at h
    · rename_i e
      simp only [e,ite_true]
      have he := (((a.move 1 0).valid s).plus ((Poly.var 7).valid s)).eq (b.valid s) h.2
      simpa [one_nsmul,Space.shift] using he.symm
    · rename_i e
      simp only [e,ite_false]
      exact ((a.valid s).eq (b.valid s) h.2).symm
  | _+2 =>
    simp only [link,Bool.and_eq_true,beq_iff_eq] at h
    let t := if i < 2 then 1 else 0
    have e := (((a.move 0 1).valid s).plus (((Poly.var i).move t 0).valid s)).eq
      ((b.move t 0).valid s) h.2
    refine ⟨h.1,?_⟩
    by_cases hi : i < 2
    · apply s.U.injective
      simpa [one_nsmul,Space.shift,hi,t,map_add] using e.symm
    · simpa [one_nsmul,Space.shift,hi,t] using e.symm

variable (w : Diagram s E)
def read (p : Cell) : Vertex S := (p.right,w.site p.i (p.r.val s))

theorem near_sound {p q : Cell} (hi : p.i < 7) (hj : q.i < 7)
    (h : near p q) : E (read w p) (read w q) := by
  obtain ⟨_|_,i,a⟩ := p <;> obtain ⟨_|_,j,b⟩ := q <;> simp only [near] at h
  · contradiction
  · exact w.link hi _ (link_sound s (Bool.and_eq_true_iff.mp h).2)
  · exact w.symm (w.link hj _ (link_sound s (Bool.and_eq_true_iff.mp h).2))
  · contradiction

theorem bounds {z : Cell} {l : List Cell} (h : chain z l) : ∀ p ∈ l, p.i < 7 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    cases l with
    | nil => simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h;simpa using h.1
    | cons q l =>
      simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
      exact List.forall_mem_cons.mpr ⟨h.1.1,ih h.2⟩

theorem walk {z p : Cell} {l : List Cell} (hz : z.i < 7) (h : chain z (p::l)) :
    Walk E (read w p) ((p::l).map (read w)) (read w z) := by
  induction l generalizing p with
  | nil =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .cons (near_sound w h.1 hz h.2) (.nil _)
  | cons q l ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .cons (near_sound w h.1.1 (bounds h.2 q List.mem_cons_self) h.1.2) (ih h.2)

end SchreierDipole.Double
