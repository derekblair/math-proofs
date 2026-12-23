import URMCompiler
import URMKotzig

namespace URMPortEncoding.Logic
open Automaton Query

/-- Atomic test for an ordered edge between two marked classes. -/
abbrev Link (L : Type) := {C : Type} → (C → Bool) → (C → Bool) → Automaton L C

variable {V L : Type}

def Reads (t : Term V L) (a : Link L) (R : V → V → Prop) :=
  ∀ {C : Type} (f g : C → Bool) (c : V → C),
    (a f g).final ((a f g).run c t) = true ↔
      ∃ x y, f (c x) = true ∧ g (c y) = true ∧ R x y

/-- Bits in scope are Y, X. A third bit tries to separate the
sources (or targets) of two crossing edges. -/
def left (b : Bool × Bool × Unit) := b.2.1 && b.1
def right (b : Bool × Bool × Unit) := b.2.1 && !b.1

def splitLeft (E : Link L) : Query L (Bool × Bool × Unit) :=
  .ex (.conj (.atom (E (fun b => left b.2 && b.1) (fun b => right b.2)))
    (.atom (E (fun b => left b.2 && !b.1) (fun b => right b.2))))

def splitRight (E : Link L) : Query L (Bool × Bool × Unit) :=
  .ex (.conj (.atom (E (fun b => left b.2) (fun b => right b.2 && b.1)))
    (.atom (E (fun b => left b.2) (fun b => right b.2 && !b.1))))

def cutQuery (E M : Link L) : Query L (Bool × Unit) :=
  .ex (.conj (.atom (M left right))
    (.conj (.neg (splitLeft E)) (.neg (splitRight E))))

/-- No nonempty closed set can lack a cut witness. The mate relation
is total, so M(X, all) also tests nonemptiness. -/
def bridgeQuery (E M : Link L) : Query L Unit :=
  .neg (.ex (.conj (.atom (M Prod.fst (fun _ => true)))
    (.conj (.neg (.atom (M Prod.fst (fun b => !b.1)))) (.neg (cutQuery E M)))))

variable {t : Term V L} {E M : Link L} {G : V → V → Prop} {p : V → V}

private theorem cut_spec (e : Reads t E G) (m : Reads t M (fun x y => p x = y))
    (adj : ∀ x, G x (p x)) (X : V → Bool) (closed : ∀ x, X x = true → X (p x) = true) :
    meaning t (cutQuery E M) (fun x => (X x,())) ↔
      ∃ Y : Set V, Y ⊆ {x | X x = true} ∧ ∃ u ∈ Y, p u ∉ Y ∧
        ∀ x ∈ Y, ∀ y ∉ Y, X y = true → G x y → x = u ∧ y = p u := by
  classical
  unfold Reads at e m
  simp only [cutQuery, splitLeft, splitRight, meaning, e, m, mark, left, right,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨Y,⟨u,v,hu,hv,rfl⟩,hl,hr⟩
    refine ⟨{x | X x = true ∧ Y x = true},fun _ h => h.1,u,hu,
      fun k => Bool.false_ne_true (hv.2.symm.trans k.2),?_⟩
    intro x hx y ny hy g
    have ry : X y = true ∧ Y y = false :=
      ⟨hy,by cases h : Y y with
          | false => rfl
          | true => exact (ny ⟨hy,h⟩).elim⟩
    refine ⟨?_,?_⟩
    · by_contra n
      exact hl ⟨fun z => decide (z = x),
        ⟨x,y,⟨hx,by simp⟩,ry,g⟩,⟨u,p u,⟨hu,by simp [Ne.symm n]⟩,hv,adj u⟩⟩
    · by_contra n
      exact hr ⟨fun z => decide (z = y),
        ⟨x,y,hx,⟨ry,by simp⟩,g⟩,⟨u,p u,hu,⟨hv,by simp [Ne.symm n]⟩,adj u⟩⟩
  · rintro ⟨Y,sub,u,hu,out,cross⟩
    have hp := closed u (sub hu)
    refine ⟨fun x => decide (x ∈ Y),⟨u,p u,⟨sub hu,by simp [hu]⟩,
      ⟨hp,by simp [out]⟩,rfl⟩,?_,?_⟩
    · rintro ⟨f,⟨x,y,⟨hx,fx⟩,hy,g⟩,⟨a,b,⟨ha,fa⟩,hb,k⟩⟩
      have i := cross x (of_decide_eq_true hx.2) y (of_decide_eq_false hy.2) hy.1 g
      have j := cross a (of_decide_eq_true ha.2) b (of_decide_eq_false hb.2) hb.1 k
      rw [i.1,← j.1,fa] at fx
      contradiction
    · rintro ⟨f,⟨x,y,hx,⟨hy,fy⟩,g⟩,⟨a,b,ha,⟨hb,fb⟩,k⟩⟩
      have i := cross x (of_decide_eq_true hx.2) y (of_decide_eq_false hy.2) hy.1 g
      have j := cross a (of_decide_eq_true ha.2) b (of_decide_eq_false hb.2) hb.1 k
      rw [i.2,← j.2,fb] at fy
      contradiction

theorem bridge_spec (e : Reads t E G) (m : Reads t M (fun x y => p x = y))
    (adj : ∀ x, G x (p x)) :
    meaning t (bridgeQuery E M) (fun _ => ()) ↔ Bridges G p := by
  classical
  have cut := cut_spec e m adj
  unfold Reads at m
  simp only [bridgeQuery,meaning,m,mark,Bool.not_eq_true']
  constructor
  · intro no X ne closed
    let b := fun x => decide (x ∈ X)
    have eq : {x | b x = true} = X := by ext; simp [b]
    have cl : ∀ x, b x = true → b (p x) = true :=
      fun x hx => decide_eq_true (closed x (of_decide_eq_true hx))
    have witness : meaning t (cutQuery E M) (fun x => (b x,())) := by
      by_contra bad
      obtain ⟨u,hu⟩ := ne
      apply no
      refine ⟨b,⟨u,p u,decide_eq_true hu,trivial,rfl⟩,?_,bad⟩
      rintro ⟨x,_,hx,hy,rfl⟩
      exact Bool.false_ne_true (hy.symm.trans (cl x hx))
    have k := (cut b cl).mp witness
    rw [← eq]
    exact k
  · rintro h ⟨b,⟨u,_,hu,_,_⟩,out,bad⟩
    have cl : ∀ x, b x = true → b (p x) = true := by
      intro x hx
      cases k : b (p x) with
      | true => rfl
      | false => exact (out ⟨x,p x,hx,k,rfl⟩).elim
    exact bad ((cut b cl).mpr (h {x | b x = true} ⟨u,hu⟩ cl))

theorem compiled_unique [Fintype V] [DecidableEq V] (ok : t.Valid)
    (e : Reads t E G) (m : Reads t M (fun x y => p x = y))
    (sym : ∀ ⦃x y⦄, G x y → G y x) (h : URMCliquePorts.IsMatching G p) :
    (bridgeQuery E M).compile.final ((bridgeQuery E M).compile.run (fun _ => ()) t) = true ↔
      UniqueMate G p :=
  (compile_spec t ok _ _).trans ((bridge_spec e m h.edge).trans
    ⟨unique_of_bridges h,fun k => bridges_of_unique k sym⟩)

end URMPortEncoding.Logic
