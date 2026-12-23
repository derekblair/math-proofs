import URMActive
import URMLinks

namespace URMPortEncoding.Logic
open Machine
open scoped Classical

variable {V L : Type}

/-- Base label, open flag, child side, instruction channel. -/
abbrev Paint (L : Type) := L × Bool × Bool × Bool

def readBit (b : Bool) : Channel (Paint L) :=
  fun R i j => R (i.1,i.2.1,i.2.2.1,b) j

def writeBoth (E M : Paint L → Paint L → Prop) (i j : Paint L) :=
  if i.2.2.2 then M (i.1,i.2.1,i.2.2.1,false) j else E (i.1,i.2.1,i.2.2.1,false) j

noncomputable def ink (p : V → V) (t : Term V L) (b : Bool) (x : V) : Paint L :=
  (t.label x,decide (p x ∉ t.support),b,false)

def Realizes (p : V → V) (t : Term V L) (b : Bool) (u : Term V (Paint L)) : Prop :=
  u.Valid ∧ u.support = t.support ∧
  (∀ x ∈ t.support, u.label x = ink p t b x) ∧
  (∀ x ∈ t.support, ∀ y ∈ t.support, relation (readBit false) u x y ↔ t.edge x y) ∧
  (∀ x ∈ t.support, ∀ y ∈ t.support, relation (readBit true) u x y ↔ p x = y ∧ x ≠ y)

private theorem factor {S : Set V} {a f : V → Paint L}
    (h : ∀ x ∈ S, ∀ y ∈ S, a x = a y → f x = f y) :
    ∃ g : Paint L → Paint L, ∀ x ∈ S, g (a x) = f x := by
  let P := fun i => ∃ x ∈ S, a x = i
  refine ⟨fun i => if k : P i then f k.choose else i,?_⟩
  intro x hx
  have k : P (a x) := ⟨x,hx,rfl⟩
  simp only [dite_eq_left k]
  exact h _ k.choose_spec.1 x hx k.choose_spec.2

private theorem ink_inj [DecidableEq V] [DecidableEq L] {p : V → V}
    (inv : Function.Involutive p) {t : Term V L} (ok : t.Valid) (s : Safe p t)
    {x y : V} (hx : x ∈ t.support) (hy : y ∈ t.support) {b : Bool}
    (e : ink p t b x = ink p t b y) (o : p x ∉ t.support) : x = y := by
  obtain ⟨_,h⟩ := tracked inv t ok s
  have oy : p y ∉ t.support := by
    have k := congrArg (fun i : Paint L => i.2.1) e
    simpa [ink,o] using k.symm
  exact h.1 ⟨hx,o⟩ ⟨hy,oy⟩ (congrArg Prod.fst e)

private theorem merge [DecidableEq V] [DecidableEq L] {p : V → V}
    (inv : Function.Involutive p) {l r : Term V L} (ok : (l.union r).Valid)
    (sl : Safe p l) (sr : Safe p r) {u v : Term V (Paint L)}
    (hu : Realizes p l false u) (hv : Realizes p r true v) (b : Bool) :
    ∃ w, Realizes p (l.union r) b w := by
  obtain ⟨ou,su,lu,eu,mu⟩ := hu
  obtain ⟨ov,sv,lv,ev,mv⟩ := hv
  rw [Term.Valid] at ok
  obtain ⟨d,ol,orr⟩ := ok
  let t := l.union r
  let z := u.union v
  have sz : z.support = t.support := by simp only [z,t,Term.support,su,sv]
  have left (x) (h : x ∈ l.support) : z.label x = ink p l false x := by
    simp [z,Term.label,su,h,lu x h]
  have right (x) (h : x ∈ r.support) : z.label x = ink p r true x := by
    simp [z,Term.label,su,Set.disjoint_right.mp d h,lv x h]
  have side (x) (hx : x ∈ t.support) : (z.label x).2.2.1 = true ↔ x ∈ r.support := by
    rcases hx with h|h
    · simp [left x h,ink,Set.disjoint_left.mp d h]
    · simp [right x h,ink,h]
  have zero (x) (hx : x ∈ t.support) : (z.label x).2.2.2 = false := by
    rcases hx with h|h
    · rw [left x h]; rfl
    · rw [right x h]; rfl
  have same (x) (hx : x ∈ t.support) (y) (hy : y ∈ t.support) (e : z.label x = z.label y) :
      t.label x = t.label y ∧ (p x ∉ t.support ∨ (x ∈ r.support ↔ p x ∉ r.support) → x = y) := by
    have k : x ∈ r.support ↔ y ∈ r.support := (side x hx).symm.trans (by rw [e]; exact side y hy)
    rcases hx with a|a
    · have n := Set.disjoint_left.mp d a
      have c : y ∈ l.support := Or.resolve_right hy (mt k.mpr n)
      rw [left x a,left y c] at e
      refine ⟨by simpa [t,Term.label,a,c] using
        (show l.label x = l.label y from congrArg Prod.fst e),ink_inj inv ol sl a c e ∘ ?_⟩
      rintro (h|h) f
      · exact h (Or.inl f)
      · exact n (h.mpr (Set.disjoint_left.mp d f))
    · have c := k.mp a
      rw [right x a,right y c] at e
      refine ⟨by simpa [t,Term.label,Set.disjoint_right.mp d a,Set.disjoint_right.mp d c] using
        (show r.label x = r.label y from congrArg Prod.fst e),ink_inj inv orr sr a c e ∘ ?_⟩
      exact fun h => h.elim (fun f g => f (Or.inr g)) (fun f => f.mp a)
  obtain ⟨g,hg⟩ := factor (S := t.support) (a := z.label) (f := ink p t b) (by
    intro x hx y hy e
    obtain ⟨k,f⟩ := same x hx y hy e
    by_cases i : p x ∈ t.support
    · by_cases j : p y ∈ t.support
      · simp [ink,i,j,k]
      · rw [(same y hy x hx e.symm).2 (Or.inl j)]
    · rw [f (Or.inl i)])
  let C := fun i j : Paint L => ∃ x ∈ t.support, ∃ y ∈ t.support,
    z.label x = i ∧ z.label y = j ∧ p x = y ∧ (x ∈ r.support ↔ y ∉ r.support)
  have cross (x) (hx : x ∈ t.support) (y) (hy : y ∈ t.support) :
      C (z.label x) (z.label y) ↔ p x = y ∧ (x ∈ r.support ↔ y ∉ r.support) := by
    constructor
    · rintro ⟨a,ha,c,hc,i,j,k,f⟩
      have ax := (same a ha x hx i).2 (Or.inr (by rw [k]; exact f))
      have cy := (same c hc y hy j).2 (Or.inr (by rw [← k,inv]; rw [k]; tauto))
      exact ax ▸ cy ▸ And.intro k f
    · exact fun h => ⟨x,hx,y,hy,rfl,rfl,h⟩
  refine ⟨(z.join (writeBoth (fun _ _ => False) C)).rename g,
    ?_,sz,hg,?_,?_⟩
  · exact ⟨by rw [su,sv]; exact d,ou,ov⟩
  · intro x hx y hy
    change (relation (readBit false) z x y ∨ False) ↔ _
    simp only [z,relation,su,sv,Term.edge,or_false]
    exact or_congr (and_congr_right fun i => and_congr_right fun j => eu x i y j)
      (and_congr_right fun i => and_congr_right fun j => ev x i y j)
  · intro x hx y hy
    have reset : ((z.label x).1,(z.label x).2.1,(z.label x).2.2.1,false) = z.label x :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (zero x hx).symm))
    change (relation (readBit true) z x y ∨ C _ (z.label y)) ↔ _
    rw [reset,cross x hx y hy]
    simp only [z,relation,su,sv]
    constructor
    · rintro ((⟨i,j,h⟩|⟨i,j,h⟩)|h)
      · exact (mu x i y j).mp h
      · exact (mv x i y j).mp h
      · exact ⟨h.1,fun eq => by have k := h.2; rw [eq] at k; tauto⟩
    · intro h
      rcases hx with i|i <;> rcases hy with j|j
      · exact Or.inl (Or.inl ⟨i,j,(mu x i y j).mpr h⟩)
      · exact Or.inr ⟨h.1,by simp [Set.disjoint_left.mp d i,j]⟩
      · exact Or.inr ⟨h.1,by simp [i,Set.disjoint_left.mp d j]⟩
      · exact Or.inl (Or.inr ⟨i,j,(mv x i y j).mpr h⟩)

theorem decorate [DecidableEq V] [DecidableEq L] {p : V → V}
    (inv : Function.Involutive p) (t : Term V L) (ok : t.Valid) (s : Safe p t)
    (b : Bool) : ∃ w, Realizes p t b w := by
  induction t generalizing b with
  | vertex x i =>
    refine ⟨.vertex x (ink p (.vertex x i) b x),trivial,rfl,?_,?_,?_⟩
    · intro y hy
      rw [show y = x from hy]; rfl
    · intros; exact Iff.rfl
    · intro y hy z hz
      simp [relation,show y = x from hy,show z = x from hz]
  | union l r il ir =>
    have h := ok
    rw [Term.Valid] at h
    obtain ⟨u,hu⟩ := il h.2.1 s.1 false
    obtain ⟨v,hv⟩ := ir h.2.2 s.2.1 true
    exact merge inv ok s.1 s.2.1 hu hv b
  | rename t f ih =>
    obtain ⟨u,o,h,k,e,m⟩ := ih ok s.1 b
    refine ⟨u.rename (fun i => (f i.1,i.2)),o,h,?_,e,m⟩
    intro x hx
    simp only [Term.label,Function.comp_apply,k x hx,ink,Term.support]
    rfl
  | join t R ih =>
    obtain ⟨u,o,h,k,e,m⟩ := ih ok s b
    refine ⟨u.join (writeBoth (fun i j => R i.1 j.1) (fun _ _ => False)),o,h,k,?_,?_⟩
    · intro x hx y hy
      change (relation (readBit false) u x y ∨ R (u.label x).1 (u.label y).1) ↔ _
      rw [e x hx y hy,k x hx,k y hy]; exact Iff.rfl
    · intro x hx y hy
      change (relation (readBit true) u x y ∨ False) ↔ _
      rw [or_false]; exact m x hx y hy

/-- Lift an all-active tracked matching to an input for the bridge automaton. -/
theorem decorated_test [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]
    (t : Term V L) (ok : t.Valid) (all : t.support = Set.univ)
    (sym : ∀ ⦃x y⦄, t.edge x y → t.edge y x)
    (p : V → V) (h : URMCliquePorts.IsMatching t.edge p) (s : Safe p t) :
    ∃ u : Term V (Paint L), Realizes p t false u ∧
      (let a := (bridgeQuery (links (readBit false)) (links (readBit true))).compile
       a.final (a.run (fun _ => ()) u) = true ↔ UniqueMate t.edge p) := by
  obtain ⟨u,hu⟩ := decorate h.inv t ok s false
  refine ⟨u,hu,?_⟩
  obtain ⟨o,su,_,e,m⟩ := hu
  have mem (x : V) : x ∈ t.support := by rw [all]; trivial
  have E : relation (readBit false) u = t.edge :=
    funext fun x => funext fun y => propext (e x (mem x) y (mem y))
  have M : relation (readBit true) u = fun x y => p x = y :=
    funext fun x => funext fun y => propext ((m x (mem x) y (mem y)).trans
      ⟨And.left, fun k => ⟨k,fun eq => h.ne x (k.trans eq.symm)⟩⟩)
  have test := channels_unique (readBit false) (readBit true) u o (su.trans all) p M
    (by rw [E]; exact sym) (by rw [E]; exact h)
  rw [E] at test
  exact test

end URMPortEncoding.Logic
