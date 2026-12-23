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

def instruction [DecidableEq L] (c : Finset (L × L)) (i j : Paint L) :=
  i.2.1 = true ∧ j.2.1 = true ∧ i.2.2.1 ≠ j.2.2.1 ∧
    (if i.2.2.1 then (j.1,i.1) else (i.1,j.1)) ∈ c

def finish [DecidableEq L] (c : Finset (L × L)) (b : Bool) (i : Paint L) : Paint L :=
  (i.1,i.2.1 && decide (i.1 ∉ c.image (if i.2.2.1 then Prod.snd else Prod.fst)),b,false)

def fuse [DecidableEq L] (u v : Term V (Paint L)) (c : Finset (L × L)) (b : Bool) :=
  ((u.union v).join (writeBoth (fun _ _ => False) (instruction c))).rename (finish c b)

def translate [DecidableEq V] [DecidableEq L] (A : Finset V) :
    Term V L → Bool → List (Finset (L × L)) → Term V (Paint L) × List (Finset (L × L))
  | .vertex x i,b,rs => (.vertex x (i,decide (x ∈ A),b,false),rs)
  | .rename t f,b,rs =>
    let u := translate A t b rs
    (u.1.rename (fun i => (f i.1,i.2)),u.2)
  | .join t R,b,rs =>
    let u := translate A t b rs
    (u.1.join (writeBoth (fun i j => R i.1 j.1) (fun _ _ => False)),u.2)
  | .union l r,b,rs =>
    let u := translate A l false rs
    let v := translate A r true u.2
    (fuse u.1 v.1 (v.2.headD ∅) b,v.2.tail)

private theorem merge [DecidableEq V] [DecidableEq L] {p : V → V}
    (inv : Function.Involutive p) {l r : Term V L} (ok : (l.union r).Valid)
    (sl : Safe p l) (sr : Safe p r) {u v : Term V (Paint L)}
    (hu : Realizes p l false u) (hv : Realizes p r true v) (b : Bool) :
    Realizes p (l.union r) b (fuse u v (crossing p l r) b) := by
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
  have zero (x) (hx : x ∈ t.support) : (z.label x).2.2.2 = false := by
    rcases hx with h|h
    · rw [left x h]; rfl
    · rw [right x h]; rfl
  let c := crossing p l r
  have recd (i j) : (i,j) ∈ c ↔ ∃ x ∈ l.support, ∃ y ∈ r.support,
      p x = y ∧ l.label x = i ∧ r.label y = j := by
    unfold c
    rw [crossing_spec p l r (by exact ⟨d,ol,orr⟩)]
    unfold Pairs
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    simp [Term.label,hx,Set.disjoint_right.mp d hy]
  have li {x a} (hx : x ∈ l.support) (ha : a ∈ l.support) (o : p x ∉ l.support)
      (k : p a ∈ r.support) (e : l.label a = l.label x) : x = a := by
    obtain ⟨_,h⟩ := tracked inv l ol sl
    exact h.1 ⟨hx,o⟩ ⟨ha,Set.disjoint_right.mp d k⟩ e.symm
  have ri {y a} (hy : y ∈ r.support) (ha : a ∈ r.support) (o : p y ∉ r.support)
      (k : p a ∈ l.support) (e : r.label a = r.label y) : y = a := by
    obtain ⟨_,h⟩ := tracked inv r orr sr
    exact h.1 ⟨hy,o⟩ ⟨ha,Set.disjoint_left.mp d k⟩ e.symm
  have hg (x) (hx : x ∈ t.support) : finish c b (z.label x) = ink p t b x := by
    rcases hx with h|h
    · rw [left x h]
      simp [-Finset.mem_image,finish,ink,t,Term.label,h,Term.support]
      rw [Bool.eq_iff_iff]
      simp [-Finset.mem_image]
      intro o
      constructor
      · intro n
        exact fun k => n (Finset.mem_image.mpr
          ⟨(l.label x,r.label (p x)),(recd _ _).mpr ⟨x,h,p x,k,rfl,rfl,rfl⟩,rfl⟩)
      · intro n
        intro k
        obtain ⟨⟨i,j⟩,e,f⟩ := Finset.mem_image.mp k
        obtain ⟨a,ha,_,ha',rfl,g,_⟩ := (recd _ _).mp e
        exact n ((li h ha o ha' (g.trans f)).symm ▸ ha')
    · rw [right x h]
      simp [-Finset.mem_image,finish,ink,t,Term.label,Set.disjoint_right.mp d h,Term.support]
      rw [Bool.eq_iff_iff]
      simp [-Finset.mem_image]
      constructor
      · rintro ⟨o,n⟩
        exact ⟨fun k => n (Finset.mem_image.mpr
          ⟨(l.label (p x),r.label x),(recd _ _).mpr ⟨p x,k,x,h,inv x,rfl,rfl⟩,rfl⟩),o⟩
      · rintro ⟨n,o⟩
        refine ⟨o,?_⟩
        intro k
        obtain ⟨⟨i,j⟩,e,f⟩ := Finset.mem_image.mp k
        obtain ⟨a,ha,_,ha',rfl,_,g⟩ := (recd _ _).mp e
        have k' : p (p a) ∈ l.support := by rw [inv]; exact ha
        exact n ((ri h ha' o k' (g.trans f)).symm ▸ k')
  have lr (x) (hx : x ∈ l.support) (y) (hy : y ∈ r.support) :
      instruction c (z.label x) (z.label y) ↔ p x = y := by
    simp [instruction,left x hx,right y hy,ink,recd]
    constructor
    · rintro ⟨o,q,a,ha,ha',e,f⟩
      have k : p (p a) ∈ l.support := by rw [inv]; exact ha
      exact (congrArg p (li hx ha o ha' e)).trans (ri hy ha' q k f).symm
    · rintro rfl
      exact ⟨Set.disjoint_right.mp d hy,by rw [inv]; exact Set.disjoint_left.mp d hx,
        x,hx,hy,rfl,rfl⟩
  have cross (x) (hx : x ∈ t.support) (y) (hy : y ∈ t.support) :
      instruction c (z.label x) (z.label y) ↔ p x = y ∧ (x ∈ r.support ↔ y ∉ r.support) := by
    rcases hx with i|i <;> rcases hy with j|j
    · simp [instruction,left x i,left y j,ink,Set.disjoint_left.mp d i,Set.disjoint_left.mp d j]
    · simp [lr x i y j,Set.disjoint_left.mp d i,j]
    · have flip : p x = y ↔ p y = x := by constructor <;> intro e <;> rw [← e,inv]
      rw [flip,← lr y j x i]
      simp [instruction,left y j,right x i,ink,i,Set.disjoint_left.mp d j]
      tauto
    · simp [instruction,right x i,right y j,ink,i,j]
  refine ⟨?_,sz,hg,?_,?_⟩
  · exact ⟨by rw [su,sv]; exact d,ou,ov⟩
  · intro x hx y hy
    change (relation (readBit false) z x y ∨ False) ↔ _
    simp only [z,relation,su,sv,Term.edge,or_false]
    exact or_congr (and_congr_right fun i => and_congr_right fun j => eu x i y j)
      (and_congr_right fun i => and_congr_right fun j => ev x i y j)
  · intro x hx y hy
    have reset : ((z.label x).1,(z.label x).2.1,(z.label x).2.2.1,false) = z.label x :=
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (zero x hx).symm))
    change (relation (readBit true) z x y ∨ instruction c _ (z.label y)) ↔ _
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

theorem translate_spec [DecidableEq V] [DecidableEq L] {p : V → V}
    (A : Finset V) (fixed : ∀ x, p x = x ↔ x ∉ A)
    (inv : Function.Involutive p) (t : Term V L) (ok : t.Valid) (s : Safe p t)
    (b : Bool) (rs : List (Finset (L × L))) :
    ∃ u, translate A t b (stream p t ++ rs) = (u,rs) ∧ Realizes p t b u := by
  induction t generalizing b rs with
  | vertex x i =>
    refine ⟨_,rfl,trivial,rfl,?_,?_,?_⟩
    · intro y hy
      rw [show y = x from hy]
      simp [ink,Term.label,Term.support,fixed]
    · intros; exact Iff.rfl
    · intro y hy z hz
      simp [relation,show y = x from hy,show z = x from hz]
  | union l r il ir =>
    have h := ok
    rw [Term.Valid] at h
    obtain ⟨u,eu,hu⟩ := il h.2.1 s.1 false (stream p r ++ crossing p l r :: rs)
    obtain ⟨v,ev,hv⟩ := ir h.2.2 s.2.1 true (crossing p l r :: rs)
    simp only [stream,List.append_assoc,List.singleton_append,translate,eu,ev,
      List.headD_cons,List.tail_cons]
    exact ⟨_,rfl,merge inv ok s.1 s.2.1 hu hv b⟩
  | rename t f ih =>
    obtain ⟨u,eq,o,h,k,e,m⟩ := ih ok s.1 b rs
    simp only [translate,stream,eq]
    refine ⟨_,rfl,o,h,?_,e,m⟩
    intro x hx
    simp only [Term.label,Function.comp_apply,k x hx,ink,Term.support]
    rfl
  | join t R ih =>
    obtain ⟨u,eq,o,h,k,e,m⟩ := ih ok s b rs
    simp only [translate,stream,eq]
    refine ⟨_,rfl,o,h,k,?_,?_⟩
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
    ∃ u : Term V (Paint L), translate Finset.univ t false (stream p t) = (u,[]) ∧ Realizes p t false u ∧
      (let a := (bridgeQuery (links (readBit false)) (links (readBit true))).compile
       a.final (a.run (fun _ => ()) u) = true ↔ UniqueMate t.edge p) := by
  obtain ⟨u,eq,hu⟩ := translate_spec Finset.univ (p := p) (by simp [h.ne]) h.inv t ok s false []
  rw [List.append_nil] at eq
  refine ⟨u,eq,hu,?_⟩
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
