import URMActive

namespace URMPortEncoding.Machine
variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- Internal directed pairs, including loops on inactive leaves. -/
def ExactPairs (p : V → V) (t : Term V L) (d : Finset (V × V)) : Prop :=
  ∀ x y, (x,y) ∈ d ↔ x ∈ t.support ∧ y ∈ t.support ∧ p x = y

def available (t : Term V L) (d : Finset (V × V)) :=
  (table t).filter fun e => decide (e.1 ∉ d.image Prod.fst)

def connect (l r : Term V L) (a b : Finset (V × V)) (c : Finset (L × L)) :=
  ((available l a).flatMap fun u =>
    ((available r b).filter fun v => decide ((u.2,v.2) ∈ c)).map
      fun v => (u.1,v.1)).toFinset

variable {p : V → V} {l r : Term V L} {a b : Finset (V × V)}

omit [DecidableEq L] in
theorem available_spec (ok : l.Valid) (ha : ExactPairs p l a) (x : V) (i : L) :
    (x,i) ∈ available l a ↔ OpenAt p l.support x ∧ l.label x = i := by
  simp only [available,List.mem_filter,table_spec l ok,decide_eq_true_eq,Finset.mem_image]
  constructor
  · rintro ⟨⟨hx,e⟩,n⟩
    exact ⟨⟨hx,fun h => n ⟨(x,p x),(ha _ _).mpr ⟨hx,h,rfl⟩,rfl⟩⟩,e⟩
  · rintro ⟨⟨hx,n⟩,e⟩
    refine ⟨⟨hx,e⟩,?_⟩
    rintro ⟨⟨u,v⟩,h,eq⟩
    change u = x at eq
    subst u
    obtain ⟨_,hv,rfl⟩ := (ha _ _).mp h
    exact n hv

theorem connect_spec (inv : Function.Involutive p) (ok : (l.union r).Valid)
    (sl : Safe p l) (sr : Safe p r) (ha : ExactPairs p l a) (hb : ExactPairs p r b)
    (x y : V) : (x,y) ∈ connect l r a b (crossing p l r) ↔
      x ∈ l.support ∧ y ∈ r.support ∧ p x = y := by
  have valid := ok
  rw [Term.Valid] at valid
  obtain ⟨d,hl,hr⟩ := valid
  obtain ⟨_,tl⟩ := tracked inv l hl sl
  obtain ⟨_,tr⟩ := tracked inv r hr sr
  simp only [connect,List.mem_toFinset,List.mem_flatMap,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u,i⟩,hu,⟨v,j⟩,⟨hv,c⟩,e⟩
    change (u,v) = (x,y) at e
    cases e
    obtain ⟨ox,rfl⟩ := (available_spec hl ha x i).mp hu
    obtain ⟨oy,rfl⟩ := (available_spec hr hb y j).mp hv
    obtain ⟨w,hw,z,hz,h,ew,ez⟩ := (crossing_spec p l r ok _ _).mp c
    simp only [Term.label,ite_eq_left hw,ite_eq_right (Set.disjoint_right.mp d hz)] at ew ez
    have wu : w = x := tl.1 ⟨hw,by rw [h]; exact Set.disjoint_right.mp d hz⟩ ox ew
    have zv : z = y := tr.1 ⟨hz,by rw [← h,inv]; exact Set.disjoint_left.mp d hw⟩ oy ez
    exact ⟨ox.1,oy.1,wu ▸ zv ▸ h⟩
  · rintro ⟨hx,hy,h⟩
    exact ⟨(x,l.label x),(available_spec hl ha _ _).mpr
      ⟨⟨hx,by rw [h]; exact Set.disjoint_right.mp d hy⟩,rfl⟩,
      (y,r.label y),⟨(available_spec hr hb _ _).mpr
      ⟨⟨hy,by rw [← h,inv]; exact Set.disjoint_left.mp d hx⟩,rfl⟩,
      (crossing_spec p l r ok _ _).mpr ⟨x,hx,y,hy,h,by simp [Term.label,hx],
        by simp [Term.label,Set.disjoint_right.mp d hy]⟩⟩,rfl⟩

/-- A left-to-right cursor returns the unused suffix. Malformed inputs
require validation; the correctness theorem concerns encoded runs. -/
def endpoints (A : Finset V) : Term V L → List (Finset (L × L)) →
    Finset (V × V) × List (Finset (L × L))
  | .vertex x _, rs => (if x ∈ A then ∅ else {(x,x)},rs)
  | .rename t _, rs | .join t _, rs => endpoints A t rs
  | .union l r, rs =>
    let u := endpoints A l rs
    let v := endpoints A r u.2
    let e := connect l r u.1 v.1 (v.2.headD ∅)
    (u.1 ∪ v.1 ∪ e ∪ e.image Prod.swap,v.2.tail)

private theorem combine (a b c d e : Prop) :
    (((a ∧ c ∧ e) ∨ (b ∧ d ∧ e)) ∨ (a ∧ d ∧ e)) ∨ (b ∧ c ∧ e) ↔
    (a ∨ b) ∧ (c ∨ d) ∧ e := by tauto

theorem endpoints_spec (A : Finset V) (inv : Function.Involutive p)
    (fixed : ∀ x, p x = x ↔ x ∉ A) (t : Term V L) (ok : t.Valid) (s : Safe p t)
    (rs : List (Finset (L × L))) :
    ∃ d, endpoints A t (stream p t ++ rs) = (d,rs) ∧ ExactPairs p t d := by
  induction t generalizing rs with
  | vertex z i =>
    refine ⟨_,rfl,?_⟩
    intro x y
    by_cases h : z ∈ A
    · simp [h,Term.support]
      rintro rfl rfl e
      exact (fixed _).mp e h
    · simp [h,Term.support]
      rintro rfl rfl
      exact (fixed _).mpr h
  | join t R ih => exact ih ok s rs
  | rename t f ih => exact ih ok s.1 rs
  | union l r il ir =>
    have valid := ok
    rw [Term.Valid] at valid
    obtain ⟨a,ea,ha⟩ := il valid.2.1 s.1 (stream p r ++ crossing p l r :: rs)
    obtain ⟨b,eb,hb⟩ := ir valid.2.2 s.2.1 (crossing p l r :: rs)
    simp only [stream,List.append_assoc,List.singleton_append,endpoints,ea,eb,
      List.headD_cons,List.tail_cons]
    refine ⟨_,rfl,?_⟩
    intro x y
    let c := connect l r a b (crossing p l r)
    have swap : (x,y) ∈ c.image Prod.swap ↔ (y,x) ∈ c := by
      constructor
      · rintro h
        obtain ⟨⟨u,v⟩,e,k⟩ := Finset.mem_image.mp h
        change (v,u) = (x,y) at k
        cases k
        exact e
      · exact fun h => Finset.mem_image.mpr ⟨(y,x),h,rfl⟩
    have flip : p y = x ↔ p x = y := by
      constructor <;> intro e <;> rw [← e,inv]
    rw [Finset.mem_union,swap,Finset.mem_union,Finset.mem_union,ha x y,hb x y,
      connect_spec inv ok s.1 s.2.1 ha hb,connect_spec inv ok s.1 s.2.1 ha hb,flip,
      Term.support,Set.mem_union,Set.mem_union]
    exact combine _ _ _ _ _

end URMPortEncoding.Machine
