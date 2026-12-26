import URMTransitions

namespace URMPortEncoding.Machine
variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- The leaf table is computed without deciding propositions about graph edges. -/
def table : Term V L → List (V × L)
  | .vertex x i => [(x,i)]
  | .union l r => table l ++ table r
  | .rename t f => (table t).map fun e => (e.1, f e.2)
  | .join t _ => table t

omit [DecidableEq V] [DecidableEq L] in
theorem table_spec (t : Term V L) (ok : t.Valid) (x : V) (i : L) :
    (x,i) ∈ table t ↔ x ∈ t.support ∧ t.label x = i := by
  induction t generalizing i with
  | vertex w j => simp [table, Term.support, Term.label, eq_comm]
  | join t R ih => simpa only [table, Term.support, Term.label] using ih ok i
  | rename t f ih =>
    simp only [table, List.mem_map, Term.support, Term.label, Function.comp_apply]
    constructor
    · rintro ⟨⟨y,j⟩,h,e⟩
      change (y,f j) = (x,i) at e
      cases e
      obtain ⟨hy,hj⟩ := (ih ok j).mp h
      exact ⟨hy,congrArg f hj⟩
    · rintro ⟨hx,rfl⟩
      exact ⟨(x,t.label x),(ih ok _).mpr ⟨hx,rfl⟩,rfl⟩
  | union l r il ir =>
    rw [Term.Valid] at ok
    simp only [table, List.mem_append, il ok.2.1, ir ok.2.2, Term.support, Term.label,
      Set.mem_union]
    by_cases h : x ∈ l.support
    · simp [h, Set.disjoint_left.mp ok.1 h]
    · simp [h]

def crossing (p : V → V) (l r : Term V L) : Finset (L × L) :=
  ((table l).flatMap fun a =>
    ((table r).filter fun b => decide (p a.1 = b.1)).map fun b => (a.2,b.2)).toFinset

theorem crossing_spec (p : V → V) (l r : Term V L) (ok : (l.union r).Valid)
    (i j : L) : (i,j) ∈ crossing p l r ↔
      Pairs p l.support r.support (l.union r).label (l.union r).label i j := by
  rw [Term.Valid] at ok
  simp only [crossing, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,a⟩,hx,⟨y,b⟩,⟨hy,e⟩,eq⟩
    change (a,b) = (i,j) at eq
    cases eq
    obtain ⟨u,v⟩ := (table_spec l ok.2.1 x i).mp hx
    obtain ⟨w,z⟩ := (table_spec r ok.2.2 y j).mp hy
    exact ⟨x,u,y,w,e,by simp [Term.label,u,v],
      by simp [Term.label,Set.disjoint_right.mp ok.1 w,z]⟩
  · rintro ⟨x,hx,y,hy,e,rfl,rfl⟩
    exact ⟨(x,l.label x),(table_spec l ok.2.1 _ _).mpr ⟨hx,rfl⟩,
      (y,r.label y),⟨(table_spec r ok.2.2 _ _).mpr ⟨hy,rfl⟩,e⟩,
      by simp [Term.label,hx,Set.disjoint_right.mp ok.1 hy]⟩

/-- Fixed points represent inactive vertices. A candidate involution is supplied. -/
def evaluate (p : V → V) : Term V L → Option (Finset L)
  | .vertex x i => some (if p x = x then ∅ else {i})
  | .join t _ => evaluate p t
  | .rename t f => (evaluate p t).bind fun s => rename s f
  | .union l r => (evaluate p l).bind fun s =>
      (evaluate p r).bind fun t => fork s t (crossing p l r)

omit [DecidableEq V] [DecidableEq L] in
theorem transport {p : V → V} {A : Set V} {a b : V → L} {s : Finset L}
    (h : Tracks p A a s) (e : ∀ x ∈ A, b x = a x) : Tracks p A b s := by
  constructor
  · intro x hx y hy eq
    exact h.1 hx hy ((e x hx.1).symm.trans (eq.trans (e y hy.1)))
  · intro i
    rw [h.2]
    exact exists_congr fun x => and_congr_right fun hx => by rw [e x hx.1]

theorem evaluate_sound (p : V → V) (inv : Function.Involutive p) (t : Term V L)
    (ok : t.Valid) (w : Finset L) (out : evaluate p t = some w) :
    Tracks p t.support t.label w := by
  induction t generalizing w with
  | vertex x i =>
    rw [evaluate] at out
    cases out
    constructor
    · intro y hy z hz _
      exact (show y = x from hy.1).trans (show z = x from hz.1).symm
    · intro j
      by_cases h : p x = x
      · simp [Term.support, Term.label, OpenAt, h]
      · simp [Term.support, Term.label, OpenAt, h, Ne.symm h, eq_comm]
  | join t R ih =>
    simpa only [Term.support, Term.label] using ih ok w (by simpa only [evaluate] using out)
  | rename t f ih =>
    rw [evaluate, Option.bind_eq_some_iff] at out
    obtain ⟨s,hs,e⟩ := out
    exact (rename_spec (ih ok s hs) f w).mp e
  | union l r il ir =>
    have recs := crossing_spec p l r ok
    rw [Term.Valid] at ok
    rw [evaluate, Option.bind_eq_some_iff] at out
    obtain ⟨s,hs,e⟩ := out
    rw [Option.bind_eq_some_iff] at e
    obtain ⟨u,hu,he⟩ := e
    have hl : Tracks p l.support (l.union r).label s :=
      transport (il ok.2.1 s hs) fun x hx => by simp [Term.label,hx]
    have hr : Tracks p r.support (l.union r).label u :=
      transport (ir ok.2.2 u hu) fun x hx =>
        by simp [Term.label,Set.disjoint_right.mp ok.1 hx]
    exact (fork_spec hl hr ok.1 inv _ recs w).mp he

/-- Every node admits a finite tracking state. The leaf condition is automatic. -/
def Trackable (p : V → V) (t : Term V L) :=
  ∃ s : Finset L, Tracks p t.support t.label s

def Safe (p : V → V) : Term V L → Prop
  | .vertex _ _ => True
  | .join t _ => Safe p t
  | .rename t f => Safe p t ∧ Trackable p (t.rename f)
  | .union l r => Safe p l ∧ Safe p r ∧ Trackable p (l.union r)

theorem evaluate_complete (p : V → V) (inv : Function.Involutive p) (t : Term V L)
    (ok : t.Valid) (safe : Safe p t) : ∃ w, evaluate p t = some w := by
  induction t with
  | vertex x i => rw [evaluate]; exact ⟨_,rfl⟩
  | join t R ih => rw [evaluate]; exact ih ok safe
  | rename t f ih =>
    rw [Safe] at safe
    obtain ⟨u,hu⟩ := ih ok safe.1
    obtain ⟨w,hw⟩ := safe.2
    refine ⟨w,?_⟩
    rw [evaluate,hu]
    exact (rename_spec (evaluate_sound p inv t ok u hu) f w).mpr hw
  | union l r il ir =>
    have recs := crossing_spec p l r ok
    rw [Term.Valid] at ok
    rw [Safe] at safe
    obtain ⟨u,hu⟩ := il ok.2.1 safe.1
    obtain ⟨v,hv⟩ := ir ok.2.2 safe.2.1
    obtain ⟨w,hw⟩ := safe.2.2
    have hl : Tracks p l.support (l.union r).label u :=
      transport (evaluate_sound p inv l ok.2.1 u hu) fun x hx => by simp [Term.label,hx]
    have hr : Tracks p r.support (l.union r).label v :=
      transport (evaluate_sound p inv r ok.2.2 v hv) fun x hx =>
        by simp [Term.label,Set.disjoint_right.mp ok.1 hx]
    refine ⟨w,?_⟩
    rw [evaluate,hu,hv]
    exact (fork_spec hl hr ok.1 inv _ recs w).mpr hw

end URMPortEncoding.Machine
