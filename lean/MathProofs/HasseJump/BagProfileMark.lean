import MathProofs.HasseJump.BagProfileMarkCut
import MathProofs.HasseJump.BagProfileReduce

/-! # Introducing a vertex on one retained path

The mask of old boundary names is constant. Of the remaining room
`k`, one place is reserved at each marked position. An empty initial
or final piece records contact with the preceding or following group.
Both contacts are preserved exactly when pulling back a marking.
-/

namespace HasseJump.Frontier.Profile.Mark

/-- Try two successive cuts, with one shared position allowed per cut. -/
def pairs (w : List ℕ) : List (List ℕ × List ℕ × List ℕ) :=
  (cuts w).flatMap fun p => (cuts p.2).map fun q => (p.1,q)

/-- The middle piece must be nonempty even when both ends are unmarked. -/
def Fits (k : ℕ) (l m r : List ℕ) : Prop :=
  m ≠ [] ∧ (∀ x ∈ l, x ≤ k) ∧ (∀ x ∈ m, x+1 ≤ k) ∧ (∀ x ∈ r, x ≤ k)

instance (k : ℕ) (l m r : List ℕ) : Decidable (Fits k l m r) := by
  unfold Fits
  infer_instance

def options (k : ℕ) (w : List ℕ) :=
  (pairs w).filter fun t => decide (Fits k t.1 t.2.1 t.2.2)

variable {a b w l m r : List ℕ} {k : ℕ}

theorem mem_pairs : (l,m,r) ∈ pairs w ↔ ∃ t, Cut w l t ∧ Cut t m r := by
  rw [pairs,List.mem_flatMap]
  constructor
  · rintro ⟨⟨u,t⟩,f,g⟩
    obtain ⟨q,p,eq⟩ := List.mem_map.mp g
    change (u,q) = (l,m,r) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨t,mem_cuts.mp f,mem_cuts.mp p⟩
  rintro ⟨t,h,g⟩
  exact ⟨(l,t),mem_cuts.mpr h,List.mem_map.mpr ⟨(m,r),mem_cuts.mpr g,rfl⟩⟩

theorem mem_options : (l,m,r) ∈ options k w ↔
    (∃ t, Cut w l t ∧ Cut t m r) ∧ Fits k l m r := by
  rw [options,List.mem_filter,mem_pairs,decide_eq_true_eq]

/-- At most two extra positions in total, even for a mark entirely
inside one run. The words concatenate to an actual expansion. -/
theorem expand (h : (l,m,r) ∈ options k w) :
    Copies w (l ++ (m ++ r)) ∧ l.length + m.length + r.length ≤ w.length + 2 := by
  obtain ⟨⟨_,f,g⟩,_⟩ := mem_options.mp h
  have one := f.bounds
  have two := g.bounds
  exact ⟨f.extend (g.extend (.refl r)),by omega⟩

private theorem batch_bound {α β : Type} (s : List α) (f : α → List β)
    (limit : ℕ) (bound : ∀ x ∈ s, (f x).length ≤ limit) :
    (s.flatMap f).length ≤ s.length * limit := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have top := bound x List.mem_cons_self
    have rest := ih fun t ht => bound t (List.mem_cons_of_mem _ ht)
    omega

/-- Length before and after filtering, counting repeated outputs. -/
theorem options_length (k : ℕ) (w : List ℕ) :
    (options k w).length ≤ (2*w.length+1)^2 := by
  rw [options,pow_two]
  refine (List.length_filter_le _ _).trans ?_
  unfold pairs
  refine (batch_bound _ _ (2*w.length+1) ?_).trans ?_
  · rintro ⟨l,t⟩ ht
    have le := (mem_cuts.mp ht).bounds.2.1
    change ((cuts t).map (fun q => (l,q))).length ≤ _
    rw [List.length_map,cuts_length]
    omega
  exact le_of_eq (by rw [cuts_length])

theorem contact (h : Below a b) : a.isEmpty = b.isEmpty := by
  cases h <;> rfl

theorem Fits.replace {p q s : List ℕ} (h : Fits k l m r)
    (left : Below p l) (mid : Below q m) (right : Below s r) : Fits k p q s := by
  obtain ⟨ne,lo,mark,hi⟩ := h
  refine ⟨?_,left.cap lo,?_,right.cap hi⟩
  · intro empty
    subst q
    cases mid
    exact ne rfl
  have shifted := (mid.shift 1).cap (k := k) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact mark y hy)
  intro x hx
  exact shifted _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

/-- A smaller word offers a smaller output, with the same contact
at each end and the same old mask on the nonempty marked piece. -/
theorem options_replace (h : Below a b) (g : (l,m,r) ∈ options k b) :
    ∃ p q s, (p,q,s) ∈ options k a ∧ Below p l ∧ Below q m ∧ Below s r := by
  obtain ⟨⟨_,f,d⟩,ok⟩ := mem_options.mp g
  obtain ⟨p,t,c,u,v⟩ := Cut.replace h f
  obtain ⟨q,s,e,i,j⟩ := Cut.replace v d
  exact ⟨p,q,s,mem_options.mpr ⟨⟨t,c,e⟩,ok.replace u i j⟩,u,i,j⟩

/-- A row can stand above a path of actual bags. Lift its numerical
choice to three pieces of the actual path, preserving the load bounds
and the order of the bags, with at most two extra copies in total. -/
theorem realize {α : Type} {xs : List α} (f : α → ℕ)
    (h : Below (xs.map f) w) (g : (l,m,r) ∈ options k w) :
    ∃ p q s : List α, Copies xs (p ++ (q ++ s)) ∧
      p.length + q.length + s.length ≤ xs.length + 2 ∧
      Fits k (p.map f) (q.map f) (s.map f) ∧
      Below (p.map f) l ∧ Below (q.map f) m ∧ Below (s.map f) r := by
  obtain ⟨u,v,z,ok,i,j,d⟩ := options_replace h g
  obtain ⟨⟨t,c,e⟩,room⟩ := mem_options.mp ok
  obtain ⟨p,b,hp,hb,one⟩ := c.lift (xs := xs) f rfl
  obtain ⟨q,s,hq,hs,two⟩ := e.lift f hb
  refine ⟨p,q,s,one _ (two _ (.refl s)),?_⟩
  have size := (expand ok).2
  rw [← hp,← hq,← hs] at size
  simp only [List.length_map] at size
  rw [hp,hq,hs]
  exact ⟨size,room,i,j,d⟩

/-- Even when the input is allowed arbitrarily many repetitions,
the finite enumeration finds a componentwise smaller triple. -/
theorem pull (h : Copies w (l ++ (m ++ r))) (g : Fits k l m r) :
    ∃ p q s, (p,q,s) ∈ options k w ∧ Below p l ∧ Below q m ∧ Below s r :=
  options_replace h.toBelow (mem_options.mpr
    ⟨⟨_,Cut.split l (m ++ r),Cut.split m r⟩,g⟩)

def Feasible (k : ℕ) (w : List ℕ) (first last : Bool) : Prop :=
  ∃ l m r, (l,m,r) ∈ options k w ∧ l.isEmpty = first ∧ r.isEmpty = last

theorem feasible_iff (first last : Bool) : Feasible k w first last ↔
    ∃ l m r, Copies w (l ++ (m ++ r)) ∧ Fits k l m r ∧
      l.isEmpty = first ∧ r.isEmpty = last := by
  constructor
  · rintro ⟨l,m,r,h,f,g⟩
    exact ⟨l,m,r,(expand h).1,(mem_options.mp h).2,f,g⟩
  rintro ⟨l,m,r,h,ok,f,g⟩
  obtain ⟨p,q,s,v,i,_,j⟩ := pull h ok
  exact ⟨p,q,s,v,(contact i).trans f,(contact j).trans g⟩

theorem Feasible.replace {first last : Bool} (h : Below a b) (g : Feasible k b first last) :
    Feasible k a first last := by
  obtain ⟨l,m,r,v,f,u⟩ := g
  obtain ⟨p,q,s,ok,i,_,j⟩ := options_replace h v
  exact ⟨p,q,s,ok,(contact i).trans f,(contact j).trans u⟩

theorem reduce_iff (k : ℕ) (w : List ℕ) (first last : Bool) :
    Feasible k (reduce w) first last ↔ Feasible k w first last :=
  ⟨fun h => h.replace (reduce_spec w).1.1,fun h => h.replace (reduce_spec w).1.2⟩

end HasseJump.Frontier.Profile.Mark
