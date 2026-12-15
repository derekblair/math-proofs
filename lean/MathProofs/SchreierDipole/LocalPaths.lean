import MathProofs.SchreierDipole.SlitEffect

/-! Translation paths in the two-row graph. The integer pair records
the two coefficients of a vertex. Test all differences at like sites. -/
namespace SchreierDipole.Slit
open Affine

universe u
variable {S F : Type u} [AddCommGroup F] {E : Vertex S → Vertex S → Prop} {v : Values F}
  (w : Window E .slit v)

def eval (a b : F) (p : Site) := p.1 • a + p.2 • b

def place (a b : F) (p : Place Site) : Place F := (p.1,eval a b p.2)

def distinct (rows : List Site) : List (Place Site) → Bool
  | [] => true
  | p::l => l.all (fun q => p.1 != q.1 || rows.contains (p.2-q.2) ||
    rows.contains (q.2-p.2)) && distinct rows l

theorem distinct_sound (a b : F) (rows : List Site) (l : List (Place Site))
    (checked : distinct rows l) (nz : ∀ p ∈ rows, eval a b p ≠ 0) :
    (l.map (place a b)).Nodup := by
  have sub (p q : Site) : eval a b (p-q) = eval a b p - eval a b q := by
    simp [eval,sub_zsmul]
    abel
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [distinct,Bool.and_eq_true,List.all_eq_true] at checked
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih checked.2⟩
    intro m
    obtain ⟨q,hq,e⟩ := List.mem_map.mp m
    obtain ⟨hs,hv⟩ := Prod.mk.inj e
    have h := checked.1 q hq
    simp only [hs,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at h
    rcases h with h|h
    · exact nz _ h (by rw [sub,hv,sub_self])
    · exact nz _ h (by rw [sub,hv,sub_self])

include w

theorem tape (a b : F) (rows : List Site) (l : List (Place Site))
    (nz : ∀ p ∈ rows, eval a b p ≠ 0) (bounds : ∀ p ∈ l, p.1.2 < 2)
    (checked : distinct rows l) (len : l.length = 16)
    (walk : Walk E (false,w.site 0 0) ((l.map (place a b)).map (realize w)) (false,w.site 0 0)) :
    Dyadic E := by
  refine simple_cycle w _ 4 ?_ (distinct_sound a b rows l checked nz) (by decide)
    (by rw [List.length_map,len]; rfl) walk
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact decide_eq_true (bounds q hq)


theorem rectangle (a b : F)
    (x0 : ∀ t s, t+a = s → E (false,w.site 0 t) (true,w.site 0 s))
    (x1 : ∀ t s, t+b = s → E (false,w.site 1 t) (true,w.site 1 s))
    (h0 : a ≠ 0) (h1 : a+a ≠ 0) (h2 : b ≠ 0) (h3 : a-b ≠ 0) (h4 : a+b ≠ 0) (h5 : a+a-b ≠ 0) (h6 : a+a+b ≠ 0) :
    Dyadic E := by
  refine tape w a b [(1,0),(2,0),(0,1),(1,-1),(1,1),(2,-1),(2,1)]
    [((false,0),(0,0)),((true,0),(1,0)),((false,0),(1,0)),((true,0),(2,0)),
     ((false,0),(2,0)),((true,1),(2,0)),((false,1),(2,0)),((true,1),(2,1)),
     ((false,0),(2,1)),((true,0),(2,1)),((false,0),(1,1)),((true,0),(1,1)),
     ((false,0),(0,1)),((true,1),(0,1)),((false,1),(0,0)),((true,1),(0,0))]
    ?_ (by simp) (by decide +kernel) rfl ?_
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show eval a b (1,0) = a by simp [eval]]; exact h0
    · rw [show eval a b (2,0) = a+a by simp [eval]; abel]; exact h1
    · rw [show eval a b (0,1) = b by simp [eval]]; exact h2
    · rw [show eval a b (1,-1) = a-b by simp [eval]; abel]; exact h3
    · rw [show eval a b (1,1) = a+b by simp [eval]]; exact h4
    · rw [show eval a b (2,-1) = a+a-b by simp [eval]; abel]; exact h5
    · rw [show eval a b (2,1) = a+a+b by simp [eval]; abel]; exact h6
  · simp only [List.map_cons,List.map_nil,realize,place,eval,zero_zsmul,add_zero,zero_add]
    exact (.cons (x0 _ _ (by abel)) (.cons (w.symm (w.stay _ _))
      (.cons (x0 _ _ (by abel)) (.cons (w.symm (w.stay _ _))
      (.cons (w.east 0 _ rfl) (.cons (w.symm (w.stay _ _))
      (.cons (x1 _ _ (by abel)) (.cons (w.symm (w.east 0 _ rfl))
      (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.east 0 _ rfl) (.cons (w.symm (x1 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (w.east 0 _ rfl)) (.nil _)))))))))))))))))

theorem left (a c : F)
    (x0 : ∀ t s, t+a = s → E (false,w.site 0 t) (true,w.site 0 s))
    (x1 : ∀ t s, t+(-a) = s → E (false,w.site 1 t) (true,w.site 1 s))
    (y1 : ∀ t s, t+c = s → E (false,w.site 1 t) (true,w.site 0 s))
    (h0 : a ≠ 0) (h1 : a+a ≠ 0) (h2 : a+a+a ≠ 0) (h3 : c ≠ 0) (h4 : a-c ≠ 0) (h5 : a+c ≠ 0) (h6 : a+a+c ≠ 0) :
    Dyadic E := by
  refine tape w a c [(1,0),(2,0),(3,0),(0,1),(1,-1),(1,1),(2,1)]
    [((false,0),(0,0)),((true,0),(0,0)),((false,0),(-1,0)),((true,0),(-1,0)),
     ((false,0),(-2,0)),((true,0),(-2,0)),((false,0),(-3,0)),((true,1),(-3,0)),
     ((false,1),(-2,0)),((true,1),(-2,0)),((false,1),(-1,0)),((true,0),(-1,1)),
     ((false,0),(-1,1)),((true,0),(0,1)),((false,1),(0,0)),((true,1),(0,0))]
    ?_ (by simp) (by decide +kernel) rfl ?_
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show eval a c (1,0) = a by simp [eval]]; exact h0
    · rw [show eval a c (2,0) = a+a by simp [eval]; abel]; exact h1
    · rw [show eval a c (3,0) = a+a+a by simp [eval]; abel]; exact h2
    · rw [show eval a c (0,1) = c by simp [eval]]; exact h3
    · rw [show eval a c (1,-1) = a-c by simp [eval]; abel]; exact h4
    · rw [show eval a c (1,1) = a+c by simp [eval]]; exact h5
    · rw [show eval a c (2,1) = a+a+c by simp [eval]; abel]; exact h6
  · simp only [List.map_cons,List.map_nil,realize,place,eval,zero_zsmul,add_zero,zero_add]
    exact (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.east 0 _ rfl) (.cons (w.symm (x1 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x1 _ _ (by abel)))
      (.cons (y1 _ _ (by abel)) (.cons (w.symm (w.stay _ _))
      (.cons (x0 _ _ (by abel)) (.cons (w.symm (y1 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (w.east 0 _ rfl)) (.nil _)))))))))))))))))

theorem right (a c : F)
    (x0 : ∀ t s, t+a = s → E (false,w.site 0 t) (true,w.site 0 s))
    (x1 : ∀ t s, t+(-a) = s → E (false,w.site 1 t) (true,w.site 1 s))
    (y1 : ∀ t s, t+c = s → E (false,w.site 1 t) (true,w.site 0 s))
    (h0 : a ≠ 0) (h1 : a+a ≠ 0) (h2 : a+a+a ≠ 0) (h3 : c ≠ 0) (h4 : a-c ≠ 0) (h5 : a+c ≠ 0) (h6 : a+a-c ≠ 0) :
    Dyadic E := by
  refine tape w a c [(1,0),(2,0),(3,0),(0,1),(1,-1),(1,1),(2,-1)]
    [((false,0),(0,0)),((true,0),(0,0)),((false,0),(-1,0)),((true,0),(-1,0)),
     ((false,0),(-2,0)),((true,0),(-2,0)),((false,0),(-3,0)),((true,1),(-3,0)),
     ((false,1),(-2,0)),((true,0),(-2,1)),((false,0),(-2,1)),((true,0),(-1,1)),
     ((false,1),(-1,0)),((true,1),(-1,0)),((false,1),(0,0)),((true,1),(0,0))]
    ?_ (by simp) (by decide +kernel) rfl ?_
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [show eval a c (1,0) = a by simp [eval]]; exact h0
    · rw [show eval a c (2,0) = a+a by simp [eval]; abel]; exact h1
    · rw [show eval a c (3,0) = a+a+a by simp [eval]; abel]; exact h2
    · rw [show eval a c (0,1) = c by simp [eval]]; exact h3
    · rw [show eval a c (1,-1) = a-c by simp [eval]; abel]; exact h4
    · rw [show eval a c (1,1) = a+c by simp [eval]]; exact h5
    · rw [show eval a c (2,-1) = a+a-c by simp [eval]; abel]; exact h6
  · simp only [List.map_cons,List.map_nil,realize,place,eval,zero_zsmul,add_zero]
    exact (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x0 _ _ (by abel)))
      (.cons (w.east 0 _ rfl) (.cons (w.symm (x1 _ _ (by abel)))
      (.cons (y1 _ _ (by abel)) (.cons (w.symm (w.stay _ _))
      (.cons (x0 _ _ (by abel)) (.cons (w.symm (y1 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (x1 _ _ (by abel)))
      (.cons (w.stay _ _) (.cons (w.symm (w.east 0 _ rfl)) (.nil _)))))))))))))))))

end SchreierDipole.Slit
