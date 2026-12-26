import URMReduction
import URMKruskal

namespace URMForestLift.Reduction
variable {I V W : Type} [LinearOrder V] [LinearOrder W]

/-- Greedy on a fixed universe with inactive occurrence names. -/
structure On (p : I → V × V) (w : I → W) (a s : I → Prop) : Prop where
  sub : ∀ i, s i → a i
  forest : Acyclic p s
  span : ∀ i, a i → Path p (fun e => s e ∧ w i ≤ w e) (p i).1 (p i).2

def shrink (p : I → V × V) (x y : V) (j : I) :=
  (squash x y (p j).1, squash x y (p j).2)

variable {p : I → V × V} {w : I → W} {a s : I → Prop} {x y : V} {i : I}

omit [LinearOrder V] in
theorem stuck (h : ∀ e, s e → (p e).1 ≠ x ∧ (p e).2 ≠ x)
    (path : Path p s x y) : x = y := by
  rcases path.cases_head with eq|⟨_,⟨e,he,ends⟩,_⟩
  · exact eq
  · have := h e he
    grind

/-- Restoring the strong half cannot close a cycle. The only other
incidence would then fail its bridge test after contraction. -/
theorem strongBridge (d : x ≠ y)
    (unique : ∀ j, s j → ((p j).1 = x ∨ (p j).2 = x) →
      ∀ k, s k → ((p k).1 = x ∨ (p k).2 = x) → k = j)
    (f : Acyclic (shrink p x y) s) : ¬ Path p s x y := by
  intro path
  obtain ⟨j,hj,inc⟩ : ∃ j, s j ∧ ((p j).1 = x ∨ (p j).2 = x) := by
    rcases path.cases_head with eq|⟨_,⟨j,hj,ends⟩,_⟩
    · exact (d eq).elim
    · exact ⟨j,hj,by grind⟩
  let r := fun e => s e ∧ e ≠ j
  have fix : ∀ z, Path p r x z → x = z := fun _ =>
    stuck (fun k hk => not_or.mp (fun h => hk.2 (unique j hj inc k hk.1 h)))
  have project : ∀ z, Path p r z y →
      Path (shrink p x y) r (squash x y z) (squash x y y) :=
    fun _ => transport (squash x y) (fun e he => direct (p := shrink p x y) e he)
  apply f j hj
  rcases oneMore p (s := r) j (fun e he => by unfold r; tauto) path with h|⟨h,k⟩|⟨h,k⟩
  · exact (d (fix _ h)).elim
  · simpa only [shrink, ← fix _ h, squash, ite_eq_left, ite_eq_right d.symm] using reversePath (project _ k)
  · simpa only [shrink, ← fix _ h, squash, ite_eq_left, ite_eq_right d.symm] using project _ k

theorem restore (d : x ≠ y) (hi : a i)
    (ends : p i = (x,y) ∨ p i = (y,x))
    (best : ∀ j, a j → ((p j).1 = x ∨ (p j).2 = x) → w j ≤ w i)
    (unique : ∀ j, a j → j ≠ i → ((p j).1 = x ∨ (p j).2 = x) →
      ∀ k, a k → k ≠ i → ((p k).1 = x ∨ (p k).2 = x) → k = j)
    (g : On (shrink p x y) w (fun e => a e ∧ e ≠ i) s) :
    On p w a (fun e => s e ∨ e = i) := by
  have xy : ∀ r : I → Prop, r i → Path p r x y := by
    intro r hr
    have h := direct (p := p) i hr
    rcases ends with e|e <;> rw [e] at h
    · exact h
    · exact reversePath h
  constructor
  · rintro j (h|rfl)
    · exact (g.sub j h).1
    · exact hi
  · have h := strongBridge d (fun j hj inc k hk => unique j (g.sub j hj).1 (g.sub j hj).2
        inc k (g.sub k hk).1 (g.sub k hk).2) g.forest
    apply addBridge
    · intro j hj path
      exact g.forest j hj (transport (squash x y)
        (fun e he => direct (p := shrink p x y) e he) path)
    · rcases ends with e|e <;> rw [e]
      · exact h
      · exact fun a => h (reversePath a)
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact direct i ⟨.inr rfl,le_rfl⟩
    let r := fun e => (s e ∨ e = i) ∧ w j ≤ w e
    have link : ∀ e, a e → w j ≤ w e → ∀ z, z = (p e).1 ∨ z = (p e).2 →
        Path p r z (squash x y z) := by
      intro e he le z hz
      unfold squash
      split
      · subst z
        exact xy r ⟨.inr rfl,le.trans (best e he (by grind))⟩
      · exact .refl
    refine (link j hj le_rfl _ (.inl rfl)).trans
      (Relation.ReflTransGen.trans ?_ (reversePath (link j hj le_rfl _ (.inr rfl))))
    apply transport id _ (g.span j ⟨hj,eq⟩)
    intro e he
    have l := link e (g.sub e he.1).1 he.2
    exact (reversePath (l _ (.inl rfl))).trans
      ((direct e ⟨.inl he.1,he.2⟩).trans (l _ (.inr rfl)))

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.stuck
#print axioms URMForestLift.Reduction.strongBridge
#print axioms URMForestLift.Reduction.restore

namespace URMForestLift.Reduction

variable {I W : Type} [LinearOrder W] {a : I → Prop} {i : I}

/-- The removed name is precisely the new Option slot. -/
def slot (hi : a i) : Option {e : I // a e ∧ e ≠ i} → Subtype a
  | none => ⟨i,hi⟩
  | some e => ⟨e.val,e.property.1⟩

theorem slot_bijective (hi : a i) : Function.Bijective (slot hi) := by
  constructor
  · rintro (_|j) (_|k) eq
    · rfl
    · exact (k.property.2 (congrArg Subtype.val eq).symm).elim
    · exact (j.property.2 (congrArg Subtype.val eq)).elim
    · exact congrArg some (Subtype.ext (congrArg (fun e : Subtype a => e.val) eq))
  · rintro ⟨j,hj⟩
    by_cases e : j = i
    · subst j
      exact ⟨none,rfl⟩
    · exact ⟨some ⟨j,hj,e⟩,rfl⟩

theorem slot_extend (hi : a i) (s : I → Prop)
    (e : Option {j : I // a j ∧ j ≠ i}) :
    (s (slot hi e).val ∨ (slot hi e).val = i) ↔
      extend (fun j : {j : I // a j ∧ j ≠ i} => s j.val) e := by
  cases e with
  | none => simp [slot,extend]
  | some j => simp [slot,extend,j.property.2]

omit [LinearOrder W] in
theorem slot_score (hi : a i) (w : I → W)
    (e : Option {j : I // a j ∧ j ≠ i}) :
    w (slot hi e).val = score (fun j : {j : I // a j ∧ j ≠ i} => w j.val) (w i) e := by
  cases e <;> rfl

variable {V : Type} {p : I → V × V} {w : I → W} {s : I → Prop}

theorem restrictPath (sub : ∀ e, s e → a e) {x y : V} :
    Path (fun j : Subtype a => p j.val) (fun j => s j.val) x y ↔ Path p s x y := by
  constructor
  · exact transport id (fun e h => direct e.val h)
  · exact transport id (fun e h => direct (p := fun j : Subtype a => p j.val) (s := fun j => s j.val) ⟨e,sub e h⟩ h)

theorem on_iff (sub : ∀ e, s e → a e) :
    On p w a s ↔ Greedy (fun j : Subtype a => p j.val) (fun j => w j.val) (fun j => s j.val) := by
  constructor
  · intro g
    constructor
    · intro j hj path
      apply g.forest j.val hj
      exact transport id (fun e he => direct e.val ⟨he.1,fun eq => he.2 (Subtype.ext eq)⟩) path
    · intro j
      exact (restrictPath (a := a) (fun e h => sub e h.1)).mpr (g.span j.val j.property)
  · intro g
    refine ⟨sub,?_,?_⟩
    · intro j hj path
      apply g.bridge ⟨j,sub j hj⟩ hj
      exact transport id (fun e he => direct (p := fun j : Subtype a => p j.val) (s := fun j' => s j'.val ∧ j' ≠ ⟨j,sub j hj⟩) ⟨e,sub e he.1⟩
        ⟨he.1,fun eq => he.2 (congrArg Subtype.val eq)⟩) path
    · intro j hj
      exact (restrictPath (a := a) (fun e h => sub e h.1)).mp (g.span ⟨j,hj⟩)
end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.slot_bijective
#print axioms URMForestLift.Reduction.slot_extend
#print axioms URMForestLift.Reduction.slot_score
#print axioms URMForestLift.Reduction.restrictPath
#print axioms URMForestLift.Reduction.on_iff

namespace URMForestLift.Reduction
variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]

def active (g : Tree E V) : E ⊕ F → Prop
  | .inl e => e ∈ g.edges
  | .inr _ => True

def reopen (g r : Tree E V) (s : E ⊕ F → Prop) (j : E ⊕ F) :=
  s j ∨ active g j ∧ ¬ active r j

def Exterior (g : Tree E V) (b : Finset V) (q : F → V × V) :=
  ∀ x ∈ g.vertices, x ∉ b → ∀ f, (q f).1 ≠ x ∧ (q f).2 ≠ x

theorem onlyOther {t : Finset E} (size : t.card ≤ 2)
    {i j k : E} (hi : i ∈ t) (hj : j ∈ t) (ji : j ≠ i)
    (hk : k ∈ t) (ki : k ≠ i) : k = j := by
  by_contra ne
  have sub : ({k,j,i} : Finset E) ⊆ t := by intro z hz; simp at hz; grind
  have := Finset.card_le_card sub
  simp [ne,ki,ji] at this
  omega

variable {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}
    {q : F → V × V} {v : F → W} {s : E ⊕ F → Prop}

/-- The exterior may use fresh vertices and touch any terminals. -/
theorem Trace.liftOn (tr : Trace w b g l r) (out : Exterior g b q)
    (cert : On (Sum.elim r.ends q) (Sum.elim w v) (active r) s) :
    On (Sum.elim g.ends q) (Sum.elim w v) (active g) (reopen g r s) := by
  induction tr with
  | @stop t _ =>
    have eq : reopen t t s = s := by funext j; simp [reopen]
    rwa [eq]
  | alone _ _ _ _ ih =>
    exact ih (fun z hz => out z (Finset.mem_erase.mp hz).2) cert
  | @step t x y i l r hc hx h pick hi ends tail ih =>
    let u := contract t i hi x y ends
    have cx := Finset.mem_filter.mp (show x ∈ candidates t b from hx.symm ▸ Finset.min'_mem _ hc)
    obtain ⟨mem,nb⟩ := Finset.mem_sdiff.mp cx.1
    have away := out x mem nb
    have sub : r.edges ⊆ t.edges.erase i := (Trace.paths u w b tail).1
    have d : x ≠ y := by
      have := distinct t i hi
      rcases ends with e|e <;> rw [e] at this
      · exact this
      · exact Ne.symm this
    have eq : Sum.elim u.ends q = shrink (Sum.elim t.ends q) x y := by
      funext j
      cases j with
      | inl => rfl
      | inr f => simp [shrink,squash,(away f).1,(away f).2]
    have act : (active u : E ⊕ F → Prop) = fun e => active t e ∧ e ≠ .inl i := by
      funext e
      cases e <;> simp [active,u,contract,and_comm]
    have up : reopen t r s = fun e => reopen u r s e ∨ e = .inl i := by
      funext e
      have nr : ¬ active r (Sum.inl i : E ⊕ F) := fun a => (Finset.mem_erase.mp (sub a)).1 rfl
      have yes : active t (Sum.inl i : E ⊕ F) := hi
      simp only [reopen,act]
      grind
    have small := ih (fun z hz => out z (Finset.mem_erase.mp hz).2) cert
    rw [eq,act] at small
    rw [up]
    refine restore (p := Sum.elim t.ends q) (a := active t) (w := Sum.elim w v) (i := Sum.inl i) d hi ends ?_ ?_ small
    · rintro (j|f) hj inc
      · change w j ≤ w i
        rw [pick]
        exact ((strongest_spec t w x h).2 j (Finset.mem_filter.mpr ⟨hj,inc⟩)).1
      · exact (not_or.mpr (away f) inc).elim
    · rintro (j|f) hj ji inc
      · rintro (k|f) hk ki inc'
        · exact congrArg Sum.inl (onlyOther cx.2
            (show i ∈ incident t x by rw [pick]; exact (strongest_spec t w x h).1)
            (Finset.mem_filter.mpr ⟨hj,inc⟩) (fun e => ji (congrArg Sum.inl e))
            (Finset.mem_filter.mpr ⟨hk,inc'⟩) (fun e => ki (congrArg Sum.inl e)))
        · exact (not_or.mpr (away f) inc').elim
      · exact (not_or.mpr (away f) inc).elim

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.onlyOther
#print axioms URMForestLift.Reduction.Trace.liftOn

namespace URMForestLift.Reduction
variable {E F V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}
    {q : F → V × V} {v : F → W} {s : E ⊕ F → Prop}

theorem Trace.activeSub (tr : Trace w b g l r) :
    ∀ j : E ⊕ F, active r j → active g j := by
  rintro (e|f) h
  · exact (Trace.paths g w b tr).1 h
  · trivial

theorem Trace.recover (_tr : Trace w b g l r) (sub : ∀ e, s e → active r e) :
    (fun j => active r j ∧ reopen g r s j) = s := by
  funext j
  have := sub j
  apply propext
  simp only [reopen]
  tauto

theorem Trace.loss (tr : Trace w b g l r) (sel : W → Prop) :
    (∃ j, active g j ∧ ¬ reopen g r s j ∧ sel (Sum.elim w v j)) ↔
    (∃ j, active r j ∧ ¬ s j ∧ sel (Sum.elim w v j)) := by
  constructor
  · rintro ⟨j,h,n,c⟩
    exact ⟨j,by by_contra a; exact n (.inr ⟨h,a⟩),fun a => n (.inl a),c⟩
  · rintro ⟨j,h,n,c⟩
    exact ⟨j,tr.activeSub j h,by unfold reopen; tauto,c⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.activeSub
#print axioms URMForestLift.Reduction.Trace.recover
#print axioms URMForestLift.Reduction.Trace.loss

namespace URMForestLift.Reduction
variable {E F V W : Type} {p p' : E → V × V} {q : F → V × V}
    {s s' : E → Prop} {k : F → Prop}

/-- Split a glued walk at each exterior step. The last interior run
is kept open until its other endpoint is known to be on the boundary. -/
theorem glueWalk (B : V → Prop) (out : ∀ f, B (q f).1 ∧ B (q f).2)
    (inside : ∀ x, B x → ∀ y, B y → Path p s x y → Path p' s' x y)
    {x y : V} (hx : B x) (hy : B y)
    (path : Path (Sum.elim p q) (Sum.elim s k) x y) :
    Path (Sum.elim p' q) (Sum.elim s' k) x y := by
  let R := Path (Sum.elim p' q) (Sum.elim s' k)
  have finish : ∀ u z, B u → B z → R x u → Path p s u z → R x z := by
    intro u z hu hz pre run
    exact pre.trans (transport id (fun e he => direct (p := Sum.elim p' q) (s := Sum.elim s' k) (Sum.inl e) he) (inside u hu z hz run))
  suffices ∃ u, B u ∧ R x u ∧ Path p s u y by
    obtain ⟨u,hu,pre,run⟩ := this
    exact finish u y hu hy pre run
  clear hy
  induction path with
  | refl => exact ⟨x,hx,.refl,.refl⟩
  | @tail z y _ step ih =>
    obtain ⟨u,hu,pre,run⟩ := ih
    obtain ⟨e,he,ends⟩ := step
    cases e with
    | inl e => exact ⟨u,hu,pre,run.tail ⟨e,he,ends⟩⟩
    | inr f =>
      have both : B z ∧ B y := by
        rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact out f
        · exact (out f).symm
      exact ⟨y,both.2,(finish u z hu both.1 pre run).tail ⟨.inr f,he,ends⟩,.refl⟩

variable [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r : Tree E V} {b : Finset V} {w : E → W} {l : List (V × Option E)}

theorem Trace.gluedPaths (tr : Trace w b g l r) (out : Exterior g b q)
    (drop : E → Prop) (hd : ∀ i, drop i → i ∈ r.edges)
    (t : W) (keep : F → Prop) {x y : V}
    (hx : x ∈ g.vertices → x ∈ b) (hy : y ∈ g.vertices → y ∈ b) :
    Path (Sum.elim g.ends q) (Sum.elim (live g w drop t) keep) x y ↔
    Path (Sum.elim r.ends q) (Sum.elim (live r w drop t) keep) x y := by
  let B := fun z => z ∈ g.vertices → z ∈ b
  have outside : ∀ f, B (q f).1 ∧ B (q f).2 := by
    intro f
    constructor <;> intro h <;> by_contra n
    · exact (out _ h n f).1 rfl
    · exact (out _ h n f).2 rfl
  have sub : r.vertices ⊆ g.vertices := by
    clear hx hy out outside B hd
    induction tr with
    | stop => exact Finset.Subset.refl _
    | alone _ _ _ _ ih => exact ih.trans (Finset.erase_subset _ _)
    | step _ _ _ _ _ _ _ ih => exact ih.trans (Finset.erase_subset _ _)
  have stay : ∀ (a : Tree E V), a.vertices ⊆ g.vertices → ∀ u z, u ∉ g.vertices →
      Path a.ends (live a w drop t) u z → u = z := by
    intro a inc u z hu
    apply stuck
    intro e he
    have h := a.inside e he.1
    exact ⟨fun eq => hu (eq ▸ inc h.1),fun eq => hu (eq ▸ inc h.2)⟩
  have same : ∀ u, B u → ∀ z, B z → (Path g.ends (live g w drop t) u z ↔
      Path r.ends (live r w drop t) u z) := by
    intro u hu z hz
    by_cases a : u ∈ g.vertices
    · by_cases c : z ∈ g.vertices
      · exact (Trace.paths g w b tr).2 drop hd t u (hu a) z (hz c)
      · constructor <;> intro path
        · rw [stay g (Finset.Subset.refl _) z u c (reversePath path)]
        · rw [stay r sub z u c (reversePath path)]
    · constructor <;> intro path
      · rw [stay g (Finset.Subset.refl _) u z a path]
      · rw [stay r sub u z a path]
  exact ⟨glueWalk B outside (fun u h z h' => (same u h z h').mp) hx hy,
    glueWalk B outside (fun u h z h' => (same u h z h').mpr) hx hy⟩

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.glueWalk
#print axioms URMForestLift.Reduction.Trace.gluedPaths

namespace URMForestLift.Reduction
variable {I J V W : Type} [LinearOrder W] {p : I → V × V} {w : I → W} {s : I → Prop}

theorem renameGreedy {f : J → I} (hf : Function.Bijective f) (g : Greedy p w s) :
    Greedy (p ∘ f) (w ∘ f) (s ∘ f) := by
  constructor
  · intro j hj path
    apply g.bridge (f j) hj
    exact transport id (fun e h => direct (f e) ⟨h.1,fun eq => h.2 (hf.1 eq)⟩) path
  · intro j
    apply transport id _ (g.span (f j))
    intro e he
    obtain ⟨k,rfl⟩ := hf.2 e
    exact direct k he

/-- Interpret the restored certificate directly on the Option occurrence
type. Endpoints keep their original orientation and vertex names. -/
theorem optionGreedy {a : I → Prop} {i : I} (hi : a i)
    (g : On p w a (fun e => s e ∨ e = i)) :
    Greedy (fun e => p (slot hi e).val)
      (score (fun j : {j : I // a j ∧ j ≠ i} => w j.val) (w i))
      (extend (fun j : {j : I // a j ∧ j ≠ i} => s j.val)) := by
  have h := renameGreedy (slot_bijective hi) ((on_iff g.sub).mp g)
  have ws := funext (slot_score hi w)
  have ss := funext (fun e => propext (slot_extend hi s e))
  simp only [Function.comp_def] at h
  rw [ws,ss] at h
  exact h

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.renameGreedy
#print axioms URMForestLift.Reduction.optionGreedy

namespace URMForestLift.Reduction
variable {E V W : Type} [LinearOrder E] [LinearOrder V] [LinearOrder W]
    {g r r' : Tree E V} {b : Finset V} {w : E → W} {l l' : List (V × Option E)}

/-- Fixed orders determine the entire record, including isolated vertices. -/
theorem Trace.unique (tr : Trace w b g l r) (other : Trace w b g l' r') :
    l = l' ∧ r = r' := by
  induction tr generalizing l' r' with
  | stop no =>
    cases other with
    | stop => exact ⟨rfl,rfl⟩
    | alone h | step h => exact (no h).elim
  | @alone t x l r hc hx h tail ih =>
    cases other with
    | stop no => exact (no hc).elim
    | @alone _ z _ _ _ hz _ next =>
      have e : z = x := hz.trans hx.symm
      subst e
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩
    | @step _ z _ _ _ _ _ hz inc =>
      have e : z = x := hz.trans hx.symm
      exact (h (e ▸ inc)).elim
  | @step t x y i l r hc hx h pick hi ends tail ih =>
    cases other with
    | stop no => exact (no hc).elim
    | @alone _ z _ _ _ hz empty =>
      have e : z = x := hz.trans hx.symm
      exact (empty (e.symm ▸ h)).elim
    | @step _ z u j _ _ _ hz _ chosen _ ends' next =>
      have e : z = x := hz.trans hx.symm
      subst e
      have e : j = i := chosen.trans pick.symm
      subst e
      have e : u = y := by grind
      subst e
      obtain ⟨rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl⟩

/-- Strictly increasing changes of score scale preserve the ID tie rule. -/
theorem strongest_map {U : Type} [LinearOrder U] (f : W → U) (mono : StrictMono f)
    (x : V) (h : (incident g x).Nonempty) :
    strongest g (f ∘ w) x h = strongest g w x h := by
  have a := strongest_spec g w x h
  have c := strongest_spec g (f ∘ w) x h
  have left := a.2 _ c.1
  have right := c.2 _ a.1
  have eq := le_antisymm left.1 (mono.le_iff_le.mp right.1)
  exact le_antisymm (left.2 eq) (right.2 (congrArg f eq.symm))

theorem Trace.mapScores {U : Type} [LinearOrder U] (tr : Trace w b g l r)
    (f : W → U) (mono : StrictMono f) : Trace (f ∘ w) b g l r := by
  induction tr with
  | stop no => exact .stop no
  | alone hc hx h _ ih => exact .alone hc hx h ih
  | step hc hx h pick hi ends _ ih =>
    exact .step hc hx h (pick.trans (strongest_map f mono _ h).symm) hi ends ih

end URMForestLift.Reduction
#print axioms URMForestLift.Reduction.Trace.unique
#print axioms URMForestLift.Reduction.strongest_map
#print axioms URMForestLift.Reduction.Trace.mapScores
