import MathProofs.HasseJump.BagLeafTraceCells

/-! # A concrete local predicate for the compact ordered rule compiler -/

namespace HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
open HasseTreedepth Param Interior

abbrev Input := Data × Item
abbrev Question := Input × Item × List Item

def progress (B : Mask) (L : List Item) := L.all fun u => !(sub u.1.2 B)

def accept (d : Data) (v x y : Item) (L : List Item) :=
  graph d v x y && (progress v.1.1.1 L && (fits d.2.2.1.2 v &&
    (incoming v.1.1.1 d.2.1.1 x.1.2 y.1.2 v.2.1.1 x.2.1.1 y.2.1.1 &&
    (incoming v.1.1.1 d.2.1.2 x.1.2 y.1.2 v.2.1.2 x.2.1.2 y.2.1.2 &&
      outgoing d v x y))))

def check (q : Question) :=
  let L := q.2.2 ++ [q.1.2,q.1.2]
  accept q.1.1 q.2.1 (L.getD 0 default) (L.getD 1 default) q.2.2

variable {n : ℕ} {c : Config n} {s t : Target n} {v x y : Cell n} {k : Kids (Cell n)}

def input (c : Config n) (s t : Target n) : Input := (data c,item c s t blank)

theorem progress_eq (B : Area n) (c : Config n) (s t : Target n) (k : Kids (Cell n)) :
    progress (names B) (childrenOf (item c s t) k) = productive B k := by
  apply Bool.eq_iff_iff.mpr
  have clean (V : Area n) : (!sub (names V) (names B)) = true ↔ ¬ V ⊆ B := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr ((lists_names V).sub (lists_names B))
  cases k <;> simp only [progress,childrenOf,item,productive,List.all_nil,List.all_cons,
    Bool.and_eq_true,clean,decide_eq_true_eq,and_true]

theorem child_mem {L : List (Cell n)} (m : k ∈ options L) :
    (left k ∈ L ∨ left k = blank) ∧ (right k ∈ L ∨ right k = blank) := by
  cases k with
  | stop => exact ⟨.inr rfl,.inr rfl⟩
  | one x =>
    have e : x ∈ L := by simpa [options] using m
    exact ⟨.inl e,.inr rfl⟩
  | two x y =>
    have e : x ∈ L ∧ y ∈ L := by simpa [options] using m
    exact ⟨.inl e.1,.inl e.2⟩

theorem child_pins (m : v ∈ Edit.compact c s t ∨ v = blank) :
    v.fst ∈ slots s ∧ v.snd ∈ slots t := by
  rcases m with m | rfl
  · exact ⟨(listed m).fst,(listed m).snd⟩
  exact ⟨List.mem_cons_self,List.mem_cons_self⟩

theorem check_eq (m : v ∈ Edit.compact c s t) (e : k ∈ options (Edit.compact c s t)) :
    check (input c s t,item c s t v,childrenOf (item c s t) k) = test c v k := by
  obtain ⟨l,r⟩ := child_mem e
  obtain ⟨a,b⟩ := child_pins l
  obtain ⟨f,g⟩ := child_pins r
  have eq : check (input c s t,item c s t v,childrenOf (item c s t) k) =
      accept (data c) (item c s t v) (item c s t (left k)) (item c s t (right k))
        (childrenOf (item c s t) k) := by cases k <;> rfl
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  have lport := incoming_eq v.bag c.first Cell.fst v (left k) (right k) a f
  have rport := incoming_eq v.bag c.second Cell.snd v (left k) (right k) b g
  simp only [accept,Bool.and_eq_true,graph_iff,fits_iff,outgoing_iff (listed m) l r,
    test,decide_eq_true_eq]
  rw [← progress_eq v.bag c s t k,← lport,← rport]
  rfl

theorem correct (c : Config n) (s t : Target n) :
    Correct c (Edit.compact c s t) (item c s t) (input c s t) equal check :=
  ⟨fun _ m => equal_iff (listed m),fun _ m _ e => check_eq m e⟩

variable {M : CostModel} {X : Type} [Code X] {u v w : X → Item} {d : X → Data}

theorem pts_equal : PTS M equal :=
  (pts_agree PTS.fst.fst'.fst'.fst' PTS.snd.fst'.fst'.fst').and'
    ((pts_agree PTS.fst.fst'.snd' PTS.snd.fst'.snd').and'
      ((PTS.eq' PTS.fst.snd'.fst'.fst'.fst'.fst' PTS.snd.snd'.fst'.fst'.fst'.fst').and'
        ((PTS.eq' PTS.fst.snd'.fst'.snd'.fst'.fst' PTS.snd.snd'.fst'.snd'.fst'.fst').and'
          (PTS.eq' PTS.fst.snd'.snd'.fst' PTS.snd.snd'.snd'.fst'))))

theorem pts_graph (a : PTS M d) (b : PTS M u) (l : PTS M v) (r : PTS M w) :
    PTS M fun q => graph (d q) (u q) (v q) (w q) := by
  have B := b.fst'.fst'.fst'
  have Z := a.fst'.snd'
  have E := a.fst'.fst'
  have V := l.fst'.snd'
  have W := r.fst'.snd'
  exact (pts_sub B Z).and' ((pts_agree b.fst'.snd' (PTS.append' B (PTS.append' V W))).and'
    ((pts_permits E Z B l.fst'.fst'.fst' V).and'
      ((pts_permits E Z B r.fst'.fst'.fst' W).and' (pts_sub (pts_both V W) B))))

theorem pts_fits {K : X → ℕ} (a : PTS M K) (b : PTS M u) :
    PTS M fun q => fits (K q) (u q) :=
  PTS.le' (((PTS.length' b.fst'.fst'.fst').add b.snd'.fst'.fst'.fst'.snd'.fst').add
    b.snd'.fst'.snd'.fst'.snd'.fst') a

theorem pts_select {B S : X → Mask} (a : PTS M B) (b : PTS M S) (l : PTS M v) :
    PTS M fun q => select (B q) (S q) (v q) :=
  PTS.cond' (pts_isActive a b l.fst'.snd') l.snd'.snd'.fst' (PTS.const 0)

theorem pts_outgoing (a : PTS M d) (b : PTS M u) (l : PTS M v) (r : PTS M w) :
    PTS M fun q => outgoing (d q) (u q) (v q) (w q) := by
  have B := b.fst'.fst'.fst'
  have S := a.snd'.snd'.fst'.fst'
  have i := pts_charge b.fst'.fst'.snd' a.snd'.snd'.fst'.snd' b.snd'.fst'.fst'.fst'.snd'.fst'
    b.snd'.fst'.snd'.fst'.snd'.fst' B b.snd'.snd'.snd'
  exact pts_hit a.snd'.snd'.snd' b.snd'.snd'.fst' i (pts_select B S l) (pts_select B S r)

theorem pts_accept {L : X → List Item} (a : PTS M d) (b : PTS M u) (l : PTS M v)
    (r : PTS M w) (e : PTS M L) :
    PTS M fun q => accept (d q) (u q) (v q) (w q) (L q) := by
  have B := b.fst'.fst'.fst'
  have step : PTS M fun q => progress (u q).1.1.1 (L q) :=
    pts_allB e (pts_sub PTS.snd.fst'.snd' (pts_up B)).not'
  have fst := pts_incoming B a.snd'.fst'.fst' l.fst'.snd' r.fst'.snd'
    b.snd'.fst'.fst' l.snd'.fst'.fst' r.snd'.fst'.fst'
  have snd := pts_incoming B a.snd'.fst'.snd' l.fst'.snd' r.fst'.snd'
    b.snd'.fst'.snd' l.snd'.fst'.snd' r.snd'.fst'.snd'
  exact (pts_graph a b l r).and' (step.and' ((pts_fits a.snd'.snd'.fst'.snd' b).and'
    (fst.and' (snd.and' (pts_outgoing a b l r)))))

set_option synthInstance.maxSize 1024 in
theorem pts_check : PTS M check := by
  have x : PTS M fun q : Question => q.1.2 := PTS.fst.snd'
  have L : PTS M fun q : Question => q.2.2 ++ [q.1.2,q.1.2] :=
    PTS.append' PTS.snd.snd' (PTS.cons' x (PTS.cons' x (PTS.const [])))
  exact pts_accept PTS.fst.fst' PTS.snd.fst' (PTS.getD' L (PTS.const 0) default)
    (PTS.getD' L (PTS.const 1) default) PTS.snd.snd'

end HasseJump.Frontier.Detour.Leaf.Port.Discovery.Numbered.Program.Local
