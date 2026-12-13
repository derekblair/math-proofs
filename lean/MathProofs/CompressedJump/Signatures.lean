import MathProofs.CompressedJump.Greedy

/-!
# From upper-cover signatures to greedy optimality

All covers are relative to the supplied finite list of labels. In particular
the ambient type may contain unused elements between two actual labels.
-/
namespace CompressedJump.Priority

theorem lex_gain {s t : List Nat} (cmp : List.Lex (· < ·) s t)
    (hs : s.Pairwise (· > ·)) (ht : t.Pairwise (· > ·)) {i : Nat}
    (hi : i ∈ s) (out : i ∉ t) : ∃ j ∈ t, j ∉ s ∧ i < j := by
  induction cmp with
  | nil => simp at hi
  | @rel a l b m ab =>
    have prev (k) (hk : k ∈ a :: l) : k < b := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ab
      · exact Nat.lt_trans ((List.pairwise_cons.mp hs).1 k hk) ab
    exact ⟨b,by simp,fun h => (Nat.lt_irrefl b) (prev b h),prev i hi⟩
  | @cons a l m _ ih =>
    have ne : i ≠ a := fun h => out (by simp [h])
    obtain ⟨j,hj,nj,ij⟩ := ih (List.pairwise_cons.mp hs).2 (List.pairwise_cons.mp ht).2
      ((List.mem_cons.mp hi).resolve_left ne) (fun h => out (List.mem_cons_of_mem _ h))
    have ja : j < a := (List.pairwise_cons.mp ht).1 j hj
    exact ⟨j,List.mem_cons_of_mem _ hj,by simp [nj,ja.ne],ij⟩

variable {α : Type*}

theorem highest (w : List α) (r : α → Nat) (P : α → Prop) (x : α) (px : P x) :
    ∃ z, P z ∧ r x ≤ r z ∧ ∀ y ∈ w, P y → r y ≤ r z := by
  classical
  induction w generalizing x with
  | nil => exact ⟨x,px,le_rfl,by simp⟩
  | cons a w ih =>
    by_cases win : P a ∧ r x < r a
    · obtain ⟨z,pz,hz,best⟩ := ih a win.1
      refine ⟨z,pz,win.2.le.trans hz,fun y hy py => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hz
      · exact best y hy py
    obtain ⟨z,pz,hz,best⟩ := ih x px
    refine ⟨z,pz,hz,fun y hy py => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (Nat.le_of_not_gt (fun h => win ⟨py,h⟩)).trans hz
    · exact best y hy py

variable [PartialOrder α]

def Covers (w : List α) (a x : α) :=
  x ∈ w ∧ a < x ∧ ∀ y ∈ w, a < y → ¬ y < x

/-- The signature is the decreasing list of ranks of immediate successors.
Equal signatures permit an arbitrary sequential tie break. -/
structure Sequential (r : α → Nat) (w : List α) (sig : α → List Nat) : Prop where
  inj : ∀ a ∈ w, ∀ b ∈ w, r a = r b → a = b
  reverse : ∀ a ∈ w, ∀ b ∈ w, a < b → r b < r a
  sorted : ∀ a ∈ w, (sig a).Pairwise (· > ·)
  complete : ∀ a ∈ w, ∀ k, k ∈ sig a ↔ ∃ x, Covers w a x ∧ r x = k
  lex : ∀ a ∈ w, ∀ b ∈ w, r b ≤ r a → sig b = sig a ∨ List.Lex (· < ·) (sig b) (sig a)

variable {w : List α} {r : α → Nat} {sig : α → List Nat}

theorem Sequential.ranking (s : Sequential r w sig) : Ranking r w where
  reverse := s.reverse
  exchange a ha b hb z hz ab ba rank bz az := by
    classical
    let P := fun x => x ∈ w ∧ b < x ∧ ¬ a ≤ x
    obtain ⟨u,⟨hu,bu,au⟩,zu,maxu⟩ := highest w r P z ⟨hz,bz,az⟩
    have cover : Covers w b u := by
      refine ⟨hu,bu,fun x hx bx xu => ?_⟩
      exact (s.reverse x hx u hu xu).not_ge (maxu x hx
        ⟨hx,bx,fun ax => au (ax.trans xu.le)⟩)
    have mu := (s.complete b hb _).mpr ⟨u,cover,rfl⟩
    have nu : r u ∉ sig a := by
      intro m
      obtain ⟨y,⟨hy,ay,_⟩,ey⟩ := (s.complete a ha _).mp m
      exact au ((s.inj y hy u hu ey) ▸ ay.le)
    have cmp := (s.lex a ha b hb rank).resolve_left (fun eq => nu (eq ▸ mu))
    obtain ⟨j,hj,nj,uj⟩ := lex_gain cmp (s.sorted b hb) (s.sorted a ha) mu nu
    obtain ⟨v,⟨hv,av,cv⟩,rfl⟩ := (s.complete a ha j).mp hj
    refine ⟨v,hv,av,?_,zu.trans uj.le⟩
    intro bv
    have lt : b < v := lt_of_le_of_ne bv (fun eq => ab (av.le.trans eq.ge))
    apply nj
    apply (s.complete b hb _).mpr
    refine ⟨v,⟨hv,lt,?_⟩,rfl⟩
    intro y hy by' yv
    have ay : ¬ a ≤ y := by
      intro le
      exact cv y hy (lt_of_le_of_ne le (fun eq => ba (by'.le.trans eq.ge))) yv
    have ry := maxu y hy ⟨hy,by',ay⟩
    have := s.reverse y hy v hv yv
    omega

theorem lex_maximum [DecidableLE α] (s : Sequential r w sig) (p : Option α)
    (hw : Legal w) (nd : w.Nodup) (g : Greedy r p w)
    (v : List α) (hv : Legal v) (e : v.Perm w) : score p v ≤ score p w :=
  greedy_maximum r p w hw nd s.ranking g v hv e

theorem Sequential.match_cover (s : Sequential r w sig) {a b x : α}
    (ha : a ∈ w) (hb : b ∈ w) (rank : r b ≤ r a) (hx : Covers w b x) :
    ∃ y, Covers w a y ∧ r x ≤ r y := by
  have mx := (s.complete b hb _).mpr ⟨x,hx,rfl⟩
  by_cases mem : r x ∈ sig a
  · obtain ⟨y,hy,eq⟩ := (s.complete a ha _).mp mem
    exact ⟨y,hy,eq.ge⟩
  have cmp := (s.lex a ha b hb rank).resolve_left (fun e => mem (e ▸ mx))
  obtain ⟨j,hj,_,xj⟩ := lex_gain cmp (s.sorted b hb) (s.sorted a ha) mx mem
  obtain ⟨y,hy,rfl⟩ := (s.complete a ha _).mp hj
  exact ⟨y,hy,xj.le⟩

/-- A depth certificate is a decreasing integer potential with a tight
outgoing cover at every positive depth. -/
structure Depth (d : α → Nat) (w : List α) : Prop where
  drop : ∀ x ∈ w, ∀ y, Covers w x y → d y < d x
  tight : ∀ x ∈ w, 0 < d x → ∃ y, Covers w x y ∧ d x = d y + 1

theorem Sequential.depth_order (s : Sequential r w sig) {d : α → Nat} (hd : Depth d w)
    {x y : α} (hx : x ∈ w) (hy : y ∈ w) (lt : d x < d y) : r x < r y := by
  by_contra bad
  obtain ⟨z,hz,dz⟩ := hd.tight y hy (by omega)
  obtain ⟨v,hv,rv⟩ := s.match_cover hx hy (by omega) hz
  have dv := hd.drop x hx v hv
  exact rv.not_gt (s.depth_order hd hv.1 hz.1 (by omega))
termination_by d x
decreasing_by exact dv

/-- A chain above its bottom depth has exactly one next label. -/
def Sole (w : List α) (a x : α) := Covers w a x ∧ ∀ y, Covers w a y → y = x

theorem Sequential.inherit (s : Sequential r w sig) {a b x y : α}
    (ha : a ∈ w) (hb : b ∈ w) (ax : Sole w a x) (by' : Sole w b y)
    (ne : x ≠ y) : r a < r b ↔ r x < r y := by
  have step {u v p q : α} (hu : u ∈ w) (hv : v ∈ w)
      (up : Sole w u p) (vq : Sole w v q) (le : r u ≤ r v) : r p ≤ r q := by
    obtain ⟨z,hz,rz⟩ := s.match_cover hv hu le up.1
    exact vq.2 z hz ▸ rz
  constructor
  · intro lt
    exact lt_of_le_of_ne (step ha hb ax by' lt.le)
      (fun eq => ne (s.inj x ax.1.1 y by'.1.1 eq))
  · intro lt
    exact Nat.lt_of_not_ge fun le => lt.not_ge (step hb ha by' ax le)

/-- Comparing at the lowest common depth suffices throughout an
overlap of two disjoint chains of single-cover labels. -/
theorem Sequential.overlap (s : Sequential r w sig) (x y : Nat → α) (k : Nat)
    (mem : ∀ i ≤ k, x i ∈ w ∧ y i ∈ w ∧ x i ≠ y i)
    (steps : ∀ i < k, Sole w (x (i+1)) (x i) ∧ Sole w (y (i+1)) (y i)) :
    r (x k) < r (y k) ↔ r (x 0) < r (y 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨hx,hy,_⟩ := mem (k+1) le_rfl
    obtain ⟨ax,by'⟩ := steps k (by omega)
    exact (s.inherit hx hy ax by' (mem k (by omega)).2.2).trans
      (ih (fun i hi => mem i (by omega)) (fun i hi => steps i (by omega)))

end CompressedJump.Priority
