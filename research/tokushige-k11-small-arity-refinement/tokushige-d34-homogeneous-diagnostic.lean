import Std
namespace Tokushige34.SlotEnum

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).map (0::·) ++ ((words n).map (1::·) ++ (words n).map (2::·))

theorem words_mem (n : Nat) (w : List Nat) :
    w ∈ words n ↔ w.length = n ∧ ∀ a ∈ w, a < 3 := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words, List.mem_append, List.mem_map, ih]
      constructor
      · rintro (⟨⟨hl,ht⟩,ha⟩ | ⟨⟨hl,ht⟩,ha⟩ | ⟨⟨hl,ht⟩,ha⟩) <;>
          exact ⟨hl, by omega, ht⟩
      · rintro ⟨hl,ha,ht⟩
        have hh : 0 = a ∨ 1 = a ∨ 2 = a := by omega
        rcases hh with h | h | h
        · exact Or.inl ⟨⟨hl,ht⟩,h⟩
        · exact Or.inr (Or.inl ⟨⟨hl,ht⟩,h⟩)
        · exact Or.inr (Or.inr ⟨⟨hl,ht⟩,h⟩)

theorem nodup_prepend (n : Nat) (c : Nat) (h : (words n).Nodup) :
    ((words n).map (c::·)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ h
  intro a b hab hEq
  exact hab (List.cons.inj hEq).2

theorem different_ends (n c d : Nat) (h : c ≠ d) :
    ∀ a ∈ (words n).map (c::·), ∀ b ∈ (words n).map (d::·), a ≠ b := by
  intro a ha b hb hab
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact h (List.cons.inj hab).1

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words,List.nodup_append]
    exact ⟨nodup_prepend n 0 ih,⟨nodup_prepend n 1 ih,nodup_prepend n 2 ih,
      different_ends n 1 2 (by decide)⟩,fun a ha b hb => by
      rcases List.mem_append.mp hb with h | h
      · exact different_ends n 0 1 (by decide) a ha b h
      · exact different_ends n 0 2 (by decide) a ha b h⟩

def matchHistogram (w : List Nat) (x y z : Nat) : Bool :=
  w.count 0 == x && w.count 1 == y && w.count 2 == z

def testWords (x y z : Nat) : List (List Nat) :=
  (words (x+y+z)).filter (fun w => matchHistogram w x y z)

theorem testWords_mem (x y z : Nat) (w : List Nat) :
    w ∈ testWords x y z ↔
    (w.length = x+y+z ∧ ∀ a ∈ w, a < 3) ∧
    (w.count 0 = x ∧ w.count 1 = y ∧ w.count 2 = z) := by
  simp [testWords, words_mem, matchHistogram, Bool.and_eq_true, and_assoc]

theorem testWords_nodup (x y z : Nat) : (testWords x y z).Nodup := by
  exact List.Pairwise.filter _ (words_nodup _)

#print axioms testWords_mem
#print axioms testWords_nodup
end Tokushige34.SlotEnum

set_option maxHeartbeats 0
set_option maxRecDepth 120000
namespace Tokushige34.SlotEnum

def histLen (n a b c : Nat) : Nat :=
  ((words n).filter (fun w => matchHistogram w a b c)).length

theorem match0 (a b c : Nat) :
    (fun w => matchHistogram (0::w) a b c) =
      (fun w => (0<a) && matchHistogram w (a-1) b c) := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [matchHistogram,List.count_cons,Bool.and_eq_true_iff,beq_iff_eq]
  omega
theorem match1 (a b c : Nat) :
    (fun w => matchHistogram (1::w) a b c) =
      (fun w => (0<b) && matchHistogram w a (b-1) c) := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [matchHistogram,List.count_cons,Bool.and_eq_true_iff,beq_iff_eq]
  omega
theorem match2 (a b c : Nat) :
    (fun w => matchHistogram (2::w) a b c) =
      (fun w => (0<c) && matchHistogram w a b (c-1)) := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp [matchHistogram,List.count_cons,Bool.and_eq_true_iff,beq_iff_eq]
  omega

theorem filterAndLength {A : Type} (l : List A) (h : Bool) (f : A → Bool) :
    (l.filter (fun x => h && f x)).length = if h then (l.filter f).length else 0 := by
  cases h <;> simp

theorem histLen_succ (n a b c : Nat) :
    histLen (n+1) a b c =
      (if 0<a then histLen n (a-1) b c else 0) +
      (if 0<b then histLen n a (b-1) c else 0) +
      (if 0<c then histLen n a b (c-1) else 0) := by
  unfold histLen
  simp only [words,List.filter_append,List.filter_map,List.length_append,List.length_map,Function.comp_def]
  rw [match0,match1,match2]
  simp only [filterAndLength,decide_eq_true_eq]
  omega

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n
def multi (a b c : Nat) :=
  fact (a+b+c)/(fact a*fact b*fact c)
def multiStep (a b c : Nat) : Nat :=
  (if 0<a then multi (a-1) b c else 0) +
  (if 0<b then multi a (b-1) c else 0) +
  (if 0<c then multi a b (c-1) else 0)

def recurrenceSlice (a : Nat) : Bool :=
  (List.range (35-a)).all fun b =>
    (List.range (35-a-b)).all fun c =>
      if a+b+c=0 then true else multi a b c == multiStep a b c

theorem recurrenceChecks :
    (List.range 35).all recurrenceSlice = true := by decide

theorem multi_rec (a b c : Nat) (hl : a+b+c ≤ 34) (hp : 0<a+b+c) :
    multi a b c = multiStep a b c := by
  have e₁ := List.all_eq_true.mp recurrenceChecks a (List.mem_range.mpr (by omega))
  have e₂ := List.all_eq_true.mp e₁ b (List.mem_range.mpr (by omega))
  have e₃ := List.all_eq_true.mp e₂ c (List.mem_range.mpr (by omega))
  simp only [(show a+b+c≠0 by omega),ite_false,beq_iff_eq] at e₃
  exact e₃

theorem histLen_exact (n : Nat) (a b c : Nat) (hs : a+b+c=n) (hl : n≤34) :
    histLen n a b c = multi a b c := by
  induction n generalizing a b c with
  | zero =>
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    subst a b c
    rfl
  | succ n ih =>
    rw [histLen_succ,multi_rec _ _ _ (by omega) (by omega)]
    unfold multiStep
    have ha : (if 0<a then histLen n (a-1) b c else 0) =
        (if 0<a then multi (a-1) b c else 0) := by
      split
      · exact ih _ _ _ (by omega) (by omega)
      · rfl
    have hb : (if 0<b then histLen n a (b-1) c else 0) =
        (if 0<b then multi a (b-1) c else 0) := by
      split
      · exact ih _ _ _ (by omega) (by omega)
      · rfl
    have hc : (if 0<c then histLen n a b (c-1) else 0) =
        (if 0<c then multi a b (c-1) else 0) := by
      split
      · exact ih _ _ _ (by omega) (by omega)
      · rfl
    rw [ha,hb,hc]

theorem testWords_exact_cardinality (a b c : Nat) (h : a+b+c≤34) :
    (testWords a b c).length = multi a b c :=
  histLen_exact _ _ _ _ rfl h

theorem balanced34_mass : (testWords 12 11 11).length = 386826487145280 := by
  rw [testWords_exact_cardinality _ _ _ (by decide)]
  decide

#print axioms testWords_exact_cardinality
#print axioms balanced34_mass
end Tokushige34.SlotEnum
namespace Tokushige34.Slot

theorem transport {C T : Type} {a b : List C} (p : a.Perm b) :
    ∀ (test : List T), test.length = a.length →
    ∃ test', test.Perm test' ∧ (a.zip test).Perm (b.zip test') := by
  induction p with
  | nil =>
    intro test _
    exact ⟨test,List.Perm.refl _,List.Perm.refl _⟩
  | cons c p ih =>
    intro test h
    cases test with
    | nil => simp at h
    | cons t ts =>
      obtain ⟨new,hn,hzip⟩ := ih ts (by simpa using h)
      exact ⟨t::new,hn.cons _,hzip.cons _⟩
  | swap x y cs =>
    intro test h
    cases test with
    | nil => simp at h
    | cons s rest =>
      cases rest with
      | nil => simp at h
      | cons t ts =>
        exact ⟨t::s::ts,List.Perm.swap _ _ _,List.Perm.swap _ _ _⟩
  | trans p q ihp ihq =>
    intro test h
    obtain ⟨middle,ht,hm⟩ := ihp test h
    have hl := ht.length_eq
    have hmid := p.length_eq
    obtain ⟨final,hf,hff⟩ := ihq middle (by omega)
    exact ⟨final,ht.trans hf,hm.trans hff⟩

theorem same_sorted_hist_support {C T : Type} [BEq C] [LawfulBEq C]
    {a b : List C} (hcount : ∀ c, a.count c = b.count c)
    (test : List T) (h : test.length = a.length) :
    ∃ test', test.Perm test' ∧ (a.zip test).Perm (b.zip test') :=
  transport (List.perm_iff_count.mpr hcount) test h

#print axioms same_sorted_hist_support
end Tokushige34.Slot
namespace Tokushige34.Slot
variable {C T : Type}

def Good (a b : List C) (f : List T → List T) : Prop :=
  ∀ t, t.length = a.length → t.Perm (f t) ∧ (a.zip t).Perm (b.zip (f t))
def Inv (a : List C) (f g : List T → List T) : Prop :=
  ∀ t, t.length = a.length → g (f t) = t

def liftHead (f : List T → List T) : List T → List T
  | [] => []
  | x::xs => x::f xs

def swapHead : List T → List T
  | x::y::xs => y::x::xs
  | t => t

theorem good_lift (c : C) {a b : List C} {f : List T → List T} (h : Good a b f) :
    Good (c::a) (c::b) (liftHead f) := by
  intro t hl
  cases t with
  | nil => simp at hl
  | cons t ts =>
    obtain ⟨hp,hz⟩ := h ts (by simpa using hl)
    exact ⟨hp.cons _,hz.cons _⟩

theorem inv_lift (c : C) {a : List C} {f g : List T → List T} (h : Inv a f g) :
    Inv (c::a) (liftHead f) (liftHead g) := by
  intro t hl
  cases t with
  | nil => rfl
  | cons t ts =>
    change t::g (f ts) = t::ts
    rw [h ts (by simpa using hl)]

theorem good_swap (x y : C) (cs : List C) :
    Good (x::y::cs) (y::x::cs) (@swapHead T) := by
  intro t hl
  cases t with
  | nil => simp at hl
  | cons t ts =>
    cases ts with
    | nil => simp at hl
    | cons u us => exact ⟨List.Perm.swap _ _ _,List.Perm.swap _ _ _⟩

theorem inv_swap (cs : List C) :
    Inv cs (@swapHead T) (@swapHead T) := by
  intro t _
  cases t with
  | nil => rfl
  | cons t ts => cases ts <;> rfl

theorem transport_bijection (a b : List C) (p : a.Perm b) :
    ∃ f g : List T → List T, Good a b f ∧ Good b a g ∧ Inv a f g ∧ Inv b g f := by
  induction p with
  | nil => exact ⟨id,id,fun _ _ => ⟨List.Perm.refl _,List.Perm.refl _⟩,
                    fun _ _ => ⟨List.Perm.refl _,List.Perm.refl _⟩,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons c p ih =>
    obtain ⟨f,g,hf,hg,hfg,hgf⟩ := ih
    exact ⟨liftHead f,liftHead g,good_lift c hf,good_lift c hg,inv_lift c hfg,inv_lift c hgf⟩
  | swap x y cs => exact ⟨swapHead,swapHead,good_swap y x cs,good_swap x y cs,inv_swap _,inv_swap _⟩
  | @trans a b c p q ihp ihq =>
    obtain ⟨f,g,hf,hg,hfg,hgf⟩ := ihp
    obtain ⟨u,v,hu,hv,huv,hvu⟩ := ihq
    have fLen : ∀ t, t.length = a.length → (f t).length = b.length := by
      intro t hl
      rw [←(hf t hl).1.length_eq,hl,p.length_eq]
    have vLen : ∀ t, t.length = c.length → (v t).length = b.length := by
      intro t hl
      rw [←(hv t hl).1.length_eq,hl,q.length_eq]
    refine ⟨u ∘ f,g ∘ v,?_,?_,?_,?_⟩
    · intro t hl
      exact ⟨(hf t hl).1.trans (hu (f t) (fLen t hl)).1,
             (hf t hl).2.trans (hu (f t) (fLen t hl)).2⟩
    · intro t hl
      exact ⟨(hv t hl).1.trans (hg (v t) (vLen t hl)).1,
             (hv t hl).2.trans (hg (v t) (vLen t hl)).2⟩
    · intro t hl
      change g (v (u (f t))) = t
      rw [huv (f t) (fLen t hl), hfg t hl]
    · intro t hl
      change u (f (g (v t))) = t
      rw [hgf (v t) (vLen t hl), hvu t hl]

#print axioms transport_bijection
end Tokushige34.Slot

namespace Tokushige34.SlotEnum
open Tokushige34.Slot

theorem testWords_perm_member (a b c : Nat) (x y : List Nat)
    (h : x.Perm y) (hx : x ∈ testWords a b c) : y ∈ testWords a b c := by
  have e := (testWords_mem a b c x).mp hx
  apply (testWords_mem a b c y).mpr
  exact ⟨⟨h.length_eq.symm.trans e.1.1,fun z hz => e.1.2 z (h.mem_iff.mpr hz)⟩,
    (h.count_eq 0).symm.trans e.2.1,(h.count_eq 1).symm.trans e.2.2.1,
    (h.count_eq 2).symm.trans e.2.2.2⟩

theorem perm_sumNat (x y : List Nat) (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons v p ih => simp [ih]
  | swap x y zs => simp [Nat.add_comm,Nat.add_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

def hueHit (center test : List Nat) (hue : Nat) : Nat :=
  (center.zip test).countP (fun p => (p.2+3-p.1)%3 == hue)

theorem center_permutation_every_statistic
    (center1 center2 : List Nat) (h : center1.Perm center2)
    (a b c : Nat) (hsize : center1.length=a+b+c)
    (hue : Nat) (stat : Nat → Nat) :
    ((testWords a b c).map (fun w => stat (hueHit center1 w hue))).sum =
      ((testWords a b c).map (fun w => stat (hueHit center2 w hue))).sum := by
  obtain ⟨f,g,hf,hg,hfg,hgf⟩ := transport_bijection (T:=Nat) center1 center2 h
  let pool := testWords a b c
  have l1 (x : List Nat) (hx : x ∈ pool) : x.length = center1.length :=
    ((testWords_mem _ _ _ x).mp hx).1.1.trans hsize.symm
  have l2 (x : List Nat) (hx : x ∈ pool) : x.length = center2.length :=
    (l1 x hx).trans h.length_eq
  have nf : (pool.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (testWords_nodup a b c)
    intro x y hx hy hne hEq
    apply hne
    have e := congrArg g hEq
    rw [hfg x (l1 x hx),hfg y (l1 y hy)] at e
    exact e
  have p : (pool.map f).Perm pool := by
    apply (List.perm_ext_iff_of_nodup nf (testWords_nodup a b c)).mpr
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact testWords_perm_member a b c _ _ (hf x (l1 x hx)).1 hx
    · intro hy
      have hx := testWords_perm_member a b c _ _ (hg y (l2 y hy)).1 hy
      exact List.mem_map.mpr ⟨g y,hx,hgf y (l2 y hy)⟩
  have e : (pool.map fun w => stat (hueHit center1 w hue)) =
      pool.map (fun w => stat (hueHit center2 (f w) hue)) := by
    apply List.map_congr_left
    intro w hw
    exact congrArg stat ((hf w (l1 w hw)).2.countP_eq _)
  rw [e]
  have x := perm_sumNat _ _ (p.map (fun w => stat (hueHit center2 w hue)))
  rw [List.map_map] at x
  exact x

def canon (a b c : Nat) : List Nat :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

theorem counts_length3 (l : List Nat) (h : ∀ a ∈ l, a<3) :
    l.count 0+l.count 1+l.count 2=l.length := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    have t := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have e : v=0 ∨ v=1 ∨ v=2 := by omega
    rcases e with rfl|rfl|rfl <;> simp <;> omega

theorem canonical_center_perm (l : List Nat) (h : ∀ a ∈ l, a<3) :
    l.Perm (canon (l.count 0) (l.count 1) (l.count 2)) := by
  apply List.perm_iff_count.mpr
  intro x
  by_cases h0 : x = 0
  · subst x
    simp [canon,List.count_replicate]
  by_cases h1 : x = 1
  · subst x
    simp [canon,List.count_replicate]
  by_cases h2 : x = 2
  · subst x
    simp [canon,List.count_replicate]
  have hn : x ∉ l := by
    intro hh
    have q := h x hh
    omega
  simp [canon,List.count_replicate,List.count_eq_zero_of_not_mem hn,h0,h1,h2,Ne.symm h0,Ne.symm h1,Ne.symm h2]

theorem arbitrary_center_reduces_to_histogram
    (center : List Nat) (h : ∀ x ∈ center, x<3)
    (a b c : Nat) (hlen : center.length=a+b+c) (hue : Nat) (stat : Nat → Nat) :
    ((testWords a b c).map (fun w => stat (hueHit center w hue))).sum =
      ((testWords a b c).map (fun w => stat (hueHit
        (canon (center.count 0) (center.count 1) (center.count 2)) w hue))).sum :=
  center_permutation_every_statistic _ _ (canonical_center_perm center h) a b c hlen hue stat

#print axioms arbitrary_center_reduces_to_histogram
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum
abbrev Quota := Nat × Nat × Nat
def qsum (q : Quota) := q.1+q.2.1+q.2.2
def quota (w : List Nat) : Quota := (w.count 0,w.count 1,w.count 2)
def quotaWords (q : Quota) : List (List Nat) := testWords q.1 q.2.1 q.2.2
def qsub (q u : Quota) : Quota := (q.1-u.1,q.2.1-u.2.1,q.2.2-u.2.2)

theorem quotaWords_mem (q : Quota) (w : List Nat) :
    w ∈ quotaWords q ↔ w.length=qsum q ∧ (∀ x ∈ w, x<3) ∧ quota w=q := by
  rcases q with ⟨a,b,c⟩
  simp only [quotaWords,testWords_mem,qsum,quota,Prod.mk.injEq,and_assoc]

def rawCuts (q : Quota) : List Quota :=
  (List.range (q.1+1)).flatMap fun a =>
    (List.range (q.2.1+1)).flatMap fun b =>
      (List.range (q.2.2+1)).map fun c => (a,b,c)
def cuts (n : Nat) (q : Quota) : List Quota :=
  (rawCuts q).filter (fun u => qsum u == n)

theorem cuts_mem (u q : Quota) (n : Nat) :
    u ∈ cuts n q ↔ u.1≤q.1 ∧ u.2.1≤q.2.1 ∧ u.2.2≤q.2.2 ∧ qsum u=n := by
  rcases u with ⟨a,b,c⟩
  simp [cuts,rawCuts,List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_range,
    beq_iff_eq,Prod.mk.injEq,Nat.lt_succ_iff]
  constructor
  · rintro ⟨⟨x,hx,y,hy,z,hz,rfl,rfl,rfl⟩,h⟩
    exact ⟨hx,hy,hz,h⟩
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨⟨a,ha,b,hb,c,hc,rfl,rfl,rfl⟩,hd⟩

theorem rawCuts_nodup (q : Quota) : (rawCuts q).Nodup := by
  unfold rawCuts
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      intro x y hne he
      exact hne (congrArg (fun t : Quota => t.2.2) he)
    · apply List.Pairwise.imp _ List.nodup_range
      intro b d hbd x hx y hy he
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
      exact hbd (congrArg (fun t : Quota => t.2.1) he)
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hab x hx y hy he
    obtain ⟨c,_,hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨d,_,hy'⟩ := List.mem_flatMap.mp hy
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy'
    exact hab (congrArg Prod.fst he)

theorem cuts_nodup (n : Nat) (q : Quota) : (cuts n q).Nodup :=
  List.Pairwise.filter _ (rawCuts_nodup q)

def appendPool (a b : List (List Nat)) : List (List Nat) :=
  a.flatMap (fun x => b.map (fun y => x++y))
def splitPool (n : Nat) (q : Quota) : List (List Nat) :=
  (cuts n q).flatMap (fun u => appendPool (quotaWords u) (quotaWords (qsub q u)))

theorem split_at_same (n : Nat) (a b c d : List Nat)
    (ha : a.length=n) (hc : c.length=n) (h : a++b=c++d) : a=c ∧ b=d := by
  have ht := congrArg (List.take n) h
  have hd := congrArg (List.drop n) h
  rw [←ha,List.take_append_of_le_length (Nat.le_refl _),List.take_length,ha,
    ←hc,List.take_append_of_le_length (Nat.le_refl _),List.take_length] at ht
  rw [←ha,List.drop_left,ha,←hc,List.drop_left] at hd
  exact ⟨ht,hd⟩

theorem appendPool_nodup (a b : List (List Nat)) (ha : a.Nodup) (hb : b.Nodup)
    (n : Nat) (hl : ∀ x ∈ a, x.length=n) : (appendPool a b).Nodup := by
  unfold appendPool
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x hx
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hb
    intro y z hyz he
    exact hyz (split_at_same n x y x z (hl x hx) (hl x hx) he).2
  · apply List.Pairwise.imp_of_mem _ ha
    intro x z hx hz hne u hu v hv he
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hv
    exact hne (split_at_same n x y z t (hl x hx) (hl z hz) he).1

theorem splitPool_nodup (n : Nat) (q : Quota) : (splitPool n q).Nodup := by
  unfold splitPool
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u hu
    apply appendPool_nodup _ _ (testWords_nodup _ _ _) (testWords_nodup _ _ _) n
    intro y hy
    exact ((quotaWords_mem _ _).mp hy).1.trans ((cuts_mem _ _ _).mp hu).2.2.2
  · apply List.Pairwise.imp_of_mem _ (cuts_nodup n q)
    intro u v hu hv hne x hx y hy he
    obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp hy
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp ht
    have ea := (quotaWords_mem _ _).mp ha
    have ec := (quotaWords_mem _ _).mp hc
    have hna := ea.1.trans ((cuts_mem _ _ _).mp hu).2.2.2
    have hnc := ec.1.trans ((cuts_mem _ _ _).mp hv).2.2.2
    have ht := (split_at_same _ _ _ _ _ hna hnc he).1
    exact hne (ea.2.2.symm.trans ((congrArg quota ht).trans ec.2.2))

theorem quota_append (a b : List Nat) :
    quota (a++b) = ((quota a).1+(quota b).1,
    (quota a).2.1+(quota b).2.1,(quota a).2.2+(quota b).2.2) := by simp [quota]

theorem splitPool_perm (n : Nat) (q : Quota) (hn : n≤qsum q) :
    (splitPool n q).Perm (quotaWords q) := by
  apply (List.perm_ext_iff_of_nodup (splitPool_nodup n q) (testWords_nodup _ _ _)).mpr
  intro w
  constructor
  · intro hw
    obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨x,hx,hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
    have eu := (cuts_mem _ _ _).mp hu
    have ex := (quotaWords_mem _ _).mp hx
    have ey := (quotaWords_mem _ _).mp hy
    apply (quotaWords_mem _ _).mpr
    refine ⟨?_,?_,?_⟩
    · simp only [List.length_append,ex.1,ey.1,qsum,qsub]
      omega
    · intro z hz
      rcases List.mem_append.mp hz with h|h
      · exact ex.2.1 z h
      · exact ey.2.1 z h
    · rw [quota_append,ex.2.2,ey.2.2]
      rcases q with ⟨a,b,c⟩
      rcases u with ⟨d,e,f⟩
      simp only [Prod.mk.injEq,qsub]
      dsimp [qsum] at eu
      omega
  · intro hw
    have ew := (quotaWords_mem _ _).mp hw
    let x := w.take n
    let y := w.drop n
    have hxy : x++y=w := List.take_append_drop _ _
    let u := quota x
    have ex : ∀ z ∈ x,z<3 := by
      intro z hz
      apply ew.2.1
      rw [←hxy]
      exact List.mem_append_left _ hz
    have ey : ∀ z ∈ y,z<3 := by
      intro z hz
      apply ew.2.1
      rw [←hxy]
      exact List.mem_append_right _ hz
    have hxl : x.length=n := by simp [x,List.length_take,ew.1,Nat.min_eq_left hn]
    have hyl : y.length=qsum q-n := by simp [y,List.length_drop,ew.1]
    have hu : qsum u=n := (counts_length3 x ex).trans hxl
    have eh := (quota_append x y).symm
    rw [hxy,ew.2.2] at eh
    have hx0 : u.1≤q.1 := by rw [←eh]; exact Nat.le_add_right _ _
    have hx1 : u.2.1≤q.2.1 := by rw [←eh]; exact Nat.le_add_right _ _
    have hx2 : u.2.2≤q.2.2 := by rw [←eh]; exact Nat.le_add_right _ _
    have hyq : quota y=qsub q u := by
      rw [←eh]
      simp [qsub,u]
    apply List.mem_flatMap.mpr
    refine ⟨u,(cuts_mem _ _ _).mpr ⟨hx0,hx1,hx2,hu⟩,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨x,(quotaWords_mem _ _).mpr ⟨hxl.trans hu.symm,ex,rfl⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨y,(quotaWords_mem _ _).mpr ⟨?_,ey,hyq⟩,hxy⟩
    rw [←hyq]
    exact (counts_length3 y ey).symm

#print axioms splitPool_perm
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum

theorem map_sum_flatMap {A B : Type} (xs : List A) (f : A → List B) (g : B → Nat) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]

theorem splitSum (n : Nat) (q : Quota) (hn : n≤qsum q) (f : List Nat → List Nat → Nat) :
    ((quotaWords q).map (fun w => f (w.take n) (w.drop n))).sum =
      ((cuts n q).map fun u =>
        ((quotaWords u).map fun a =>
          ((quotaWords (qsub q u)).map (f a)).sum).sum).sum := by
  rw [←perm_sumNat _ _ ((splitPool_perm n q hn).map (fun w => f (w.take n) (w.drop n)))]
  simp only [splitPool,map_sum_flatMap,appendPool,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  have hlen : a.length=n := ((quotaWords_mem _ _).mp ha).1.trans ((cuts_mem _ _ _).mp hu).2.2.2
  change f ((a++b).take n) ((a++b).drop n) = f a b
  rw [←hlen,List.take_append_of_le_length (Nat.le_refl _),List.take_length,List.drop_left]

theorem map_const_sum {A : Type} (l : List A) (v : Nat) :
    (l.map (fun _ => v)).sum=l.length*v := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem tricutWeighted (n m : Nat) (q : Quota) (hn : n+m≤qsum q) (hq : qsum q≤34)
    (f : Quota → Quota → Quota → Nat) :
    ((quotaWords q).map (fun w =>
      f (quota (w.take n)) (quota ((w.drop n).take m)) (quota ((w.drop n).drop m)))).sum =
      ((cuts n q).map fun u => multi u.1 u.2.1 u.2.2 *
        ((cuts m (qsub q u)).map fun v =>
          let z := qsub (qsub q u) v
          multi v.1 v.2.1 v.2.2 * multi z.1 z.2.1 z.2.2 * f u v z).sum).sum := by
  rw [splitSum n q (by omega) (fun a b => f (quota a) (quota (b.take m)) (quota (b.drop m))) ]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have e := (cuts_mem u q n).mp hu
  have er : qsum (qsub q u) = qsum q-n := by
    unfold qsum qsub at *
    simp only at *
    omega
  have hm : m≤qsum (qsub q u) := by omega
  have hr : qsum (qsub q u)≤34 := by omega
  have hh :
      (quotaWords u).map (fun a =>
        ((quotaWords (qsub q u)).map (fun w => f (quota a) (quota (w.take m))
          (quota (w.drop m)))).sum) =
      (quotaWords u).map (fun _ =>
        ((cuts m (qsub q u)).map fun v =>
          let z := qsub (qsub q u) v
          multi v.1 v.2.1 v.2.2*multi z.1 z.2.1 z.2.2*f u v z).sum) := by
    apply List.map_congr_left
    intro a ha
    rw [((quotaWords_mem _ _).mp ha).2.2,
      splitSum m _ hm (fun b c => f u (quota b) (quota c))]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    let z := qsub (qsub q u) v
    have zz : qsum z≤34 := by
      have t := (cuts_mem v (qsub q u) m).mp hv
      dsimp [qsum,qsub,z]
      dsimp [qsum,qsub] at hr
      omega
    have vv : qsum v≤34 := by
      have t := (cuts_mem v (qsub q u) m).mp hv
      omega
    have eq :
        (quotaWords v).map (fun b => ((quotaWords z).map fun c => f u (quota b) (quota c)).sum) =
        (quotaWords v).map (fun _ => (quotaWords z).length * f u v z) := by
      apply List.map_congr_left
      intro b hb
      rw [((quotaWords_mem _ _).mp hb).2.2]
      have ec : (quotaWords z).map (fun c => f u v (quota c)) =
          (quotaWords z).map (fun _ => f u v z) := by
        apply List.map_congr_left
        intro c hc
        rw [((quotaWords_mem _ _).mp hc).2.2]
      rw [ec,map_const_sum]
    change ((quotaWords v).map (fun b => ((quotaWords z).map fun c => f u (quota b) (quota c)).sum)).sum =
      multi v.1 v.2.1 v.2.2 * multi z.1 z.2.1 z.2.2 * f u v z
    rw [eq,map_const_sum]
    unfold quotaWords
    rw [testWords_exact_cardinality _ _ _ vv,testWords_exact_cardinality _ _ _ zz,Nat.mul_assoc]
  rw [hh,map_const_sum]
  have uu : qsum u≤34 := by omega
  unfold quotaWords
  rw [testWords_exact_cardinality _ _ _ uu]

#print axioms tricutWeighted
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum
def slowMatrixCode (x y : Nat) : Nat :=
  let q : Quota := (12,11,11)
  ((cuts x q).map fun u => multi u.1 u.2.1 u.2.2 *
    ((cuts y (qsub q u)).map fun v =>
      let z := qsub (qsub q u) v
      (multi v.1 v.2.1 v.2.2 * multi z.1 z.2.1 z.2.2) <<< (49*(u.1+v.2.1+z.2.2))).sum).sum

theorem one_matrix_11_11 : slowMatrixCode 11 11 = 69933334229829413889340299710791198696248123403979200280874012363047806892570583670831097797901669886247044103752185647490291634081438709944281712253423059979772501427205718582298854360415423862111051126752630434414047785954050781170563090038768525109982874450084279414523043483710543591387350835701097500205681934186083465933965326060420791226148505618182443297347452078418450204511783116078010393342799429585927027302328978882418602179909301460040405208774252639979793480897822271589000 := by decide
#print axioms one_matrix_11_11
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum
def rawFastCuts (n : Nat) (q : Quota) : List Quota :=
  (List.range (q.1+1)).flatMap fun a =>
    (List.range (q.2.1+1)).map fun b => (a,b,n-a-b)
def fastCuts (n : Nat) (q : Quota) : List Quota :=
  (rawFastCuts n q).filter fun u => (u.2.2≤q.2.2) && (qsum u==n)

theorem rawFastCuts_nodup (n : Nat) (q : Quota) : (rawFastCuts n q).Nodup := by
  unfold rawFastCuts
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro x y hne he
    exact hne (congrArg (fun t : Quota => t.2.1) he)
  · apply List.Pairwise.imp _ List.nodup_range
    intro a b hab x hx y hy he
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst he)

theorem fastCuts_perm (n : Nat) (q : Quota) : (fastCuts n q).Perm (cuts n q) := by
  apply (List.perm_ext_iff_of_nodup
    (List.Pairwise.filter _ (rawFastCuts_nodup n q)) (cuts_nodup n q)).mpr
  intro u
  rcases u with ⟨a,b,c⟩
  rw [cuts_mem]
  simp [fastCuts,rawFastCuts,List.mem_filter,List.mem_flatMap,List.mem_map,
    List.mem_range,beq_iff_eq,Prod.mk.injEq,Nat.lt_succ_iff,qsum]
  constructor
  · rintro ⟨⟨x,hx,y,hy,rfl,rfl,hz⟩,hat,hs⟩
    exact ⟨hx,hy,hat,hs⟩
  · rintro ⟨ha,hb,hc,hs⟩
    exact ⟨⟨a,ha,b,hb,rfl,rfl,by omega⟩,hc,hs⟩

def fastMatrixCode (x y : Nat) : Nat :=
  let q : Quota := (12,11,11)
  ((fastCuts x q).map fun u => multi u.1 u.2.1 u.2.2 *
    ((fastCuts y (qsub q u)).map fun v =>
      let z := qsub (qsub q u) v
      (multi v.1 v.2.1 v.2.2 * multi z.1 z.2.1 z.2.2) <<< (49*(u.1+v.2.1+z.2.2))).sum).sum

theorem fastMatrixCode_sound (x y : Nat) : fastMatrixCode x y=slowMatrixCode x y := by
  unfold fastMatrixCode slowMatrixCode
  have e := perm_sumNat _ _ ((fastCuts_perm x (12,11,11)).map (fun u =>
    multi u.1 u.2.1 u.2.2 *
    ((fastCuts y (qsub (12,11,11) u)).map fun v =>
      let z := qsub (qsub (12,11,11) u) v
      (multi v.1 v.2.1 v.2.2 * multi z.1 z.2.1 z.2.2) <<< (49*(u.1+v.2.1+z.2.2))).sum))
  rw [e]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  congr 1
  exact perm_sumNat _ _ ((fastCuts_perm y (qsub (12,11,11) u)).map _)

#print axioms fastMatrixCode_sound
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum

theorem hueHit_append (a b x y : List Nat) (hue : Nat) (h : a.length=x.length) :
    hueHit (a++b) (x++y) hue = hueHit a x hue+hueHit b y hue := by
  unfold hueHit List.zip
  rw [List.zipWith_append h,List.countP_append]

theorem hueHit_const_zero (i : Nat) (hi : i<3) (w : List Nat)
    (hw : ∀ x∈w,x<3) :
    hueHit (List.replicate w.length i) w 0 = w.count i := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx := hw x List.mem_cons_self
    have ht z (hz : z ∈ xs) : z<3 := hw z (List.mem_cons_of_mem _ hz)
    change (((i,x)::(List.replicate xs.length i).zip xs).countP
      (fun p => (p.2+3-p.1)%3 == 0)) = (x::xs).count i
    rw [List.countP_cons,List.count_cons]
    change hueHit (List.replicate xs.length i) xs 0 + (if (x+3-i)%3==0 then 1 else 0) =
      xs.count i + (if x==i then 1 else 0)
    have h : (x+3-i)%3=0 ↔ x=i := by omega
    rw [ih ht]
    simp only [beq_iff_eq,h]

theorem hueHit_canon_zero (a b c : Nat) (w : List Nat)
    (hw : ∀ x∈w,x<3) (hl : w.length=a+b+c) :
    hueHit (canon a b c) w 0 =
      (w.take a).count 0+((w.drop a).take b).count 1+((w.drop a).drop b).count 2 := by
  let x := w.take a
  let y := (w.drop a).take b
  let z := (w.drop a).drop b
  have lenX : x.length=a := by simp [x,hl,Nat.min_eq_left (show a≤a+b+c by omega)]
  have lenY : y.length=b := by
    simp only [y,List.length_take,List.length_drop,hl]
    omega
  have lenZ : z.length=c := by
    simp only [z,List.length_drop,hl]
    omega
  have yz : y++z=w.drop a := List.take_append_drop _ _
  have xyz : (x++y)++z=w := by
    rw [List.append_assoc,yz]
    exact List.take_append_drop _ _
  have hx : ∀ t∈x,t<3 := by
    intro t ht
    apply hw
    rw [←xyz]
    exact List.mem_append_left _ (List.mem_append_left _ ht)
  have hy : ∀ t∈y,t<3 := by
    intro t ht
    apply hw
    rw [←xyz]
    exact List.mem_append_left _ (List.mem_append_right _ ht)
  have hz : ∀ t∈z,t<3 := by
    intro t ht
    apply hw
    rw [←xyz]
    exact List.mem_append_right _ ht
  change hueHit (canon a b c) w 0 = x.count 0+y.count 1+z.count 2
  have he := congrArg (fun u => hueHit (canon a b c) u 0) xyz.symm
  rw [he]
  unfold canon
  rw [hueHit_append _ _ _ _ _ (by simp [lenX,lenY]),
    hueHit_append _ _ _ _ _ (by simp [lenX])]
  rw [←lenX,←lenY,←lenZ,hueHit_const_zero _ (by decide) _ hx,
    hueHit_const_zero _ (by decide) _ hy,hueHit_const_zero _ (by decide) _ hz]

theorem diagonal_weighted_formula (x y z : Nat) (q : Quota)
    (h : x+y+z=qsum q) (hq : qsum q≤34) (f : Nat → Nat) :
    ((quotaWords q).map (fun w => f (hueHit (canon x y z) w 0))).sum =
      ((cuts x q).map fun u => multi u.1 u.2.1 u.2.2 *
        ((cuts y (qsub q u)).map fun v =>
          let t := qsub (qsub q u) v
          multi v.1 v.2.1 v.2.2 * multi t.1 t.2.1 t.2.2 *
            f (u.1+v.2.1+t.2.2)).sum).sum := by
  let fn := fun u v t : Quota => f (u.1+v.2.1+t.2.2)
  have eq := tricutWeighted x y q (by omega) hq fn
  rw [←eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro w hw
  have wv := (quotaWords_mem _ _).mp hw
  rw [hueHit_canon_zero x y z w wv.2.1 (wv.1.trans h.symm)]
  rfl

#print axioms diagonal_weighted_formula
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum
theorem matrixCode_expect (x y z : Nat) (h : x+y+z=34) :
    ((quotaWords (12,11,11)).map (fun w => 1 <<< (49*hueHit (canon x y z) w 0))).sum =
      slowMatrixCode x y := by
  refine (diagonal_weighted_formula x y z (12,11,11) h (by decide)
    (fun k => 1 <<< (49*k))).trans ?_
  unfold slowMatrixCode
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro v _
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
#print axioms matrixCode_expect
end Tokushige34.SlotEnum

namespace Tokushige34.SlotEnum
theorem one_physical_full_code :
    ((quotaWords (12,11,11)).map (fun w =>
      1 <<< (49*hueHit (canon 11 11 12) w 0))).sum = 69933334229829413889340299710791198696248123403979200280874012363047806892570583670831097797901669886247044103752185647490291634081438709944281712253423059979772501427205718582298854360415423862111051126752630434414047785954050781170563090038768525109982874450084279414523043483710543591387350835701097500205681934186083465933965326060420791226148505618182443297347452078418450204511783116078010393342799429585927027302328978882418602179909301460040405208774252639979793480897822271589000 :=
    (matrixCode_expect 11 11 12 (by decide)).trans one_matrix_11_11
def jump5 (a b c : Nat) : Nat :=
  ([0,1,2].map fun h => ((testWords 2 2 1).map fun w =>
    if 4 ≤ hueHit (canon a b c) w h then 1 else 0).sum).sum
theorem small_balance_failure : jump5 1 1 3 = 6 ∧ jump5 1 2 2 = 5 := by decide

theorem three_event_union {A : Type} (pool : List A) (p q r : A → Bool) :
    (pool.map fun x => if p x || q x || r x then 1 else 0).sum ≤
      (pool.map fun x => if p x then 1 else 0).sum+
      (pool.map fun x => if q x then 1 else 0).sum+
      (pool.map fun x => if r x then 1 else 0).sum := by
  induction pool with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp [hp,hq,hr] at * <;> omega

#print axioms one_physical_full_code
#print axioms small_balance_failure
#print axioms three_event_union
end Tokushige34.SlotEnum
