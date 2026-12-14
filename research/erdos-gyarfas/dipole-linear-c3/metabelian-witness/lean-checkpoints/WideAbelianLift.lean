import ThetaLift
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Abel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace WideAbelianLift
open EGThetaInit

universe u v
variable {V : Type u} {M : Type v} [AddCommGroup M]

inductive Kind | A | B | C deriving DecidableEq
inductive Site (q : Nat) | port (b : Bool) | inner (k : Kind) (i : Fin q) deriving DecidableEq

structure Segment (M : Type v) where
  src : Bool × M
  dest : Bool × M
  kind : Kind
  anchor : M
  backwards : Bool

def port (f : Site q × M → V) (x : Bool × M) : V := f (.port x.1,x.2)

def inside (f : Site q × M → V) (k : Kind) (x : M) : List V :=
  (List.finRange q).map (fun i => f (.inner k i,x))

def segmentInside (f : Site q × M → V) (s : Segment M) : List V :=
  if s.backwards then (inside f s.kind s.anchor).reverse else inside f s.kind s.anchor

def block (f : Site q × M → V) (s : Segment M) : Block V Kind :=
  ⟨port f s.src, port f s.dest, segmentInside f s, s.kind, port f (false,s.anchor)⟩

theorem inner_mem {q : Nat} {f : Site q × M → V} {s : Segment M} {x : V}
    (hx : x ∈ segmentInside f s) :
    ∃ i, f (.inner s.kind i,s.anchor) = x := by
  unfold segmentInside at hx
  split at hx
  · rw [List.mem_reverse] at hx
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact ⟨i,hi⟩
  · obtain ⟨i,_,hi⟩ := List.mem_map.mp hx
    exact ⟨i,hi⟩

theorem block_nodup {q : Nat} {f : Site q × M → V} (hf : Function.Injective f)
    (s : Segment M) : (block f s).emit.Nodup := by
  change (port f s.src :: segmentInside f s).Nodup
  apply List.nodup_cons.mpr
  constructor
  · intro h
    obtain ⟨i,hi⟩ := inner_mem h
    have h' := congrArg Prod.fst (hf hi)
    cases h'
  · have h : (inside f s.kind s.anchor).Nodup := by
      apply List.Nodup.map _ (List.nodup_finRange q)
      intro i j he
      have h' := congrArg Prod.fst (hf he)
      cases h'
      rfl
    unfold segmentInside
    split
    · exact nodup_reverse h
    · exact h

def Sep (a b : Segment M) : Prop :=
  a.src ≠ b.src ∧ (a.kind ≠ b.kind ∨ a.anchor ≠ b.anchor)

theorem disjoint {q : Nat} {f : Site q × M → V} (hf : Function.Injective f)
    {a b : Segment M} (h : Sep a b) : DisjointEmit (block f a) (block f b) := by
  intro x ha hb
  rcases List.mem_cons.mp ha with he | ha
  · rcases List.mem_cons.mp hb with he' | hb
    · have H := hf (he.symm.trans he')
      exact h.1 (Prod.ext ((Site.port.inj (congrArg Prod.fst H))) (congrArg (fun z : Site q × M => z.2) H))
    · obtain ⟨j,hj⟩ := inner_mem hb
      have H := congrArg Prod.fst (hf (hj.trans he))
      cases H
  · obtain ⟨i,hi⟩ := inner_mem ha
    rcases List.mem_cons.mp hb with he | hb
    · have H := congrArg Prod.fst (hf (hi.trans he))
      cases H
    · obtain ⟨j,hj⟩ := inner_mem hb
      have H := hf (hi.trans hj.symm)
      rcases h.2 with hk | hx
      · exact hk (Site.inner.inj (congrArg Prod.fst H)).1
      · exact hx (congrArg Prod.snd H)

theorem block_len (f : Site q × M → V) (s : Segment M) :
    (block f s).emit.length = q+1 := by
  change (port f s.src :: segmentInside f s).length = q+1
  simp only [List.length_cons, segmentInside]
  split <;> simp [inside]

def Apos (a x : M) : Segment M := ⟨(false,x),(false,x+a),.A,x,false⟩
def Bpos (b x : M) : Segment M := ⟨(true,x),(true,x+b),.B,x,false⟩
def Cpos (x : M) : Segment M := ⟨(false,x),(true,x),.C,x,false⟩
def rev (s : Segment M) : Segment M := ⟨s.dest,s.src,s.kind,s.anchor,!s.backwards⟩

def Routed (E : V → V → Prop) (f : Site q × M → V) (s : Segment M) : Prop :=
  Route E (port f s.src) (segmentInside f s) (port f s.dest)

theorem reverse_routed {E : V → V → Prop} {q : Nat} {f : Site q × M → V} {s : Segment M}
    (sym : ∀ {x y}, E x y → E y x) (h : Routed E f s) : Routed E f (rev s) := by
  have hr := route_reverse sym h
  unfold Routed rev
  unfold segmentInside at hr ⊢
  cases hs : s.backwards <;> simp [hs] at hr ⊢ <;> exact hr

theorem prepend {E : V → V → Prop} {q : Nat} {f : Site q × M → V} {s : Segment M}
    {left next finish : Bool × M} {rest : List (Block V Kind)}
    (h : Routed E f s) (hleft : s.src = left) (hnext : s.dest = next)
    (tail : Itinerary E (port f next) rest (port f finish)) :
    Itinerary E (port f left) (block f s :: rest) (port f finish) := by
  rw [← hleft, ← hnext] at *
  exact Itinerary.next (b := block f s) h tail

def HasCycle (E : V → V → Prop) (n : Nat) : Prop :=
  ∃ (x : V) (p : List V), SimpleCycle E x p ∧ (x :: p).length = n

theorem paste {E : V → V → Prop} {q : Nat} {f : Site q × M → V} (hf : Function.Injective f)
    {ss : List (Segment M)} {x : Bool × M} {n : Nat}
    (h : Itinerary E (port f x) (ss.map (block f)) (port f x))
    (sep : ss.Pairwise Sep) (hsize : ss.length*(q+1)=n) (hmin : 3 ≤ n) : HasCycle E n := by
  let bs := ss.map (block f)
  have hh : (expand bs).length = n := by
    rw [expand_length (fun b hb => by
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
      exact block_len _ _), List.length_map, hsize]
  have hn : (expand bs).Nodup := by
    apply expand_nodup
    · intro b hb
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
      exact block_nodup hf _
    · apply List.pairwise_map.mpr
      exact sep.imp (disjoint hf)
  rcases walk_read (itinerary_walk h) with ⟨he,_⟩ | ⟨p,he,hp⟩
  · rw [he] at hh
    simp at hh
    omega
  · rw [he] at hn hh
    exact ⟨port f x,p,⟨hn,hp,by simp only [List.length_cons] at hh; omega⟩,hh⟩

def equalList (a : M) : List (Segment M) :=
  [Apos a 0,Cpos a,rev (Bpos a 0),rev (Cpos 0)]

def oppositeList (a : M) : List (Segment M) :=
  [Apos a 0,Cpos a,Bpos (-a) a,rev (Cpos 0)]

def commList (a b : M) : List (Segment M) :=
  [Apos a 0,Cpos a,Bpos b a,rev (Cpos (a+b)),rev (Apos a b),
    Cpos b,rev (Bpos b 0),rev (Cpos 0)]

variable {E : V → V → Prop} {q : Nat} {f : Site q×M → V}

theorem equal_cycle (hf : Function.Injective f) (hq : 3 ≤ q+1)
    (sym : ∀ {x y}, E x y → E y x) (a : M) (ha : a ≠ 0)
    (pa : ∀ x, Routed E f (Apos a x))
    (pb : ∀ x, Routed E f (Bpos a x))
    (pc : ∀ x, Routed E f (Cpos x)) :
    HasCycle E (4*(q+1)) := by
  have hs : (equalList a).Pairwise Sep := by
    simp [equalList, Sep, Apos, Bpos, Cpos, rev, List.pairwise_cons, ha, Ne.symm ha]
  apply paste hf (ss := equalList a) (x := (false,0)) (n := 4*(q+1)) _ hs rfl (by omega)
  unfold equalList
  refine prepend (pa 0) rfl (next := (false,a)) (by simp [Apos]) ?_
  refine prepend (pc a) rfl (next := (true,a)) rfl ?_
  refine prepend (reverse_routed sym (pb 0)) (by simp [rev,Bpos]) (next := (true,0)) rfl ?_
  exact prepend (reverse_routed sym (pc 0)) rfl rfl (.nil _)

theorem opposite_cycle (hf : Function.Injective f) (hq : 3 ≤ q+1)
    (sym : ∀ {x y}, E x y → E y x) (a : M) (ha : a ≠ 0)
    (pa : ∀ x, Routed E f (Apos a x))
    (pb : ∀ x, Routed E f (Bpos (-a) x))
    (pc : ∀ x, Routed E f (Cpos x)) :
    HasCycle E (4*(q+1)) := by
  have hs : (oppositeList a).Pairwise Sep := by
    simp [oppositeList, Sep, Apos, Bpos, Cpos, rev, List.pairwise_cons, ha, Ne.symm ha]
  apply paste hf (ss := oppositeList a) (x := (false,0)) (n := 4*(q+1)) _ hs rfl (by omega)
  unfold oppositeList
  refine prepend (pa 0) rfl (next := (false,a)) (by simp [Apos]) ?_
  refine prepend (pc a) rfl (next := (true,a)) rfl ?_
  refine prepend (pb a) rfl (next := (true,0)) (by simp [Bpos]) ?_
  exact prepend (reverse_routed sym (pc 0)) rfl rfl (.nil _)

theorem comm_cycle (hf : Function.Injective f) (hq : 3 ≤ q+1)
    (sym : ∀ {x y}, E x y → E y x) (a b : M) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hsum : a+b ≠ 0)
    (pa : ∀ x, Routed E f (Apos a x))
    (pb : ∀ x, Routed E f (Bpos b x))
    (pc : ∀ x, Routed E f (Cpos x)) :
    HasCycle E (8*(q+1)) := by
  have haa : a+b ≠ a := by simpa using hb
  have hbb : a+b ≠ b := by simpa [add_comm a b] using ha
  have hs : (commList a b).Pairwise Sep := by
    simp [commList, Sep, Apos, Bpos, Cpos, rev, List.pairwise_cons, ha, hb, hab,
      Ne.symm ha, Ne.symm hb, Ne.symm hab, hsum, Ne.symm hsum, haa, Ne.symm haa,
      hbb, Ne.symm hbb, add_comm b a]
  apply paste hf (ss := commList a b) (x := (false,0)) (n := 8*(q+1)) _ hs rfl (by omega)
  unfold commList
  refine prepend (pa 0) rfl (next := (false,a)) (by simp [Apos]) ?_
  refine prepend (pc a) rfl (next := (true,a)) rfl ?_
  refine prepend (pb a) rfl (next := (true,a+b)) rfl ?_
  refine prepend (reverse_routed sym (pc (a+b))) rfl (next := (false,a+b)) rfl ?_
  refine prepend (reverse_routed sym (pa b)) (by simp [rev,Apos,add_comm]) (next := (false,b)) rfl ?_
  refine prepend (pc b) rfl (next := (true,b)) rfl ?_
  refine prepend (reverse_routed sym (pb 0)) (by simp [rev,Bpos]) (next := (true,0)) rfl ?_
  exact prepend (reverse_routed sym (pc 0)) rfl rfl (.nil _)

/-- Assemble direct petals, the two signed four-block tapes, or the
eight-block commutator into actual simple cycles. The common connector
has already been given a shared fiber coordinate. -/
theorem two_cycles_connector (hf : Function.Injective f) (hq : 3 ≤ q+1)
    (sym : ∀ {x y}, E x y → E y x) (a b : M)
    (pa : ∀ x, Routed E f (Apos a x))
    (pb : ∀ x, Routed E f (Bpos b x))
    (pc : ∀ x, Routed E f (Cpos x)) :
    HasCycle E (q+1) ∨ HasCycle E (4*(q+1)) ∨ HasCycle E (8*(q+1)) := by
  by_cases ha : a=0
  · subst a
    apply Or.inl
    apply paste hf (ss := [Apos (0:M) 0]) (x := (false,0)) _ (by simp) (by simp) hq
    exact prepend (pa 0) rfl (by simp [Apos]) (.nil _)
  by_cases hb : b=0
  · subst b
    apply Or.inl
    apply paste hf (ss := [Bpos (0:M) 0]) (x := (true,0)) _ (by simp) (by simp) hq
    exact prepend (pb 0) rfl (by simp [Bpos]) (.nil _)
  by_cases he : a=b
  · subst b
    exact Or.inr (Or.inl (equal_cycle hf hq sym a ha pa pb pc))
  by_cases hz : a+b=0
  · have hz' : b = -a := eq_neg_of_add_eq_zero_right hz
    subst b
    exact Or.inr (Or.inl (opposite_cycle hf hq sym a ha pa pb pc))
  exact Or.inr (Or.inr (comm_cycle hf hq sym a b ha hb he hz pa pb pc))

def shiftRight : Site q → Bool
  | .port b => b
  | .inner .B _ => true
  | .inner .A _ => false
  | .inner .C _ => false

def bridgeGauge (f : Site q×M → V) (c : M) (u : Site q×M) : V :=
  f (u.1, if shiftRight u.1 then u.2+c else u.2)

theorem bridge_gauge_inj (hf : Function.Injective f) (c : M) :
    Function.Injective (bridgeGauge f c) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  have H := hf h
  have e : s=t := congrArg (fun u : Site q × M => u.1) H
  subst t
  have h' := congrArg (fun u : Site q × M => u.2) H
  change (if shiftRight s then x+c else x) =
     (if shiftRight s then y+c else y) at h'
  have : x=y := by
    split at h' <;> simpa using h'
  rw [this]

/-- Explicit connector transport: the right petal uses the connector's
translation to match fiber coordinates; actual adjacency and all slot
injectivity are preserved. -/
theorem two_cycles_connector_voltage (hf : Function.Injective f) (hq : 3 ≤ q+1)
    (sym : ∀ {x y}, E x y → E y x) (a b c : M)
    (pa : ∀ x, Routed E f (Apos a x))
    (pb : ∀ x, Routed E f (Bpos b x))
    (pc : ∀ x, Route E (port f (false,x)) (inside f .C x) (port f (true,x+c))) :
    HasCycle E (q+1) ∨ HasCycle E (4*(q+1)) ∨ HasCycle E (8*(q+1)) := by
  apply two_cycles_connector (bridge_gauge_inj hf c) hq sym a b
  · intro x
    exact pa x
  · intro x
    have he : (x+b)+c = (x+c)+b := by abel
    simpa only [Routed, Bpos, segmentInside, if_false, Bool.false_eq_true, inside, port,
      bridgeGauge, shiftRight, if_true, he] using pb (x+c)
  · intro x
    exact pc x

theorem two_cycles_connector_dyadic (hf : Function.Injective f) (qk : q+1 = 2^k)
    (hq : 3 ≤ q+1) (sym : ∀ {x y}, E x y → E y x) (a b c : M)
    (pa : ∀ x, Routed E f (Apos a x))
    (pb : ∀ x, Routed E f (Bpos b x))
    (pc : ∀ x, Route E (port f (false,x)) (inside f .C x) (port f (true,x+c))) :
    ∃ j, HasCycle E (2^j) := by
  obtain h | h | h := two_cycles_connector_voltage hf hq sym a b c pa pb pc
  · exact ⟨k, qk ▸ h⟩
  · refine ⟨2+k,?_⟩
    rw [Nat.pow_add]
    exact qk ▸ h
  · refine ⟨3+k,?_⟩
    rw [Nat.pow_add]
    exact qk ▸ h

#print axioms two_cycles_connector_voltage
#print axioms two_cycles_connector_dyadic
#print axioms two_cycles_connector
#print axioms paste
end WideAbelianLift

