import BaseOneUniversalTapes
import Mathlib.Algebra.Field.Basic
import Mathlib.GroupTheory.OrderOfElement


namespace BaseOneCatalogue

abbrev Poly := List Int

def value {K : Type*} [Ring K] (x : K) : Poly → K
  | [] => 0
  | c :: cs => (c : K) + x * value x cs

def plus : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b) :: plus p q

def scale (c : Int) (p : Poly) : Poly := p.map (c * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | c::p, q => plus (scale c q) (0 :: mul p q)

def shrink : Poly → Poly
  | [] => []
  | c::p => match shrink p with
    | [] => if c = 0 then [] else [c]
    | a::q => c::a::q

theorem value_plus {K : Type*} [CommRing K] (x : K) (p q : Poly) :
    value x (plus p q) = value x p + value x q := by
  induction p generalizing q with
  | nil => simp [plus, value]
  | cons c p ih =>
    cases q with
    | nil => simp [plus, value]
    | cons d q => simp [plus, value, ih, mul_add]; ring

theorem value_scale {K : Type*} [CommRing K] (x : K) (c : Int) (p : Poly) :
    value x (scale c p) = (c : K) * value x p := by
  induction p with
  | nil => simp [value, scale]
  | cons a p ih =>
    change (↑(c*a) : K) + x * value x (scale c p) =
      (c : K) * ((a : K) + x * value x p)
    rw [Int.cast_mul,ih]
    ring

theorem value_mul {K : Type*} [CommRing K] (x : K) (p q : Poly) :
    value x (mul p q) = value x p * value x q := by
  induction p with
  | nil => simp [value, mul]
  | cons a p ih =>
    simp only [mul, value_plus, value_scale, value, Int.cast_zero, zero_add, ih]
    ring

theorem value_shrink {K : Type*} [Ring K] (x : K) (p : Poly) :
    value x (shrink p) = value x p := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    unfold shrink
    cases e : shrink p with
    | nil =>
      rw [e] at ih
      have hp : value x p = 0 := ih.symm
      by_cases h0 : c=0 <;> simp [h0,value,hp]
    | cons a q =>
      rw [e] at ih
      simpa only [value] using congrArg (fun y : K => (c : K)+x*y) ih

def combination (ps qs : List Poly) : Poly :=
  (ps.zipWith mul qs).foldr plus []

theorem value_combination_zero {K : Type*} [CommRing K] (x : K)
    (ps qs : List Poly) (h : ∀ p ∈ ps, value x p = 0) :
    value x (combination ps qs) = 0 := by
  induction ps generalizing qs with
  | nil => simp [combination, value]
  | cons p ps ih =>
    cases qs with
    | nil => simp [combination,value]
    | cons q qs =>
      change value x (plus (mul p q) (combination ps qs)) = 0
      rw [value_plus,value_mul,h p (by simp),zero_mul,zero_add]
      exact ih _ (fun a ha => h a (by simp [ha]))

theorem value_combination_eq {K : Type*} [CommRing K] (x : K)
    (ps qs : List Poly) (target : Poly)
    (ht : shrink (combination ps qs) = shrink target)
    (h : ∀ p ∈ ps, value x p = 0) :
    value x target = 0 := by
  rw [← value_shrink x target, ←ht,value_shrink, value_combination_zero x ps qs h]

def pow (p : Poly) : Nat → Poly
  | 0 => [1]
  | n+1 => mul p (pow p n)

theorem value_pow {K : Type*} [CommRing K] (x : K) (p : Poly) (n : Nat) :
    value x (pow p n) = (value x p)^n := by
  induction n with
  | zero => simp [pow,value]
  | succ n ih => rw [pow,value_mul,ih,pow_succ,mul_comm]

def basic (a b : Nat) : Poly := mul (pow [0,1] a) (pow [-1,1] b)

theorem value_basic {K : Type*} [CommRing K] (x : K) (a b : Nat) :
    value x (basic a b) = x^a * (x-1)^b := by
  simp only [basic,value_mul,value_pow,value,Int.cast_zero,Int.cast_one,
    mul_zero,add_zero,mul_one,zero_add,Int.cast_neg]
  rw [sub_eq_add_neg, add_comm (-1)]

-- The integer D is certified as a product of factors of known residue cases.
theorem some_factor_zero {K : Type*} [Field K] (ns : List Int)
    (h : (Int.cast ns.prod : K) = 0) :
    ∃ n ∈ ns, (n : K) = 0 := by
  induction ns with
  | nil => simp at h
  | cons n ns ih =>
    rw [List.prod_cons,Int.cast_mul,mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨n,by simp,h⟩
    · obtain ⟨d,hd,he⟩ := ih h
      exact ⟨d,by simp [hd],he⟩

structure ResidueCert where
  n : Int
  a : Nat
  b : Nat
  multiplier : Poly
  cofactor : List Poly

def ResidueCert.target (r : ResidueCert) : Poly :=
  plus (basic r.a r.b) (scale r.n r.multiplier)

structure Obstruction where
  a : Nat
  b : Nat
  twoPower : Nat
  cases : List ResidueCert
  cofactor : List Poly

def Obstruction.number (c : Obstruction) : Int :=
  (2:Int)^c.twoPower * (c.cases.map (·.n)).prod

def Obstruction.target (c : Obstruction) : Poly :=
  scale c.number (basic c.a c.b)

def Obstruction.valid (c : Obstruction) (ps : List Poly) : Bool :=
  decide (shrink (combination ps c.cofactor) = shrink c.target) &&
  c.cases.all (fun r => decide (shrink (combination ps r.cofactor) = shrink r.target))

theorem Obstruction.sound (c : Obstruction) (ps : List Poly) (h : c.valid ps = true)
    {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (hx1 : x ≠ 1) (hodd : (2:K) ≠ 0)
    (hz : ∀ p ∈ ps, value x p = 0) : False := by
  have hmain : shrink (combination ps c.cofactor) = shrink c.target := by
    simpa only [decide_eq_true_eq] using
      (Bool.and_eq_true_iff.mp h).1
  have hd := value_combination_eq x ps c.cofactor _ hmain hz
  have hn : (c.number : K) = 0 := by
    rw [Obstruction.target,value_scale,value_basic] at hd
    exact (mul_eq_zero.mp hd).resolve_right
      (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx1)))
  rw [Obstruction.number,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_eq_zero] at hn
  have hf : (Int.cast (c.cases.map (·.n)).prod : K) = 0 :=
    hn.resolve_left (pow_ne_zero _ hodd)
  obtain ⟨n,hnmem,hn0⟩ := some_factor_zero _ hf
  obtain ⟨r,hr,hrn⟩ := List.mem_map.mp hnmem
  have hcert : shrink (combination ps r.cofactor) = shrink r.target := by
    have hi := (Bool.and_eq_true_iff.mp h).2
    exact of_decide_eq_true (List.all_eq_true.mp hi r hr)
  have hr0 := value_combination_eq x ps r.cofactor _ hcert hz
  rw [ResidueCert.target,value_plus,value_basic,value_scale,hrn,hn0,zero_mul,add_zero] at hr0
  exact mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx1)) hr0

#print axioms Obstruction.sound
end BaseOneCatalogue

namespace BaseOneCatalogue
open BaseOneTape

structure FractionForm where
  numerator : Poly
  denomPower : Nat

def monomial (c : Int) (k : Nat) : Poly := List.replicate k 0 ++ [c]

theorem value_monomial {K : Type*} [CommRing K] (x : K) (c : Int) (k : Nat) :
    value x (monomial c k) = x^k * (c : K) := by
  induction k with
  | zero => simp [monomial,value]
  | succ k ih =>
    change (↑(0:Int) : K) + x * value x (monomial c k) = x^(k+1) * (c : K)
    rw [Int.cast_zero,zero_add,ih,pow_succ']
    ring

def stepForm (side timesX : Bool) (shift : Int) (p : FractionForm) : FractionForm :=
  if side then
    ⟨plus p.numerator (monomial (-shift) p.denomPower),
       if timesX then p.denomPower+1 else p.denomPower⟩
  else
    ⟨plus (if timesX then 0::p.numerator else p.numerator)
      (monomial shift p.denomPower),p.denomPower⟩

def physicalStep {K : Type*} [Field K] (x : K) (side timesX : Bool) (shift : Int)
    (v : K) : K :=
  if side then (if timesX then x⁻¹ else 1)*(v-(shift : K))
  else (if timesX then x else 1)*v+(shift : K)

def Represents {K : Type*} [Field K] (x : K) (p : FractionForm) (v : K) : Prop :=
  BaseOneCatalogue.value x p.numerator = x^p.denomPower * v

theorem stepForm_rep {K : Type*} [Field K] (x : K) (hx : x ≠ 0)
    (side timesX : Bool) (shift : Int) (p : FractionForm) (v : K)
    (hp : Represents x p v) :
    Represents x (stepForm side timesX shift p) (physicalStep x side timesX shift v) := by
  unfold Represents at hp ⊢
  cases side <;> cases timesX <;> simp [stepForm,physicalStep,value_plus,
    value_monomial, Int.cast_neg, BaseOneCatalogue.value, hp, pow_succ, mul_assoc, hx]
  all_goals ring

abbrev State := Bool × FractionForm × FractionForm × FractionForm
abbrev Row := Poly × Poly × Poly

def shift1 : Label → Bool × Int
  | .id => (false,0)
  | .a => (false,1)
  | .b => (true,0)

def shift2 : Label → Bool × Int
  | .id => (false,0)
  | .a => (true,0)
  | .b => (false,1)

def shift3 : Label → Bool × Int
  | .id => (false,0)
  | .a => (true,1)
  | .b => (true,0)

def formStep (l : Label) (p : State) : State :=
  (!p.1,stepForm p.1 (shift1 l).1 (shift1 l).2 p.2.1,
    stepForm p.1 (shift2 l).1 (shift2 l).2 p.2.2.1,
    stepForm p.1 (shift3 l).1 (shift3 l).2 p.2.2.2)

def formProper : List Label → State → List State
  | [], _ => []
  | l :: w, p => p :: formProper w (formStep l p)

def formStart (a b c : Int) : State :=
  (false,⟨[a],0⟩,⟨[b],0⟩,⟨[c],0⟩)

def residual (f g : FractionForm) : Poly :=
  plus (mul f.numerator (monomial 1 g.denomPower))
    (scale (-1) (mul g.numerator (monomial 1 f.denomPower)))

theorem residual_zero {K : Type*} [Field K] (x : K) (f g : FractionForm) (v : K)
    (hf : Represents x f v) (hg : Represents x g v) :
    BaseOneCatalogue.value x (residual f g) = 0 := by
  unfold Represents at hf hg
  simp only [residual,value_plus,value_mul,value_monomial,value_scale,Int.cast_one,mul_one,
    Int.cast_neg,hf,hg]
  ring

def row (p q : State) : Row :=
  (residual p.2.1 q.2.1,residual p.2.2.1 q.2.2.1,residual p.2.2.2 q.2.2.2)

def formRows : List State → List Row
  | [] => []
  | p::ps => (ps.filterMap fun q => if p.1=q.1 then some (row p q) else none) ++ formRows ps

section Model

variable {K₁ K₂ K₃ : Type*} [Field K₁] [Field K₂] [Field K₃]

def Holds (x : K₁) (y : K₂) (z : K₃) (r : Row) : Prop :=
  BaseOneCatalogue.value x r.1=0 ∧ BaseOneCatalogue.value y r.2.1=0 ∧
    BaseOneCatalogue.value z r.2.2=0

def Actual (x : K₁) (y : K₂) (z : K₃) : Transitions (K₁ × K₂ × K₃) :=
  ⟨fun v => (v.1+1,y*v.2.1,z*v.2.2+1),
   fun v => (v.1-1,y⁻¹*v.2.1,z⁻¹*(v.2.2-1)),
   fun v => (x*v.1,v.2.1+1,z*v.2.2),
   fun v => (x⁻¹*v.1,v.2.1-1,z⁻¹*v.2.2)⟩

def JointRep (x : K₁) (y : K₂) (z : K₃)
    (p : State) (v : Vertex (K₁ × K₂ × K₃)) : Prop :=
  p.1=v.1 ∧ Represents x p.2.1 v.2.1 ∧
    Represents y p.2.2.1 v.2.2.1 ∧ Represents z p.2.2.2 v.2.2.2

theorem start_rep (x : K₁) (y : K₂) (z : K₃) (a b c : Int) :
    JointRep x y z (formStart a b c) (false,(a:K₁),(b:K₂),(c:K₃)) := by
  simp [JointRep,formStart,Represents,BaseOneCatalogue.value]

theorem step_rep (x : K₁) (y : K₂) (z : K₃) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (l : Label) (p : State) (v : Vertex (K₁ × K₂ × K₃)) (h : JointRep x y z p v) :
    JointRep x y z (formStep l p) (step (Actual x y z) l v) := by
  rcases p with ⟨ps,p₁,p₂,p₃⟩
  rcases v with ⟨vs,v₁,v₂,v₃⟩
  rcases h with ⟨rfl,h₁,h₂,h₃⟩
  have e₁ := stepForm_rep x hx ps (shift1 l).1 (shift1 l).2 p₁ v₁ h₁
  have e₂ := stepForm_rep y hy ps (shift2 l).1 (shift2 l).2 p₂ v₂ h₂
  have e₃ := stepForm_rep z hz ps (shift3 l).1 (shift3 l).2 p₃ v₃ h₃
  cases ps <;> cases l <;> simpa [JointRep,formStep,step,Actual,BaseOneTape.value,
    physicalStep,shift1,shift2,shift3] using And.intro e₁ (And.intro e₂ e₃)

theorem proper_rep (x : K₁) (y : K₂) (z : K₃) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (w : List Label) (p : State) (v : Vertex (K₁ × K₂ × K₃)) (h : JointRep x y z p v) :
    List.Forall₂ (JointRep x y z) (formProper w p) (proper (Actual x y z) w v) := by
  induction w generalizing p v with
  | nil => exact .nil
  | cons l w ih => exact .cons h (ih _ _ (step_rep x y z hx hy hz l p v h))

theorem repeated_residual (x : K₁) (y : K₂) (z : K₃) (p q : State)
    (v : Vertex (K₁ × K₂ × K₃)) (h : JointRep x y z p v) (h' : JointRep x y z q v) :
    p.1=q.1 ∧ Holds x y z (row p q) := by
  exact ⟨h.1.trans h'.1.symm,residual_zero _ _ _ _ h.2.1 h'.2.1,
    residual_zero _ _ _ _ h.2.2.1 h'.2.2.1,residual_zero _ _ _ _ h.2.2.2 h'.2.2.2⟩

theorem represented_of_mem (x : K₁) (y : K₂) (z : K₃)
    (S : List State) (V : List (Vertex (K₁ × K₂ × K₃)))
    (h : List.Forall₂ (JointRep x y z) S V)
    (v : Vertex (K₁ × K₂ × K₃)) (hm : v ∈ V) :
    ∃ q ∈ S, JointRep x y z q v := by
  induction h with
  | nil => simp at hm
  | @cons q u S V hq hs ih =>
    rcases List.mem_cons.mp hm with e|hh
    · subst u; exact ⟨q,by simp,hq⟩
    · obtain ⟨p,hp,he⟩ := ih hh
      exact ⟨p,by simp [hp],he⟩

theorem formRows_detect (x : K₁) (y : K₂) (z : K₃)
    (S : List State) (V : List (Vertex (K₁ × K₂ × K₃)))
    (h : List.Forall₂ (JointRep x y z) S V)
    (hno : ∀ q ∈ formRows S, ¬Holds x y z q) : V.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons p v S V hp hs ih =>
    rw [List.nodup_cons]
    constructor
    · intro hn
      obtain ⟨q,hq,hu⟩ := represented_of_mem x y z S V hs v hn
      obtain ⟨e,h⟩ := repeated_residual x y z p q v hp hu
      exact hno _ (List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨q,hq,if_pos e⟩)) h
    · exact ih (fun q hq => hno q (List.mem_append_right _ hq))

def TestRows (w : List Label) (a b c : Int) : List Row :=
  formRows (formProper w (formStart a b c))

theorem testRows_detect (x : K₁) (y : K₂) (z : K₃) (hx : x≠0) (hy : y≠0) (hz : z≠0)
    (w : List Label) (a b c : Int) (hno : ∀ q ∈ TestRows w a b c, ¬Holds x y z q) :
    (proper (Actual x y z) w (false,(a:K₁),(b:K₂),(c:K₃))).Nodup :=
  formRows_detect x y z _ _ (proper_rep x y z hx hy hz w _ _ (start_rep x y z a b c)) hno

end Model
#print axioms testRows_detect
end BaseOneCatalogue

namespace BaseOneCatalogue

structure Normal where
  rest : Poly
  a : Nat
  b : Nat
  negative : Bool

def Normal.target (n : Normal) : Poly :=
  scale (if n.negative then -1 else 1) (mul (basic n.a n.b) n.rest)

def Normal.valid (p : Poly) (n : Normal) : Bool :=
  decide (shrink p=shrink n.target)

theorem Normal.sound (p : Poly) (n : Normal) (h : Normal.valid p n = true)
    {K : Type*} [Field K] (x : K) (hx : x≠0) (hx1 : x≠1)
    (hp : value x p = 0) : value x n.rest = 0 := by
  have h' := congrArg (value x) (of_decide_eq_true h)
  rw [value_shrink,value_shrink,hp,Normal.target,value_scale,value_mul,value_basic] at h'
  have hc : (Int.cast (if n.negative then -1 else 1) : K) ≠ 0 := by
    cases n.negative <;> simp
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h'.symm).resolve_left hc)).resolve_left
    (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx1)))

abbrev NormRow := Normal × Normal × Normal

def NormRow.rest (r : NormRow) : Row := (r.1.rest,r.2.1.rest,r.2.2.rest)

def NormRow.valid (r : Row) (n : NormRow) : Bool :=
  Normal.valid r.1 n.1 && Normal.valid r.2.1 n.2.1 && Normal.valid r.2.2 n.2.2

structure Entry where
  ps : List Poly
  cert : Obstruction

def Entry.valid (e : Entry) : Bool := e.cert.valid e.ps

structure Reference where
  coordinate : Fin 3
  index : Nat

def pick (d : Fin 3) (r : Row) : Poly :=
  match d with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2

def stamp (entries : Array Entry) (rs : List Row) (ref : Reference) : Bool :=
  match entries[ref.index]? with
  | none => false
  | some e => e.ps.all fun p => (rs.map (pick ref.coordinate)).contains p

structure FilterProof where
  norm : NormRow
  target : Sum Nat Reference

structure Test where
  second : Bool
  a : Int
  b : Int
  c : Int

def Test.word (t : Test) : List BaseOneTape.Label :=
  if t.second then BaseOneTape.word2 else BaseOneTape.word1

def Test.rows (t : Test) : List Row := TestRows t.word t.a t.b t.c

structure ReducedTest where
  test : Test
  allowed : Array Row
  filters : List FilterProof

def checkFilter (entries : Array Entry) (allowed : Array Row) (r : Row) (f : FilterProof) : Bool :=
  NormRow.valid r f.norm &&
    match f.target with
    | .inl i => decide (allowed[i]? = some (NormRow.rest f.norm))
    | .inr ref => stamp entries [NormRow.rest f.norm] ref

def checkFilters (entries : Array Entry) (allowed : Array Row) :
    List Row → List FilterProof → Bool
  | [], [] => true
  | r::rs, f::fs => checkFilter entries allowed r f && checkFilters entries allowed rs fs
  | _, _ => false

def ReducedTest.valid (entries : Array Entry) (r : ReducedTest) : Bool :=
  checkFilters entries r.allowed r.test.rows r.filters

abbrev Route := Sum Reference (Nat × List Reference)

def checkThird (entries : Array Entry) (a b : Row) : List Row → List Reference → Bool
  | [], [] => true
  | q::qs, k::ks => stamp entries [a,b,q] k && checkThird entries a b qs ks
  | _, _ => false

def checkRoute (entries : Array Entry) (alternatives : Array ReducedTest) (a b : Row)
    (rt : Route) : Bool :=
  match rt with
  | .inl k => stamp entries [a,b] k
  | .inr (i,ks) =>
    match alternatives[i]? with
    | none => false
    | some t => checkThird entries a b t.allowed.toList ks

def checkRoutes (entries : Array Entry) (alternatives : Array ReducedTest) (a : Row) :
    List Row → List Route → Bool
  | [], [] => true
  | b::bs, r::rs => checkRoute entries alternatives a b r &&
      checkRoutes entries alternatives a bs rs
  | _, _ => false

def checkAllRoutes (entries : Array Entry) (alternatives : Array ReducedTest) (bs : List Row) :
    List Row → List (List Route) → Bool
  | [], [] => true
  | a::as, rs::rss => checkRoutes entries alternatives a bs rs &&
      checkAllRoutes entries alternatives bs as rss
  | _, _ => false

section Sound

variable {K₁ K₂ K₃ : Type*} [Field K₁] [Field K₂] [Field K₃]
variable (x : K₁) (y : K₂) (z : K₃)

structure Domain {K : Type*} [Field K] (x : K) : Prop where
  nz : x ≠ 0
  n1 : x ≠ 1
  odd : (2 : K) ≠ 0

theorem NormRow.sound (r : Row) (n : NormRow) (h : NormRow.valid r n = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z) (hr : Holds x y z r) :
    Holds x y z (NormRow.rest n) := by
  obtain ⟨hxy,hzz⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hxx,hyy⟩ := Bool.and_eq_true_iff.mp hxy
  exact ⟨Normal.sound _ _ hxx x hx.nz hx.n1 hr.1,
    Normal.sound _ _ hyy y hy.nz hy.n1 hr.2.1,
    Normal.sound _ _ hzz z hz.nz hz.n1 hr.2.2⟩

theorem stamp_sound (entries : Array Entry)
    (he : ∀ e ∈ entries.toList, e.valid = true)
    (rs : List Row) (k : Reference) (h : stamp entries rs k = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z) (hr : ∀ r ∈ rs, Holds x y z r) :
    False := by
  unfold stamp at h
  cases hk : entries[k.index]? with
  | none => simp [hk] at h
  | some e =>
    simp only [hk] at h
    have he' : e ∈ entries.toList := by
      exact List.mem_of_getElem? (by simpa using hk)
    have hh : ∀ p ∈ e.ps, p ∈ rs.map (pick k.coordinate) := by
      intro p hp
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h p hp)
    have kval := he e he'
    rcases k with ⟨⟨d,hd⟩,j⟩
    have hd' : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases hd' with rfl|rfl|rfl
    · apply e.cert.sound e.ps kval x hx.nz hx.n1 hx.odd
      intro p hp
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp (hh p hp)
      exact (hr r hr').1
    · apply e.cert.sound e.ps kval y hy.nz hy.n1 hy.odd
      intro p hp
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp (hh p hp)
      exact (hr r hr').2.1
    · apply e.cert.sound e.ps kval z hz.nz hz.n1 hz.odd
      intro p hp
      obtain ⟨r,hr',rfl⟩ := List.mem_map.mp (hh p hp)
      exact (hr r hr').2.2

theorem filter_sound (entries : Array Entry)
    (he : ∀ e ∈ entries.toList, e.valid = true) (allowed : Array Row)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (r : Row) (f : FilterProof) (h : checkFilter entries allowed r f = true)
    (hr : Holds x y z r) : ∃ q ∈ allowed.toList, Holds x y z q := by
  obtain ⟨hn,hi⟩ := Bool.and_eq_true_iff.mp h
  have hr' := NormRow.sound x y z r f.norm hn hx hy hz hr
  cases hf : f.target with
  | inl i =>
    have hav : allowed[i]? = some (NormRow.rest f.norm) := by
      exact of_decide_eq_true (by simpa [hf] using hi)
    exact ⟨_,List.mem_of_getElem? (by simpa using hav),hr'⟩
  | inr k =>
    exfalso
    apply stamp_sound x y z entries he [NormRow.rest f.norm] k (by simpa [hf] using hi)
      hx hy hz
    intro q hq
    simpa using (List.mem_singleton.mp hq ▸ hr')

theorem filters_sound (entries : Array Entry)
    (he : ∀ e ∈ entries.toList, e.valid = true) (allowed : Array Row)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (rows : List Row) (fs : List FilterProof) (h : checkFilters entries allowed rows fs = true)
    (r : Row) (hr : r∈rows) (hp : Holds x y z r) :
    ∃ q ∈ allowed.toList, Holds x y z q := by
  induction rows generalizing fs with
  | nil => simp at hr
  | cons q rows ih =>
    cases fs with
    | nil => simp [checkFilters] at h
    | cons f fs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hr with e|hr
      · subst r
        exact filter_sound x y z entries he allowed hx hy hz q f h0 hp
      · exact ih fs h1 hr

theorem third_sound (entries : Array Entry)
    (he : ∀ e ∈ entries.toList, e.valid = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (rows : List Row) (refs : List Reference)
    (h : checkThird entries a b rows refs = true) :
    ∀ r ∈ rows, ¬Holds x y z r := by
  induction rows generalizing refs with
  | nil => simp
  | cons q qs ih =>
    cases refs with
    | nil => simp [checkThird] at h
    | cons k ks =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      intro r hr hrr
      rcases List.mem_cons.mp hr with e|hh
      · subst r
        exact stamp_sound x y z entries he [a,b,q] k h0 hx hy hz (by
          intro s hs
          simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
          rcases hs with rfl|rfl|rfl <;> assumption)
      · exact ih ks h1 r hh hrr

theorem route_sound (entries : Array Entry) (alts : Array ReducedTest)
    (he : ∀ e ∈ entries.toList, e.valid = true)
    (hal : ∀ t ∈ alts.toList, t.valid entries = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (rt : Route) (h : checkRoute entries alts a b rt = true) :
    ∃ t ∈ alts.toList, ∀ r ∈ t.test.rows, ¬Holds x y z r := by
  cases rt with
  | inl k =>
    exfalso
    exact stamp_sound x y z entries he [a,b] k h hx hy hz (by
      intro s hs
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hs
      rcases hs with rfl|rfl <;> assumption)
  | inr ik =>
    obtain ⟨i,ks⟩ := ik
    unfold checkRoute at h
    cases hi : alts[i]? with
    | none => simp [hi] at h
    | some t =>
      have hmem : t∈alts.toList := List.mem_of_getElem? (by simpa using hi)
      refine ⟨t,hmem,?_⟩
      intro r hr hs
      obtain ⟨q,hq,hs'⟩ := filters_sound x y z entries he t.allowed hx hy hz _
        _ (hal t hmem) r hr hs
      exact third_sound x y z entries he hx hy hz a b ha hb _ _ (by simpa [hi] using h) q hq hs'

theorem routes_sound (entries : Array Entry) (alts : Array ReducedTest)
    (he : ∀ e ∈ entries.toList, e.valid = true)
    (hal : ∀ t ∈ alts.toList, t.valid entries = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (bs : List Row) (hmem : b ∈ bs) (rs : List Route)
    (h : checkRoutes entries alts a bs rs = true) :
    ∃ t ∈ alts.toList, ∀ r ∈ t.test.rows, ¬Holds x y z r := by
  induction bs generalizing rs with
  | nil => simp at hmem
  | cons c bs ih =>
    cases rs with
    | nil => simp [checkRoutes] at h
    | cons r rs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hmem with e|hm
      · subst c; exact route_sound x y z entries alts he hal hx hy hz a b ha hb r h0
      · exact ih hm rs h1

theorem allRoutes_sound (entries : Array Entry) (alts : Array ReducedTest)
    (he : ∀ e ∈ entries.toList, e.valid = true)
    (hal : ∀ t ∈ alts.toList, t.valid entries = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z)
    (a b : Row) (ha : Holds x y z a) (hb : Holds x y z b)
    (as bs : List Row) (hma : a ∈ as) (hmb : b∈bs) (rs : List (List Route))
    (h : checkAllRoutes entries alts bs as rs = true) :
    ∃ t ∈ alts.toList, ∀ r ∈ t.test.rows, ¬Holds x y z r := by
  induction as generalizing rs with
  | nil => simp at hma
  | cons c as ih =>
    cases rs with
    | nil => simp [checkAllRoutes] at h
    | cons r rs =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hma with e|hm
      · subst c; exact routes_sound x y z entries alts he hal hx hy hz a b ha hb bs hmb r h0
      · exact ih hm rs h1

theorem certificate_gives_root (entries : Array Entry) (first second : ReducedTest)
    (alts : Array ReducedTest) (plan : List (List Route))
    (he : ∀ e ∈ entries.toList, e.valid = true)
    (hfirst : first.valid entries = true) (hsecond : second.valid entries = true)
    (hal : ∀ t ∈ alts.toList, t.valid entries = true)
    (hplan : checkAllRoutes entries alts second.allowed.toList first.allowed.toList plan = true)
    (hx : Domain x) (hy : Domain y) (hz : Domain z) :
    ∃ t ∈ first::second::alts.toList,
      (BaseOneTape.proper (Actual x y z) t.test.word
        (false,(t.test.a:K₁),(t.test.b:K₂),(t.test.c:K₃))).Nodup := by
  classical
  by_cases h0 : ∀ r ∈ first.test.rows, ¬Holds x y z r
  · exact ⟨first,by simp,testRows_detect x y z hx.nz hy.nz hz.nz _ _ _ _ h0⟩
  by_cases h1 : ∀ r ∈ second.test.rows, ¬Holds x y z r
  · exact ⟨second,by simp,testRows_detect x y z hx.nz hy.nz hz.nz _ _ _ _ h1⟩
  push_neg at h0 h1
  obtain ⟨r,hr,hr0⟩ := h0
  obtain ⟨s,hs,hs0⟩ := h1
  obtain ⟨a,ha,ha0⟩ := filters_sound x y z entries he first.allowed hx hy hz _
    _ hfirst r hr hr0
  obtain ⟨b,hb,hb0⟩ := filters_sound x y z entries he second.allowed hx hy hz _
    _ hsecond s hs hs0
  obtain ⟨t,ht,hn⟩ := allRoutes_sound x y z entries alts he hal hx hy hz
    a b ha0 hb0 _ _ ha hb plan hplan
  exact ⟨t,by simp [ht],testRows_detect x y z hx.nz hy.nz hz.nz _ _ _ _ hn⟩

end Sound
#print axioms certificate_gives_root
end BaseOneCatalogue

namespace BaseOneCatalogue
open BaseOneTape BaseOneResidue BaseOneCoefficient OrderTwoRecover

theorem two_ne_zero_of_odd_card {K : Type*} [Field K] (h : Odd (Nat.card K)) :
    (2:K) ≠ 0 := by
  intro h20
  have hd : addOrderOf (1:K) ∣ 2 := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero]
    simpa only [two_nsmul,one_add_one_eq_two] using h20
  have hn : addOrderOf (1:K) ≠ 1 := by
    simp [AddMonoid.addOrderOf_eq_one_iff]
  have he : addOrderOf (1:K) = 2 := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hn
  have hh : (2:Nat) ∣ Nat.card K := he ▸ addOrderOf_dvd_natCard (1:K)
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := hh
  omega

/-- Arbitrary-three-field catalogue; no cardinality restriction. -/
def UniversalRoots : Prop :=
  ∀ (K₁ K₂ K₃ : Type*) [Field K₁] [Field K₂] [Field K₃]
    (x : K₁) (y : K₂) (z : K₃), Domain x → Domain y → Domain z →
    ∃ w a b c, (w=word1 ∨ w=word2) ∧
      (BaseOneTape.proper (Actual x y z) w (false,((a:Int):K₁),((b:Int):K₂),((c:Int):K₃))).Nodup

section Lift

universe u
variable {F : Type u} [AddCommGroup F]
variable (T S : AddAut F) [Fact (Commute T S)]
variable (D : ThreeResidues (t T S) (s T S))

theorem actual_normalized
    (hl : D.reduce 0 (s T S) ≠ 0) (hm : D.reduce 1 (t T S) ≠ 0)
    (hn : D.reduce 2 (t T S) ≠ 0) :
    letI := D.residueField 0
    letI := D.residueField 1
    letI := D.residueField 2
    reversibleTransitions (normalizedA T S D hm hn) (normalizedB T S D hl hn) =
      Actual (D.reduce 0 (s T S)) (D.reduce 1 (t T S)) (D.reduce 2 (t T S)) := by
  letI := D.residueField 0
  letI := D.residueField 1
  letI := D.residueField 2
  let x := D.reduce 0 (s T S)
  let y := D.reduce 1 (t T S)
  let z := D.reduce 2 (t T S)
  change (⟨fun v => (1*v.1+1,y*v.2.1+0,z*v.2.2+1),
    fun v => ((1:((Coeff T S) ⧸ D.ideal 0))⁻¹*(v.1-1),y⁻¹*(v.2.1-0),z⁻¹*(v.2.2-1)),
    fun v => (x*v.1+0,1*v.2.1+1,z*v.2.2+0),
    fun v => (x⁻¹*(v.1-0),(1:((Coeff T S) ⧸ D.ideal 1))⁻¹*(v.2.1-1),z⁻¹*(v.2.2-0))⟩
      : Transitions D.Product) = Actual x y z
  simp [Actual]

theorem odd_base_one_has_c32_of_roots [Finite F] (roots : UniversalRoots.{u,u,u})
    (A B : Rev F) (a b : F) (hodd : Odd (Nat.card F))
    (hA : ∀ x, A.run x=T x+a) (hB : ∀ x, B.run x=S x+b)
    (ha : ∀ x, A.run x ≠ x) (hb : ∀ x, B.run x ≠ x) (hab : ∀ x, A.run x ≠ B.run x)
    (htrans : ∀ x, Transports A B (0 : F) x) : HasMarkedCycle A B 32 := by
  obtain ⟨D,_,hOdd,hx,hy,hz,⟨C⟩⟩ :=
    odd_affine_fiber_core T S A B a b hodd hA hB ha hb hab htrans
  letI := D.residueField 0
  letI := D.residueField 1
  letI := D.residueField 2
  obtain ⟨w,a',b',c',hw,hs⟩ :=
    roots _ _ _ _ _ _ ⟨hx.1,hx.2,two_ne_zero_of_odd_card (hOdd 0)⟩
      ⟨hy.1,hy.2,two_ne_zero_of_odd_card (hOdd 1)⟩
      ⟨hz.1,hz.2,two_ne_zero_of_odd_card (hOdd 2)⟩
  apply normalized_word_lifts_as_c32 T S D A B a b hA hB C hx.1 hy.1 hz.1 w hw
      ((a':_), (b':_), (c':_))
  rwa [actual_normalized T S D hx.1 hy.1 hz.1]

#print axioms odd_base_one_has_c32_of_roots
end Lift
end BaseOneCatalogue
