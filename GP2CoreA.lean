module
public import Std
/- Module port of the public GP2 proof at eafcfaba38f1ea510388d6dfbfe6f6fb493d652f. Split and exported for Comparator. -/
@[expose] public section

/- Shared statement definitions are declared first, in the same order as Challenge. This avoids Lean matcher reuse across differing prior declaration contexts. -/
namespace ParityKS
abbrev Grid := Nat → Nat → Int
abbrev XY := Nat×Nat
def sumTo (f : Nat→Int) : Nat→Int
  | 0 => 0
  | n+1 => sumTo f n+f n
def prefGrid (A : Grid) (x y : Nat) : Int := sumTo (fun i=>sumTo (A i) y) x
def oddCell (P:Nat→Nat→Bool) (i j:Nat) : Bool :=
  (P (i+1) (j+1) != P i (j+1)) != (P (i+1) j != P i j)
def signedCell (P:Nat→Nat→Bool) (A:Grid) : Prop :=
  ∀ i j, if oddCell P i j then A i j = 1 ∨ A i j = -1 else A i j=0
def capOne (S:Grid) : Prop := ∀i j,-1≤S i j ∧ S i j≤1
def allCells (X Y:Nat) : List XY := (List.range X).flatMap fun i=>(List.range Y).map fun j=>(i,j)
def points (P:Nat→Nat→Bool) (X Y:Nat) : List XY := (allCells X Y).filter fun p=>oddCell P p.1 p.2
def outerZero (P:Nat→Nat→Bool) (X Y:Nat) : Prop :=
  ∀i j, i=0 ∨ j=0 ∨ X≤i ∨ Y≤j → P i j=false
def maskGrid (ps:List XY) (b:List Bool) : Grid := fun i j=>
  if (i,j)∈ps then
    if (b[ps.idxOf (i,j)]?).getD false then 1 else -1
  else 0
def allStates : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((allStates n).map (List.cons false)) ++ ((allStates n).map (List.cons true))
def fixedLabels (n k : Nat) : List (List Bool) :=
  (allStates n).filter (fun bs => bs.count true == k)
def pascalChoose : Nat → Nat → Nat
  | 0,0 => 1
  | 0,_+1 => 0
  | n+1,0 => pascalChoose n 0
  | n+1,k+1 => pascalChoose n (k+1) + pascalChoose n k
noncomputable def goodMasks (P:Nat→Nat→Bool) (X Y:Nat) : List (List Bool) := by
  classical
  exact (allStates (points P X Y).length).filter fun b=>decide (capOne (prefGrid (maskGrid (points P X Y) b)))
end ParityKS

namespace StrictGuard2
structure Event where
  x:Int
  y:Int
  w:Int
  deriving DecidableEq, Repr
def fs (l:List Event) (p:Event→Bool):Int:=((l.filter p).map Event.w).sum
def side (x a:Int) (b:Bool):Bool:=if b then decide (x<a) else decide (a<x)
def quad (l:List Event) (a b:Int) (L B:Bool):Int:=fs l (fun e=>side e.x a L&&side e.y b B)
def sides:List Bool:=[false,true]
def absScore (l:List Event) (e:Event):Nat:=
  ((sides.flatMap (fun L=>sides.map (fun B=>(quad l e.x e.y L B).natAbs))).max?).getD 0
def groupMax (l:List Event) (c:Int):Nat:=
  (((l.filter (fun e=>decide (e.w=c))).map (absScore l)).max?).getD 0
def groupScore (l:List Event):Nat:=groupMax l 1+groupMax l (-1)
def probeN (W H:Nat):Nat:=(W+1)*(H+1)
end StrictGuard2
namespace GP2
open StrictGuard2
def axes (a b:Event):Prop:=a.x≠b.x∧a.y≠b.y
def distinct (l:List Event):Prop:=l.Pairwise axes
end GP2
namespace StrictPopulation
def bits (l:List StrictGuard2.Event):List Bool:=l.map (fun e=>decide (e.w=1))
end StrictPopulation
namespace GP2Pop
open ParityKS StrictGuard2
def nFill (P:Nat→Nat→Bool) (X Y:Nat):Nat:=((points P X Y).length+12*probeN X Y+6)/2
def xy (e:Event):Int×Int:=(e.x,e.y)
end GP2Pop

namespace PairPad
def pref : List Int → Nat → Int
  | [], _ => 0
  | _, 0 => 0
  | a::as, n+1 => a + pref as n
@[simp] theorem pref_zero_arg (l : List Int) : pref l 0 = 0 := by cases l <;> rfl
theorem pref_div2 (l : List Int) (n : Nat) (h : ∀ x ∈ l, x %2 = 0) :
    pref l n %2 = 0 := by
  induction l generalizing n with
  | nil => simp [pref]
  | cons a l ih =>
    cases n with
    | zero => simp [pref]
    | succ n =>
      have ha := h a (by simp)
      have ht : ∀ x ∈ l, x %2 = 0 := fun x hx => h x (by simp [hx])
      have hi := ih n ht
      simp only [pref]
      omega
theorem pref_zero (l : List Int) (n : Nat) (h : ∀ x ∈ l, x %2 = 0)
    (hlo : -1 ≤ pref l n) (hhi : pref l n ≤ 1) : pref l n = 0 := by
  have hm := pref_div2 l n h
  omega
theorem all_zero_of_prefix (l : List Int)
    (h : ∀ n, n ≤ l.length → pref l n = 0) : ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a = 0 := by
      have hh := h 1 (by simp)
      simpa [pref] using hh
    have ht : ∀ n, n ≤ l.length → pref l n = 0 := by
      intro n hn
      have hh := h (n+1) (by simp; omega)
      simpa [pref,ha] using hh
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ha
    · exact ih ht x hx
theorem probe_force (l : List Int) (h : ∀ x ∈ l, x %2 = 0)
    (hcap : ∀ n, n ≤ l.length → -1 ≤ pref l n ∧ pref l n ≤ 1) :
    ∀ x ∈ l, x = 0 := by
  apply all_zero_of_prefix
  intro n hn
  exact pref_zero l n h (hcap n hn).1 (hcap n hn).2
#print axioms probe_force
structure Event where
  x : Int
  y : Int
  w : Int
  deriving DecidableEq, Repr

def total (l : List Event) : Int := (l.map Event.w).sum
def filt (l : List Event) (p : Event → Bool) : Int := total (l.filter p)
def quadrant (l : List Event) (a b : Int) (left below : Bool) : Int :=
  filt l (fun p => (decide (p.x < a) == left) && (decide (p.y < b) == below))
def xpref (l : List Event) (a : Int) : Int := filt l (fun p => decide (p.x < a))
def ypref (l : List Event) (b : Int) : Int := filt l (fun p => decide (p.y < b))
def cap (z : Int) : Prop := -1 ≤ z ∧ z ≤ 1
def anchorCap (l : List Event) : Prop :=
  ∀ e ∈ l, ∀ left below, cap (quadrant l e.x e.y left below)
def fullCap (l : List Event) : Prop :=
  ∀ a b : Int, ∀ left below, cap (quadrant l a b left below)
@[simp] theorem filt_nil (p : Event → Bool) : filt [] p = 0 := rfl
theorem filt_cons (e : Event) (l : List Event) (p : Event → Bool) :
    filt (e::l) p = (if p e then e.w else 0) + filt l p := by
  cases h : p e <;> simp [filt,total,h]
theorem filt_append (l r : List Event) (p : Event → Bool) :
    filt (l++r) p = filt l p + filt r p := by
  simp [filt,total,List.filter_append,List.map_append,List.sum_append]
theorem filt_zero (l : List Event) (p : Event → Bool)
    (h : ∀ e ∈ l, e.w = 0) : filt l p = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [filt_cons, h e (by simp)]
    have ht : ∀ f ∈ l, f.w = 0 := fun f hf => h f (by simp [hf])
    rw [ih ht]
    split <;> rfl
theorem filt_div2 (l : List Event) (p : Event → Bool)
    (h : ∀ e ∈ l, e.w %2 = 0) : filt l p %2 = 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [filt_cons]
    have he := h e (by simp)
    have ht : ∀ f ∈ l, f.w %2 = 0 := fun f hf => h f (by simp [hf])
    have hi := ih ht
    split <;> omega
theorem quadrant_append (l r : List Event) (a b : Int) (L B : Bool) :
    quadrant (l++r) a b L B = quadrant l a b L B + quadrant r a b L B := by
  exact filt_append l r _
theorem balanced_padding (l r : List Event) (h : ∀ e ∈ r, e.w = 0) :
    ∀ a b L B, quadrant (l++r) a b L B = quadrant l a b L B := by
  intro a b L B
  rw [quadrant_append]
  have hz : quadrant r a b L B = 0 := filt_zero r _ h
  omega
theorem anchor_to_full (l r : List Event) (hz : ∀ e ∈ r, e.w = 0)
    (hcover : ∀ a b : Int, ∃ e ∈ l++r, ∀ f ∈ l,
      (f.x < a ↔ f.x < e.x) ∧ (f.y < b ↔ f.y < e.y)) :
    anchorCap (l++r) ↔ fullCap l := by
  have heq : ∀ p q : Event → Bool, (∀ f ∈ l, p f = q f) → filt l p = filt l q := by
    intro p q h
    have hh : l.filter p = l.filter q := by
      apply List.filter_congr
      exact h
    simp [filt,hh]
  constructor
  · intro hc a b L B
    obtain ⟨e,he,hcut⟩ := hcover a b
    have h := hc e he L B
    rw [balanced_padding l r hz] at h
    have hsame : quadrant l a b L B = quadrant l e.x e.y L B := by
      apply heq
      intro f hf
      obtain ⟨hx,hy⟩ := hcut f hf
      have hx' : decide (f.x < a) = decide (f.x < e.x) := by simp [hx]
      have hy' : decide (f.y < b) = decide (f.y < e.y) := by simp [hy]
      rw [hx',hy']
    rwa [hsame]
  · intro hc e he L B
    rw [balanced_padding l r hz]
    exact hc e.x e.y L B
#print axioms anchor_to_full
theorem filt_congr (l : List Event) (p q : Event → Bool)
    (h : ∀ f ∈ l, p f = q f) : filt l p = filt l q := by
  have hh : l.filter p = l.filter q := List.filter_congr h
  simp [filt,hh]
theorem filt_false (l : List Event) (p : Event → Bool)
    (h : ∀ f ∈ l, p f = false) : filt l p = 0 := by
  rw [filt_congr l p (fun _ => false) h]
  clear h p
  induction l with
  | nil => rfl
  | cons e l ih => rw [filt_cons]; simpa using ih
theorem filt_true (l : List Event) (p : Event → Bool)
    (h : ∀ f ∈ l, p f = true) : filt l p = total l := by
  rw [filt_congr l p (fun _ => true) h]
  clear h p
  induction l with
  | nil => rfl
  | cons e l ih => rw [filt_cons]; simp only [ite_true]; change e.w + filt l (fun _ => true) = e.w + total l; rw [ih]
theorem split_total (l : List Event) (p : Event → Bool) :
    filt l p + filt l (fun e => !p e) = total l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [filt_cons, filt_cons]
    have ht : total (e::l) = e.w + total l := rfl
    rw [ht]
    cases h : p e <;> simp <;> omega
theorem sorted_force_x (l : List Event)
    (hs : l.Pairwise (fun a b => a.x < b.x))
    (hp : ∀ e ∈ l, xpref l e.x = 0) (ht : total l = 0) :
    ∀ e ∈ l, e.w = 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    have hta : total (a::l) = a.w + total l := rfl
    have ha : a.w = 0 := by
      cases l with
      | nil => simpa [total] using ht
      | cons b tl =>
        have hab := hs.1 b (by simp)
        have hb := hp b (by simp)
        unfold xpref at hb
        rw [filt_cons] at hb
        have hzero : filt (b::tl) (fun p => decide (p.x < b.x)) = 0 := by
          apply filt_false
          intro f hf
          rcases List.mem_cons.mp hf with rfl | hf
          · simp
          · have hbf := (List.pairwise_cons.mp hs.2).1 f hf
            have hn : ¬ f.x < b.x := by omega
            simp [hn]
        simp [hab,hzero] at hb
        exact hb
    have hpt : ∀ e ∈ l, xpref l e.x = 0 := by
      intro e he
      have h := hp e (by simp [he])
      unfold xpref at h ⊢
      rw [filt_cons,ha] at h
      simpa using h
    have htl : total l = 0 := by omega
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ha
    · exact ih hs.2 hpt htl e he
#print axioms sorted_force_x
theorem cap_div2_zero (z:Int) (h:cap z) (hm:z%2=0) : z=0 := by
  unfold cap at h
  omega
theorem row_probe_force (base r : List Event) (Y : Int)
    (hbase : ∀ f ∈ base, f.y < Y)
    (hrow : ∀ e ∈ r, e.y = Y)
    (hs : r.Pairwise (fun a b => a.x < b.x))
    (hm : ∀ e ∈ r, e.w %2 = 0)
    (hc : anchorCap (base++r)) :
    ∀ e ∈ r, e.w = 0 := by
  have hquad : ∀ e ∈ r, ∀ L : Bool,
      quadrant (base++r) e.x e.y L false =
        filt r (fun f => decide (f.x < e.x) == L) := by
    intro e he L
    rw [quadrant_append]
    have hb : quadrant base e.x e.y L false = 0 := by
      apply filt_false
      intro f hf
      have hfy : f.y < e.y := by rw [hrow e he]; exact hbase f hf
      simp [hfy]
    have hr : quadrant r e.x e.y L false =
        filt r (fun f => decide (f.x < e.x) == L) := by
      apply filt_congr
      intro f hf
      have hy : f.y = e.y := (hrow f hf).trans (hrow e he).symm
      simp [hy]
    rw [hb,hr,Int.zero_add]
  have hz : ∀ e ∈ r, ∀ L : Bool,
      filt r (fun f => decide (f.x < e.x) == L) = 0 := by
    intro e he L
    have h := hc e (List.mem_append.mpr (Or.inr he)) L false
    rw [hquad e he L] at h
    exact cap_div2_zero _ h (filt_div2 r _ hm)
  apply sorted_force_x r hs
  · intro e he
    unfold xpref
    simpa using hz e he true
  · cases r with
    | nil => rfl
    | cons e l =>
      have he : e ∈ e::l := by simp
      have h := split_total (e::l) (fun f => decide (f.x < e.x))
      have h1 := hz e he true
      have h2 := hz e he false
      have hleft : filt (e::l) (fun f => decide (f.x < e.x)) = 0 := by simpa using h1
      have hright : filt (e::l) (fun f => !decide (f.x < e.x)) = 0 := by
        rw [filt_congr _ _ (fun f => decide (f.x < e.x) == false)]
        · exact h2
        · intro f hf
          cases decide (f.x < e.x) <;> rfl
      omega
#print axioms row_probe_force
def swap (e : Event) : Event := ⟨e.y,e.x,e.w⟩
theorem filt_swap (l : List Event) (p : Event → Bool) :
    filt (l.map swap) p = filt l (p ∘ swap) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons,filt_cons,Function.comp_apply,swap]
    rw [ih]
    rfl
theorem quadrant_swap (l : List Event) (a b : Int) (L B : Bool) :
    quadrant (l.map swap) b a B L = quadrant l a b L B := by
  unfold quadrant
  rw [filt_swap]
  apply filt_congr
  intro e he
  simp [swap,Function.comp_apply,Bool.and_comm]
  rfl
theorem anchor_swap (l : List Event) (h : anchorCap l) :
    anchorCap (l.map swap) := by
  intro e he L B
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
  change cap (quadrant (l.map swap) f.y f.x L B)
  rw [quadrant_swap]
  exact h f hf B L
theorem col_probe_force (base c : List Event) (X : Int)
    (hbase : ∀ f ∈ base, f.x < X)
    (hcol : ∀ e ∈ c, e.x = X)
    (hs : c.Pairwise (fun a b => a.y < b.y))
    (hm : ∀ e ∈ c, e.w%2=0)
    (hc : anchorCap (base++c)) : ∀ e ∈ c, e.w = 0 := by
  have h1 : ∀ f ∈ base.map swap, f.y < X := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact hbase g hg
  have h2 : ∀ f ∈ c.map swap, f.y = X := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact hcol g hg
  have h3 : (c.map swap).Pairwise (fun a b => a.x < b.x) := by
    rw [List.pairwise_map]
    exact hs
  have h4 : ∀ f ∈ c.map swap, f.w %2 = 0 := by
    intro f hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact hm g hg
  have h5 : anchorCap (base.map swap ++ c.map swap) := by
    rw [←List.map_append]
    exact anchor_swap _ hc
  intro e he
  exact row_probe_force _ _ X h1 h2 h3 h4 h5 (swap e) (List.mem_map.mpr ⟨e,he,rfl⟩)
theorem quadrant_perm {l r : List Event} (h : l.Perm r) (a b : Int) (L B : Bool) :
    quadrant l a b L B = quadrant r a b L B := by
  unfold quadrant filt total
  have hh := (h.filter (fun p => (decide (p.x < a) == L) && (decide (p.y < b) == B))).map Event.w
  have hp : ∀ (u v : List Int), u.Perm v → u.sum = v.sum := by
    intro u v h
    induction h with
    | nil => rfl
    | cons a h ih => simp [List.sum_cons,ih]
    | swap a b l => simp only [List.sum_cons]; omega
    | trans h1 h2 ih1 ih2 => exact ih1.trans ih2
  exact hp _ _ hh
theorem anchor_perm {l r : List Event} (h : l.Perm r) (hc : anchorCap l) :
    anchorCap r := by
  intro e he L B
  rw [←quadrant_perm h]
  exact hc e (h.mem_iff.mpr he) L B
#print axioms col_probe_force
#print axioms anchor_perm
theorem probe_prefix (base r c : List Event) (e : Event) (he : e ∈ r)
    (hbase : ∀ f ∈ base, f.y < e.y)
    (hr : ∀ f ∈ r, f.y = e.y)
    (hcol : ∀ f ∈ c, ¬ f.x < e.x)
    (hc : anchorCap (base++r++c))
    (hmod : xpref base e.x %2 = 0) : xpref base e.x = 0 := by
  have h := hc e (by simp [he]) true true
  have h1 : quadrant base e.x e.y true true = xpref base e.x := by
    apply filt_congr
    intro f hf
    simp [hbase f hf]
  have h2 : quadrant r e.x e.y true true = 0 := by
    apply filt_false
    intro f hf
    simp [hr f hf]
  have h3 : quadrant c e.x e.y true true = 0 := by
    apply filt_false
    intro f hf
    simp [hcol f hf]
  rw [quadrant_append,quadrant_append,h1,h2,h3] at h
  exact cap_div2_zero _ (by simpa using h) hmod

theorem xpref_append (l r : List Event) (a : Int) :
    xpref (l++r) a = xpref l a + xpref r a := filt_append l r _
theorem isolated_weight (l m : List Event) (e : Event) (a b : Int)
    (ha : ¬ e.x < a) (hb : e.x < b)
    (hl : ∀ f ∈ l, f.x < a ↔ f.x < b)
    (hm : ∀ f ∈ m, f.x < a ↔ f.x < b)
    (hzeroa : xpref (l++e::m) a = 0)
    (hzerob : xpref (l++e::m) b = 0) : e.w = 0 := by
  have hl' : xpref l a = xpref l b := by
    apply filt_congr
    intro f hf
    simp [hl f hf]
  have hm' : xpref m a = xpref m b := by
    apply filt_congr
    intro f hf
    simp [hm f hf]
  rw [xpref_append] at hzeroa hzerob
  have hca : xpref (e::m) a = xpref m a := by
    unfold xpref
    rw [filt_cons]
    simp [ha]
  have hcb : xpref (e::m) b = e.w + xpref m b := by
    unfold xpref
    rw [filt_cons]
    simp [hb]
  rw [hca] at hzeroa
  rw [hcb] at hzerob
  omega
#print axioms probe_prefix
#print axioms isolated_weight
theorem all_padding_forced (P G R C : List Event) (X Y : Int)
    (hBtop : ∀ f ∈ P++G, f.y < Y)
    (hBright : ∀ f ∈ P++G, f.x < X)
    (hRy : ∀ f ∈ R, f.y = Y) (hRx : ∀ f ∈ R, f.x < X)
    (hCx : ∀ f ∈ C, f.x = X) (hCy : ∀ f ∈ C, f.y < Y)
    (hrs : R.Pairwise (fun a b => a.x < b.x))
    (hcs : C.Pairwise (fun a b => a.y < b.y))
    (hrm : ∀ f ∈ R, f.w %2 = 0)
    (hcm : ∀ f ∈ C, f.w %2 = 0)
    (hgm : ∀ f ∈ G, f.w %2 = 0)
    (hpm : ∀ a, xpref P a %2 = 0)
    (hsep : ∀ g ∈ G, ∃ l m : List Event, ∃ a b : Event,
      G = l++g::m ∧ a ∈ R ∧ b ∈ R ∧ ¬ g.x < a.x ∧ g.x < b.x ∧
      (∀ f ∈ P++l, f.x < a.x ↔ f.x < b.x) ∧
      (∀ f ∈ m, f.x < a.x ↔ f.x < b.x))
    (hc : anchorCap (P++G++R++C)) :
    (∀ f ∈ G, f.w=0) ∧ (∀ f ∈ R, f.w=0) ∧ (∀ f ∈ C, f.w=0) := by
  have hC : ∀ f ∈ C, f.w = 0 := by
    apply col_probe_force (P++G++R) C X _ hCx hcs hcm hc
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hBright f hf
    · exact hRx f hf
  have hp : (P++G++R++C).Perm (P++G++C++R) := by
    simpa only [List.append_assoc] using (List.Perm.append_left (P++G) (List.perm_append_comm (l₁:=R) (l₂:=C)))
  have hR : ∀ f ∈ R, f.w = 0 := by
    apply row_probe_force (P++G++C) R Y _ hRy hrs hrm (anchor_perm hp hc)
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact hBtop f hf
    · exact hCy f hf
  have hpre : ∀ e ∈ R, xpref (P++G) e.x = 0 := by
    intro e he
    apply probe_prefix (P++G) R C e he _ _ _ hc
    · rw [xpref_append]
      have h := hpm e.x
      have hg : xpref G e.x %2=0 := filt_div2 G _ hgm
      omega
    · intro f hf
      rw [hRy e he]
      exact hBtop f hf
    · intro f hf
      exact (hRy f hf).trans (hRy e he).symm
    · intro f hf
      rw [hCx f hf]
      have hh := hRx e he
      omega
  refine ⟨?_,hR,hC⟩
  intro g hg
  obtain ⟨l,m,a,b,heq,ha,hb,hga,hgb,hl,hm⟩ := hsep g hg
  have hpa := hpre a ha
  have hpb := hpre b hb
  rw [heq, ←List.append_assoc] at hpa hpb
  exact isolated_weight (P++l) m g a.x b.x hga hgb hl hm hpa hpb
#print axioms all_padding_forced
def K (N : Nat) := N + 3
def U (N : Nat) := (N+2)*K N
def far (N : Nat) : Int := ((2*U N+1 : Nat) : Int)
def orig (N : Nat) (e : Event) : Event :=
  ⟨((2*K N*(e.x.toNat+1) : Nat) : Int),
   ((2*K N*(e.y.toNat+1) : Nat) : Int),e.w⟩
def gridEvent (N u : Nat) (w : Int) : Event :=
  ⟨((2*u : Nat) : Int),
   ((2*((u%K N-1)*K N+u/K N+1) : Nat) : Int),w⟩
def grid (N : Nat) (w : Nat → Int) : List Event :=
  ((List.range (U N)).filter fun u => u%K N != 0).map fun u => gridEvent N u (w u)
def row (N : Nat) (w : Nat → Int) : List Event :=
  (List.range (U N)).map fun u => ⟨((2*u+1 : Nat):Int),far N,w u⟩
def col (N : Nat) (w : Nat → Int) : List Event :=
  (List.range (U N)).map fun u => ⟨far N,((2*u+1 : Nat):Int),w u⟩
theorem grid_mem (N : Nat) (w : Nat → Int) (e : Event) :
    e ∈ grid N w ↔ ∃ u, u < U N ∧ u%K N ≠ 0 ∧ e = gridEvent N u (w u) := by
  simp only [grid,List.mem_map,List.mem_filter,List.mem_range, bne_iff_ne]
  constructor
  · rintro ⟨u,⟨hu,hm⟩,rfl⟩
    exact ⟨u,hu,hm,rfl⟩
  · rintro ⟨u,hu,hm,rfl⟩
    exact ⟨u,⟨hu,hm⟩,rfl⟩
theorem grid_y_index_bound (N u : Nat) (hu : u < U N) (_hm : u%K N ≠ 0) :
    (u%K N-1)*K N+u/K N+1 < U N := by
  have hk : 0 < K N := by simp [K]
  have hrem := Nat.mod_lt u hk
  have hdiv : u/K N < N+2 := (Nat.div_lt_iff_lt_mul hk).2 hu
  have hle : u%K N-1 ≤ N+1 := by have hk' : K N = N+3 := rfl; omega
  have hp := Nat.mul_le_mul_right (K N) hle
  have hU : U N = (N+1)*K N + K N := by unfold U; rw [show N+2=N+1+1 by omega,Nat.add_mul]; simp
  rw [hU]
  unfold K at *
  omega
theorem grid_bound (N : Nat) (w : Nat → Int) (e : Event) (he : e ∈ grid N w) :
    0 ≤ e.x ∧ 0 ≤ e.y ∧ e.x < far N ∧ e.y < far N := by
  obtain ⟨u,hu,hm,rfl⟩ := (grid_mem N w e).1 he
  have hy := grid_y_index_bound N u hu hm
  simp only [gridEvent,far]
  omega
theorem grid_sorted (N : Nat) (w : Nat → Int) :
    (grid N w).Pairwise (fun a b => a.x < b.x) := by
  unfold grid
  rw [List.pairwise_map]
  apply (List.Pairwise.filter _ List.pairwise_lt_range).imp
  intro a b h
  simp only [gridEvent]
  omega
theorem row_sorted (N : Nat) (w : Nat → Int) :
    (row N w).Pairwise (fun a b => a.x < b.x) := by
  unfold row
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro a b h
  change ((2*a+1 : Nat):Int) < ((2*b+1 : Nat):Int)
  omega
theorem col_sorted (N : Nat) (w : Nat → Int) :
    (col N w).Pairwise (fun a b => a.y < b.y) := by
  unfold col
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro a b h
  change ((2*a+1 : Nat):Int) < ((2*b+1 : Nat):Int)
  omega
#print axioms grid_bound
#print axioms grid_sorted
#print axioms row_sorted
#print axioms col_sorted
theorem original_x_not_grid (N u : Nat) (hm : u%K N ≠ 0) (e : Event) :
    (orig N e).x ≠ (gridEvent N u 0).x := by
  intro he
  have h : 2*K N*(e.x.toNat+1) = 2*u := by
    simpa only [orig,gridEvent,Int.ofNat_inj] using he
  have hu : K N*(e.x.toNat+1)=u := by rw [Nat.mul_assoc] at h; omega
  apply hm
  rw [←hu,Nat.mul_mod_right]
theorem isolated_even (x : Int) (u : Nat) (hev : x%2=0) (hne : x ≠ ((2*u:Nat):Int)) :
    x < ((2*u:Nat):Int)-1 ↔ x < ((2*u:Nat):Int)+1 := by omega
theorem grid_even (N : Nat) (w : Nat→Int) (f : Event) (hf : f ∈ grid N w) : f.x%2=0 := by
  obtain ⟨u,hu,hm,rfl⟩ := (grid_mem N w f).1 hf
  simp only [gridEvent]
  omega
theorem grid_sep (N : Nat) (P : List Event) (wg wr : Nat → Int) :
    ∀ g ∈ grid N wg, ∃ l m : List Event, ∃ a b : Event,
      grid N wg = l++g::m ∧ a ∈ row N wr ∧ b ∈ row N wr ∧ ¬ g.x < a.x ∧ g.x < b.x ∧
      (∀ f ∈ P.map (orig N) ++ l, f.x < a.x ↔ f.x < b.x) ∧
      (∀ f ∈ m, f.x < a.x ↔ f.x < b.x) := by
  intro g hg
  obtain ⟨u,hu,hum,hgu⟩ := (grid_mem N wg g).1 hg
  obtain ⟨l,m,hs⟩ := List.mem_iff_append.mp hg
  have hpos : 0<u := by cases u with | zero => simp at hum | succ u => omega
  let a : Event := ⟨((2*(u-1)+1:Nat):Int),far N,wr (u-1)⟩
  let b : Event := ⟨((2*u+1:Nat):Int),far N,wr u⟩
  have ha : a ∈ row N wr := List.mem_map.mpr ⟨u-1,List.mem_range.mpr (by omega),rfl⟩
  have hb : b ∈ row N wr := List.mem_map.mpr ⟨u,List.mem_range.mpr hu,rfl⟩
  have hax : a.x = ((2*u:Nat):Int)-1 := by dsimp [a]; omega
  have hbx : b.x = ((2*u:Nat):Int)+1 := by rfl
  have hgx : g.x = ((2*u:Nat):Int) := by rw [hgu]; rfl
  have hp := grid_sorted N wg
  rw [hs,List.pairwise_append,List.pairwise_cons] at hp
  refine ⟨l,m,a,b,hs,ha,hb,by omega,by omega,?_,?_⟩
  · intro f hf
    rw [hax,hbx]
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
      apply isolated_even
      · simp only [orig,Nat.mul_assoc]; omega
      · exact original_x_not_grid N u hum e
    · have hfg := hp.2.2 f hf g (by simp)
      apply isolated_even
      · exact grid_even N wg f (by rw [hs]; simp [hf])
      · omega
  · intro f hf
    rw [hax,hbx]
    have hgf := hp.2.1.1 f hf
    apply isolated_even
    · exact grid_even N wg f (by rw [hs]; simp [hf])
    · omega
#print axioms grid_sep
theorem grid_code (N a b : Nat) (ha : a<N+2) (hb:b<N+2) :
    let u := a*K N+b+1
    u < U N ∧ u%K N = b+1 ∧ u/K N = a := by
  dsimp
  have hk : 0<K N := by simp [K]
  have hrem : b+1<K N := by simp only [K]; omega
  have hp := Nat.mul_le_mul_right (K N) (show a+1≤N+2 by omega)
  rw [Nat.add_mul] at hp
  have hU : a*K N+b+1 < U N := by unfold U; omega
  have hmod : (a*K N+b+1)%K N=b+1 := by
    rw [Nat.add_assoc,Nat.mul_comm a,Nat.mul_add_mod,Nat.mod_eq_of_lt hrem]
  have hdiv : (a*K N+b+1)/K N=a := by
    rw [Nat.add_assoc,Nat.add_comm (a*K N),Nat.mul_comm a,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hrem]
    omega
  exact ⟨hU,hmod,hdiv⟩
theorem grid_cut (N i a b : Nat) (hb : b<N+2) :
    2*K N*(i+1) < 2*(a*K N+b+1) ↔ i<a := by
  have hk : 0<K N := by simp [K]
  have he : 2*K N*(i+1) = 2*((i+1)*K N) := by rw [Nat.mul_assoc,Nat.mul_comm (K N) (i+1)]
  rw [he]
  constructor
  · intro h
    by_cases hia : i<a
    · exact hia
    · exfalso
      have hh := Nat.mul_le_mul_right (K N) (show a+1≤i+1 by omega)
      rw [Nat.add_mul] at hh
      have hrem : b+1<K N := by simp only [K]; omega
      omega
  · intro h
    have hh := Nat.mul_le_mul_right (K N) (show i+1≤a by omega)
    omega
theorem arbitrary_cut (N : Nat) (z : Int) :
    ∃ a < N+2, ∀ i ≤ N, (((2*K N*(i+1):Nat):Int) < z ↔ i<a) := by
  let k := 2*K N
  have hk : 0<k := by simp [k,K]
  by_cases hz : z≤0
  · refine ⟨0,by omega,?_⟩
    intro i hi
    omega
  · let a := min (N+1) ((z-1).toNat/k)
    refine ⟨a,by omega,?_⟩
    intro i hi
    have hnat := Int.toNat_of_nonneg (a:=z-1) (by omega)
    have he : k*(i+1)=(i+1)*k := Nat.mul_comm _ _
    have hle := Nat.le_div_iff_mul_le (x:=i+1) (y:=(z-1).toNat) hk
    change (((k*(i+1):Nat):Int)<z ↔ i<a)
    rw [he]
    have h0 : (((i+1)*k:Nat):Int)<z ↔ (i+1)*k ≤ (z-1).toNat := by omega
    rw [h0,←hle]
    dsimp [a]
    omega
theorem grid_coverage (N : Nat) (P : List Event) (wg wr wc : Nat→Int)
    (hP : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int)) :
    ∀ x y : Int, ∃ e ∈ P.map (orig N) ++ (grid N wg ++ row N wr ++ col N wc),
      ∀ f ∈ P.map (orig N), (f.x<x ↔ f.x<e.x) ∧ (f.y<y ↔ f.y<e.y) := by
  intro x y
  obtain ⟨a,ha,hax⟩ := arbitrary_cut N x
  obtain ⟨b,hb,hby⟩ := arbitrary_cut N y
  let u := a*K N+b+1
  have hc := grid_code N a b ha hb
  have hu : u < U N := hc.1
  have hm : u%K N = b+1 := hc.2.1
  have hd : u/K N = a := hc.2.2
  let e := gridEvent N u (wg u)
  have he : e ∈ grid N wg := (grid_mem N wg e).2 ⟨u,hu,by omega,rfl⟩
  refine ⟨e,by simp [he],?_⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hx,hxN,hy,hyN⟩ := hP g hg
  have hix : g.x.toNat≤N := by omega
  have hiy : g.y.toNat≤N := by omega
  have hycoord : e.y = ((2*(b*K N+a+1):Nat):Int) := by
    change (((2*((u%K N-1)*K N+u/K N+1):Nat)):Int) = _
    rw [hm,hd]
    simp
  have hxcoord : e.x = ((2*(a*K N+b+1):Nat):Int) := rfl
  constructor
  · change (((2*K N*(g.x.toNat+1):Nat):Int)<x ↔ _)
    rw [hax _ hix]
    change g.x.toNat<a ↔ (((2*K N*(g.x.toNat+1):Nat):Int)<e.x)
    rw [hxcoord,Int.ofNat_lt,grid_cut N _ a b hb]
  · change (((2*K N*(g.y.toNat+1):Nat):Int)<y ↔ _)
    rw [hby _ hiy]
    change g.y.toNat<b ↔ (((2*K N*(g.y.toNat+1):Nat):Int)<e.y)
    rw [hycoord,Int.ofNat_lt,grid_cut N _ b a ha]
#print axioms grid_coverage
theorem orig_bound (N : Nat) (e : Event) (hx : e.x.toNat≤N) (hy : e.y.toNat≤N) :
    (orig N e).x < far N ∧ (orig N e).y < far N := by
  have hx' := Nat.mul_le_mul_right (K N) (show e.x.toNat+1≤N+1 by omega)
  have hy' := Nat.mul_le_mul_right (K N) (show e.y.toNat+1≤N+1 by omega)
  have hU : U N = (N+1)*K N+K N := by unfold U; rw [show N+2=N+1+1 by omega,Nat.add_mul]; simp
  simp only [orig,far,Nat.mul_assoc,Nat.mul_comm (K N) (_+1)]
  rw [hU]
  omega
theorem padded_cap_exact (N : Nat) (P : List Event) (wg wr wc : Nat → Int)
    (hP : ∀ e ∈ P, 0≤e.x ∧ e.x ≤ (N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int))
    (hpm : ∀ a, xpref (P.map (orig N)) a %2=0)
    (hg : ∀ u, wg u%2=0) (hr : ∀ u, wr u%2=0) (hc : ∀ u, wc u%2=0) :
    anchorCap (P.map (orig N) ++ grid N wg ++ row N wr ++ col N wc) ↔
      fullCap (P.map (orig N)) ∧ (∀ f ∈ grid N wg, f.w=0) ∧
      (∀ f ∈ row N wr, f.w=0) ∧ (∀ f ∈ col N wc, f.w=0) := by
  have hm : ∀ f ∈ P.map (orig N)++grid N wg, f.x<far N ∧ f.y<far N := by
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
      obtain ⟨hx,hxN,hy,hyN⟩ := hP e he
      exact orig_bound N e (by omega) (by omega)
    · exact ⟨(grid_bound N wg f hf).2.2.1,(grid_bound N wg f hf).2.2.2⟩
  have hR : ∀ f ∈ row N wr, f.y=far N ∧ f.x<far N ∧ f.w%2=0 := by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    have hu' := List.mem_range.mp hu
    change far N=far N ∧ (((2*u+1:Nat):Int)<far N) ∧ wr u%2=0
    refine ⟨rfl,?_,hr u⟩
    unfold far
    omega
  have hC : ∀ f ∈ col N wc, f.x=far N ∧ f.y<far N ∧ f.w%2=0 := by
    intro f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
    have hu' := List.mem_range.mp hu
    change far N=far N ∧ (((2*u+1:Nat):Int)<far N) ∧ wc u%2=0
    refine ⟨rfl,?_,hc u⟩
    unfold far
    omega
  have hG : ∀ f ∈ grid N wg, f.w%2=0 := by
    intro f hf
    obtain ⟨u,_,_,rfl⟩ := (grid_mem N wg f).1 hf
    exact hg u
  constructor
  · intro h
    obtain ⟨hgz,hrz,hcz⟩ := all_padding_forced _ _ _ _ (far N) (far N)
      (fun f hf => (hm f hf).2) (fun f hf => (hm f hf).1)
      (fun f hf => (hR f hf).1) (fun f hf => (hR f hf).2.1)
      (fun f hf => (hC f hf).1) (fun f hf => (hC f hf).2.1)
      (row_sorted N wr) (col_sorted N wc) (fun f hf => (hR f hf).2.2)
      (fun f hf => (hC f hf).2.2) hG hpm (grid_sep N P wg wr) h
    have hz : ∀ f ∈ grid N wg++row N wr++col N wc, f.w=0 := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact hgz f hf
        · exact hrz f hf
      · exact hcz f hf
    refine ⟨(anchor_to_full _ _ hz (grid_coverage N P wg wr wc hP)).1 ?_,hgz,hrz,hcz⟩
    simpa only [List.append_assoc] using h
  · rintro ⟨hfull,hgz,hrz,hcz⟩
    have hz : ∀ f ∈ grid N wg++row N wr++col N wc, f.w=0 := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · rcases List.mem_append.mp hf with hf | hf
        · exact hgz f hf
        · exact hrz f hf
      · exact hcz f hf
    have h := (anchor_to_full _ _ hz (grid_coverage N P wg wr wc hP)).2 hfull
    simpa only [List.append_assoc] using h
#print axioms padded_cap_exact
theorem filt_map (l : List Event) (f : Event→Event) (p : Event→Bool)
    (hw : ∀ e, (f e).w=e.w) :
    filt (l.map f) p = filt l (p ∘ f) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons,filt_cons,Function.comp_apply,hw,ih]
theorem scale_xpref (N : Nat) (P : List Event)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int))
    (hmod : ∀ a:Int, xpref P a%2=0) (a:Int) :
    xpref (P.map (orig N)) a %2=0 := by
  obtain ⟨k,hk,h⟩ := arbitrary_cut N a
  have heq : xpref (P.map (orig N)) a = xpref P (k:Int) := by
    unfold xpref
    rw [filt_map _ _ _ (by intro e; rfl)]
    apply filt_congr
    intro e he
    have hn := hp e he
    have hi : e.x.toNat≤N := by omega
    have hh := h e.x.toNat hi
    have hh' : (orig N e).x < a ↔ e.x < (k:Int) := by
      change (((2*K N*(e.x.toNat+1):Nat):Int)<a ↔ _)
      rw [hh]
      omega
    simp [Function.comp_apply,hh']
  rw [heq]
  exact hmod _
theorem scale_full (N : Nat) (P : List Event)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int)) :
    fullCap (P.map (orig N)) ↔ fullCap P := by
  constructor
  · intro hc a b L B
    let ax : Nat := min (N+1) a.toNat
    let byy : Nat := min (N+1) b.toNat
    let x : Int := ((2*K N*(ax+1):Nat):Int)
    let y : Int := ((2*K N*(byy+1):Nat):Int)
    have h := hc x y L B
    have heq : quadrant (P.map (orig N)) x y L B = quadrant P a b L B := by
      unfold quadrant
      rw [filt_map _ _ _ (by intro e; rfl)]
      apply filt_congr
      intro e he
      obtain ⟨hx,hxn,hy,hyn⟩ := hp e he
      have hk : 0<2*K N := by simp [K]
      have h1 : (orig N e).x < x ↔ e.x < a := by
        change (((2*K N*(e.x.toNat+1):Nat):Int)<((2*K N*(ax+1):Nat):Int) ↔ _)
        rw [Int.ofNat_lt,Nat.mul_comm (2*K N) (e.x.toNat+1),Nat.mul_comm (2*K N) (ax+1),Nat.mul_lt_mul_right hk]
        dsimp [ax]
        omega
      have h2 : (orig N e).y < y ↔ e.y < b := by
        change (((2*K N*(e.y.toNat+1):Nat):Int)<((2*K N*(byy+1):Nat):Int) ↔ _)
        rw [Int.ofNat_lt,Nat.mul_comm (2*K N) (e.y.toNat+1),Nat.mul_comm (2*K N) (byy+1),Nat.mul_lt_mul_right hk]
        dsimp [byy]
        omega
      simp [Function.comp_apply,h1,h2]
    rwa [heq] at h
  · intro hc a b L B
    obtain ⟨k,hk,hax⟩ := arbitrary_cut N a
    obtain ⟨j,hj,hby⟩ := arbitrary_cut N b
    have heq : quadrant (P.map (orig N)) a b L B = quadrant P (k:Int) (j:Int) L B := by
      unfold quadrant
      rw [filt_map _ _ _ (by intro e; rfl)]
      apply filt_congr
      intro e he
      obtain ⟨hx,hxn,hy,hyn⟩ := hp e he
      have h1 : (orig N e).x<a ↔ e.x<(k:Int) := by
        change (((2*K N*(e.x.toNat+1):Nat):Int)<a ↔ _)
        rw [hax _ (by omega)]
        omega
      have h2 : (orig N e).y<b ↔ e.y<(j:Int) := by
        change (((2*K N*(e.y.toNat+1):Nat):Int)<b ↔ _)
        rw [hby _ (by omega)]
        omega
      simp [Function.comp_apply,h1,h2]
    rw [heq]
    exact hc _ _ _ _
#print axioms scale_xpref
#print axioms scale_full
def bitW (b : Bool) : Int := if b then 1 else -1
abbrev Pair := Bool × Bool
def pairW (t : Pair) : Int := bitW t.1 + bitW t.2
def pairPos (t : Pair) : Nat := t.1.toNat + t.2.toNat
def pairs : List Pair := [(false,false),(false,true),(true,false),(true,true)]
theorem pairW_eq (t : Pair) : pairW t = 2*(pairPos t : Int)-2 := by
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;> decide
theorem pair_mod2 (t : Pair) : pairW t%2=0 := by rw [pairW_eq]; omega
theorem pair_balanced_iff (t : Pair) : pairW t=0 ↔ pairPos t=1 := by rw [pairW_eq]; omega
theorem balanced_pairs_count : (pairs.filter fun t => pairW t==0).length=2 := by decide
def allPairs : Nat → List (List Pair)
  | 0 => [[]]
  | n+1 => pairs.flatMap fun t => (allPairs n).map (List.cons t)
def allBalanced : Nat → List (List Pair)
  | 0 => [[]]
  | n+1 => (pairs.filter fun t => pairW t == 0).flatMap fun t => (allBalanced n).map (List.cons t)
theorem list_flatMap_const_length {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (h : ∀ a ∈ l, (f a).length=k) : (l.flatMap f).length=l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have ht : ∀ b ∈ l, (f b).length=k := fun b hb => h b (by simp [hb])
    simp only [List.flatMap_cons,List.length_append,List.length_cons,ha,ih ht,Nat.add_mul]
    omega
theorem allBalanced_count (n : Nat) : (allBalanced n).length=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allBalanced]
    rw [list_flatMap_const_length _ _ (2^n) (by intro a ha; simp [ih]),
      balanced_pairs_count,Nat.pow_succ,Nat.mul_comm]
def expand (e : Event) (t : Pair) : List Event :=
  [⟨e.x,e.y,bitW t.1⟩,⟨e.x,e.y,bitW t.2⟩]
def weighted (e : Event) (t : Pair) : Event := ⟨e.x,e.y,pairW t⟩
theorem quadrant_expand (e : Event) (t : Pair) (a b:Int) (L B:Bool) :
    quadrant (expand e t) a b L B = quadrant [weighted e t] a b L B := by
  unfold quadrant expand weighted
  simp only [filt_cons,filt_nil,pairW]
  split <;> simp_all <;> omega
def expandAll (l : List (Event×Pair)) : List Event := l.flatMap fun p => expand p.1 p.2
def weightedAll (l : List (Event×Pair)) : List Event := l.map fun p => weighted p.1 p.2
theorem quad_expandAll (l : List (Event×Pair)) (a b:Int) (L B:Bool) :
    quadrant (expandAll l) a b L B = quadrant (weightedAll l) a b L B := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change quadrant (expand p.1 p.2 ++ expandAll l) a b L B =
      quadrant ([weighted p.1 p.2]++weightedAll l) a b L B
    rw [quadrant_append,quadrant_append,quadrant_expand,ih]
theorem anchor_coords_expand (l : List (Event×Pair)) :
    (∀ e ∈ expandAll l, ∃ f ∈ weightedAll l, e.x=f.x ∧ e.y=f.y) ∧
    (∀ f ∈ weightedAll l, ∃ e ∈ expandAll l, e.x=f.x ∧ e.y=f.y) := by
  constructor
  · intro e he
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
    refine ⟨weighted p.1 p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
    have he' : e=⟨p.1.x,p.1.y,bitW p.2.1⟩ ∨ e=⟨p.1.x,p.1.y,bitW p.2.2⟩ := by simpa [expand] using he
    rcases he' with rfl | rfl <;> exact ⟨rfl,rfl⟩
  · intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact ⟨⟨p.1.x,p.1.y,bitW p.2.1⟩,List.mem_flatMap.mpr ⟨p,hp,by simp [expand]⟩,rfl,rfl⟩
theorem anchor_expand_equiv (P : List Event) (l : List (Event×Pair)) :
    anchorCap (P++expandAll l) ↔ anchorCap (P++weightedAll l) := by
  have hq : ∀ a b L B, quadrant (P++expandAll l) a b L B =
      quadrant (P++weightedAll l) a b L B := by
    intro a b L B
    rw [quadrant_append,quadrant_append,quad_expandAll]
  obtain ⟨h1,h2⟩ := anchor_coords_expand l
  constructor
  · intro hc f hf L B
    rw [←hq]
    rcases List.mem_append.mp hf with hf | hf
    · exact hc f (List.mem_append.mpr (Or.inl hf)) L B
    · obtain ⟨e,he,hx,hy⟩ := h2 f hf
      rw [←hx,←hy]
      exact hc e (List.mem_append.mpr (Or.inr he)) L B
  · intro hc e he L B
    rw [hq]
    rcases List.mem_append.mp he with he | he
    · exact hc e (List.mem_append.mpr (Or.inl he)) L B
    · obtain ⟨f,hf,hx,hy⟩ := h1 e he
      rw [hx,hy]
      exact hc f (List.mem_append.mpr (Or.inr hf)) L B
#print axioms allBalanced_count
#print axioms anchor_expand_equiv
def gridPairs (N : Nat) (tg : Nat→Pair) : List (Event×Pair) :=
  ((List.range (U N)).filter fun u => u%K N !=0).map fun u => (gridEvent N u 0,tg u)
def rowPairs (N : Nat) (tr : Nat→Pair) : List (Event×Pair) :=
  (List.range (U N)).map fun u => (⟨((2*u+1:Nat):Int),far N,0⟩,tr u)
def colPairs (N : Nat) (tc : Nat→Pair) : List (Event×Pair) :=
  (List.range (U N)).map fun u => (⟨far N,((2*u+1:Nat):Int),0⟩,tc u)
def padPairs (N : Nat) (tg tr tc : Nat→Pair) :=
  gridPairs N tg++rowPairs N tr++colPairs N tc
theorem weighted_pad (N : Nat) (tg tr tc : Nat→Pair) :
    weightedAll (padPairs N tg tr tc) =
      grid N (pairW ∘ tg)++row N (pairW ∘ tr)++col N (pairW ∘ tc) := by
  simp only [weightedAll,padPairs,gridPairs,rowPairs,colPairs,grid,row,col,
    List.map_append,List.map_map,Function.comp_def,weighted,gridEvent]
theorem weighted_all_zero (l : List (Event×Pair)) :
    (∀ f ∈ weightedAll l, f.w=0) ↔ (∀ p ∈ l, pairPos p.2=1) := by
  constructor
  · intro h p hp
    have hh := h (weighted p.1 p.2) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    exact (pair_balanced_iff p.2).1 hh
  · intro h f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    exact (pair_balanced_iff p.2).2 (h p hp)
theorem padded_label_cap_exact (N : Nat) (P : List Event) (tg tr tc : Nat→Pair)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int))
    (hmod : ∀ a:Int, xpref P a%2=0) :
    anchorCap (P.map (orig N) ++ expandAll (padPairs N tg tr tc)) ↔
      fullCap P ∧ (∀ p ∈ padPairs N tg tr tc, pairPos p.2=1) := by
  rw [anchor_expand_equiv,←weighted_all_zero,weighted_pad]
  simp only [←List.append_assoc]
  rw [padded_cap_exact N P (pairW ∘ tg) (pairW ∘ tr) (pairW ∘ tc) hp
    (scale_xpref N P (fun e he => ⟨(hp e he).1,(hp e he).2.1⟩) hmod)
    (fun u=>pair_mod2 (tg u)) (fun u=>pair_mod2 (tr u)) (fun u=>pair_mod2 (tc u)),
    scale_full N P hp]
  constructor
  · rintro ⟨hP,hG,hR,hC⟩
    refine ⟨hP,?_⟩
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · rcases List.mem_append.mp hf with hf | hf
      · exact hG f hf
      · exact hR f hf
    · exact hC f hf
  · rintro ⟨hP,hpad⟩
    exact ⟨hP,fun f hf => hpad f (by simp [hf]),fun f hf => hpad f (by simp [hf]),fun f hf => hpad f (by simp [hf])⟩
#print axioms padded_label_cap_exact
def isBalanced (t : Pair) : Bool := pairW t==0
theorem allBalanced_filter (n : Nat) :
    (allPairs n).filter (fun l => l.all isBalanced) = allBalanced n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [allPairs,allBalanced,List.filter_flatMap]
    have h : ∀ ts : List Pair, ts.flatMap (fun t =>
        ((allPairs n).map (List.cons t)).filter (fun l => l.all isBalanced)) =
        (ts.filter isBalanced).flatMap (fun t => (allBalanced n).map (List.cons t)) := by
      intro ts
      induction ts with
      | nil => rfl
      | cons a ts ht =>
        rw [List.flatMap_cons,ht]
        cases ha : isBalanced a
        · simp [List.filter_map,Function.comp_def,ha]
        · simp [List.filter_map,Function.comp_def,ha,ih]
    exact h pairs
theorem allPairs_length (n : Nat) (l : List Pair) (h : l ∈ allPairs n) :
    l.length=n := by
  induction n generalizing l with
  | zero => simpa [allPairs] using h
  | succ n ih =>
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    simp [ih t ht]
theorem allPairs_complete (l : List Pair) : l ∈ allPairs l.length := by
  induction l with
  | nil => simp [allPairs]
  | cons a l ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a,?_,List.mem_map.mpr ⟨l,ih,rfl⟩⟩
    obtain ⟨x,y⟩ := a
    cases x <;> cases y <;> decide
def positivePairs (l : List Pair) : Nat := (l.map pairPos).sum
theorem balanced_positive (l : List Pair) (h : l.all isBalanced = true) :
    positivePairs l=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have ha : pairPos a = 1 := (pair_balanced_iff a).mp (by simpa [isBalanced] using h.1)
    have hi := ih h.2
    unfold positivePairs at hi ⊢
    simp [ha,hi,Nat.add_comm]
theorem padding_count_exact (n : Nat) :
    ((allPairs n).filter fun l => l.all isBalanced && (positivePairs l == n)).length=2^n := by
  have h : (allPairs n).filter (fun l => l.all isBalanced && (positivePairs l == n)) =
      (allPairs n).filter (fun l => l.all isBalanced) := by
    apply List.filter_congr
    intro l hl
    cases hb : l.all isBalanced
    · simp
    · have hp := balanced_positive l hb
      have hn := allPairs_length n l hl
      simp [hp,hn]
  rw [h,allBalanced_filter,allBalanced_count]
#print axioms padding_count_exact
def gridIdx (N : Nat) := (List.range (U N)).filter fun u => u%K N !=0
def lookupPair (idx : List Nat) (ts : List Pair) (u : Nat) : Pair :=
  (ts[idx.idxOf u]?).getD (false,false)
theorem indexed_zip (idx : List Nat) (ts : List Pair) (f : Nat→Event)
    (hd : idx.Nodup) (hlen : idx.length=ts.length) :
    idx.map (fun u => (f u,lookupPair idx ts u)) = List.zipWith (fun u t => (f u,t)) idx ts := by
  induction idx generalizing ts with
  | nil => rfl
  | cons a idx ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      have ⟨ha,hnd⟩ := List.nodup_cons.mp hd
      have ht : idx.length=ts.length := by simpa using hlen
      have hhead : lookupPair (a::idx) (t::ts) a=t := by simp [lookupPair]
      have htail : ∀ u ∈ idx, lookupPair (a::idx) (t::ts) u = lookupPair idx ts u := by
        intro u hu
        have hne : a ≠ u := by intro he; exact ha (he ▸ hu)
        simp [lookupPair,List.idxOf_cons,hne]
      simp only [List.map_cons,List.zipWith_cons_cons,hhead]
      congr 1
      calc
        _ = idx.map (fun u => (f u,lookupPair idx ts u)) := by
          apply List.map_congr_left
          intro u hu
          rw [htail u hu]
        _ = _ := ih ts hnd ht
theorem zip_all (idx : List Nat) (ts : List Pair) (f:Nat→Event)
    (hlen:idx.length=ts.length) :
    (∀ p ∈ List.zipWith (fun u t => (f u,t)) idx ts, pairPos p.2=1) ↔
      ts.all isBalanced=true := by
  induction idx generalizing ts with
  | nil =>
    cases ts <;> simp_all
  | cons a idx ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      have h := ih ts (by simpa using hlen)
      simp only [List.zipWith_cons_cons,List.all_cons,Bool.and_eq_true]
      constructor
      · intro hall
        refine ⟨?_, h.mp (fun p hp => hall p (by simp [hp]))⟩
        have hh := hall (f a,t) (by simp)
        simpa [isBalanced] using (pair_balanced_iff t).2 hh
      · rintro ⟨ha,ht⟩ p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (pair_balanced_iff t).1 (by simpa [isBalanced] using ha)
        · exact h.mpr ht p hp
theorem indexed_labels_exact (N : Nat) (P : List Event) (gs rs cs : List Pair)
    (hgl : gs.length=(gridIdx N).length) (hrl : rs.length=U N) (hcl : cs.length=U N)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int))
    (hmod : ∀ a:Int, xpref P a%2=0) :
    anchorCap (P.map (orig N) ++ expandAll (padPairs N
      (lookupPair (gridIdx N) gs) (lookupPair (List.range (U N)) rs)
      (lookupPair (List.range (U N)) cs))) ↔
      fullCap P ∧ gs.all isBalanced=true ∧ rs.all isBalanced=true ∧ cs.all isBalanced=true := by
  rw [padded_label_cap_exact N P _ _ _ hp hmod]
  have hg : (gridIdx N).Nodup := List.Sublist.nodup List.filter_sublist List.nodup_range
  have hrg : (List.range (U N)).length=rs.length := by simp [hrl]
  have hcg : (List.range (U N)).length=cs.length := by simp [hcl]
  have h1 : gridPairs N (lookupPair (gridIdx N) gs) =
      List.zipWith (fun u t => (gridEvent N u 0,t)) (gridIdx N) gs :=
    indexed_zip _ _ _ hg hgl.symm
  have h2 : rowPairs N (lookupPair (List.range (U N)) rs) =
      List.zipWith (fun u t => (⟨((2*u+1:Nat):Int),far N,0⟩,t)) (List.range (U N)) rs :=
    indexed_zip _ _ _ List.nodup_range hrg
  have h3 : colPairs N (lookupPair (List.range (U N)) cs) =
      List.zipWith (fun u t => (⟨far N,((2*u+1:Nat):Int),0⟩,t)) (List.range (U N)) cs :=
    indexed_zip _ _ _ List.nodup_range hcg
  simp only [padPairs,h1,h2,h3]
  constructor
  · rintro ⟨hP,h⟩
    refine ⟨hP,?_,?_,?_⟩
    · apply (zip_all (gridIdx N) gs (fun u => gridEvent N u 0) hgl.symm).1
      intro p hp
      exact h p (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hp))))
    · apply (zip_all (List.range (U N)) rs (fun u => ⟨((2*u+1:Nat):Int),far N,0⟩) hrg).1
      intro p hp
      exact h p (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hp))))
    · apply (zip_all (List.range (U N)) cs (fun u => ⟨far N,((2*u+1:Nat):Int),0⟩) hcg).1
      intro p hp
      exact h p (List.mem_append.mpr (Or.inr hp))
  · rintro ⟨hP,hg,hr,hc⟩
    refine ⟨hP,?_⟩
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact (zip_all _ _ _ hgl.symm).2 hg p hp
      · exact (zip_all _ _ _ hrg).2 hr p hp
    · exact (zip_all _ _ _ hcg).2 hc p hp
#print axioms indexed_labels_exact
def padConfigs (N : Nat) : List (List Pair × List Pair × List Pair) :=
  (allPairs (gridIdx N).length).flatMap fun g =>
    (allPairs (U N)).flatMap fun r =>
      (allPairs (U N)).map fun c => (g,r,c)
def configBalanced (t : List Pair × List Pair × List Pair) : Bool :=
  t.1.all isBalanced && t.2.1.all isBalanced && t.2.2.all isBalanced
def configPos (t : List Pair × List Pair × List Pair) : Nat :=
  positivePairs t.1 + positivePairs t.2.1 + positivePairs t.2.2
def padNum (N : Nat) : Nat := (gridIdx N).length + U N + U N
theorem config_lengths (N : Nat) (t : List Pair × List Pair × List Pair) (h : t ∈ padConfigs N) :
    t.1.length=(gridIdx N).length ∧ t.2.1.length=U N ∧ t.2.2.length=U N := by
  obtain ⟨g,hg,h⟩ := List.mem_flatMap.mp h
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp h
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h
  exact ⟨allPairs_length _ _ hg,allPairs_length _ _ hr,allPairs_length _ _ hc⟩
theorem config_balanced_pos (N : Nat) (t : List Pair × List Pair × List Pair)
    (h : t ∈ padConfigs N) (hb : configBalanced t=true) : configPos t=padNum N := by
  obtain ⟨hg,hr,hc⟩ := config_lengths N t h
  simp only [configBalanced,Bool.and_eq_true] at hb
  simp [configPos,padNum,balanced_positive _ hb.1.1,balanced_positive _ hb.1.2,
    balanced_positive _ hb.2,hg,hr,hc]
theorem pad_config_count (N : Nat) :
    ((padConfigs N).filter configBalanced).length=2^(padNum N) := by
  have gen (G R C : List (List Pair)) :
      (G.flatMap (fun g => R.flatMap (fun r => C.map fun c => (g,r,c)))).filter configBalanced =
      (G.filter (fun g => g.all isBalanced)).flatMap (fun g =>
        (R.filter (fun r => r.all isBalanced)).flatMap (fun r =>
          (C.filter (fun c => c.all isBalanced)).map fun c => (g,r,c))) := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      simp only [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
      cases hg : g.all isBalanced
      · simp [List.filter_flatMap,List.filter_map,Function.comp_def,configBalanced,hg]
      · simp only [ite_true]
        congr 1
        clear ih G
        induction R with
        | nil => rfl
        | cons r R ihr =>
          simp only [List.flatMap_cons,List.filter_append,ihr,List.filter_cons]
          cases hr : r.all isBalanced <;>
            simp [List.filter_map,Function.comp_def,configBalanced,hg,hr]
  have h : (padConfigs N).filter configBalanced =
      (allBalanced (gridIdx N).length).flatMap fun g =>
        (allBalanced (U N)).flatMap fun r =>
          (allBalanced (U N)).map fun c => (g,r,c) := by
    unfold padConfigs
    rw [gen,allBalanced_filter,allBalanced_filter]
  rw [h]
  rw [list_flatMap_const_length _ _ (2^(U N)*2^(U N)) (by
    intro g hg
    rw [list_flatMap_const_length _ _ (2^(U N)) (by intro r hr; simp [allBalanced_count]),allBalanced_count])]
  rw [allBalanced_count]
  simp [padNum,Nat.pow_add,Nat.mul_assoc]
#print axioms pad_config_count
def actualPadded (N : Nat) (P : List Event) (t : List Pair × List Pair × List Pair) :=
  P.map (orig N) ++ expandAll (padPairs N (lookupPair (gridIdx N) t.1)
    (lookupPair (List.range (U N)) t.2.1) (lookupPair (List.range (U N)) t.2.2))
theorem config_cap (N : Nat) (P : List Event) (t : List Pair × List Pair × List Pair)
    (ht : t ∈ padConfigs N)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int))
    (hmod : ∀ a:Int, xpref P a%2=0) :
    anchorCap (actualPadded N P t) ↔ fullCap P ∧ configBalanced t=true := by
  obtain ⟨hg,hr,hc⟩ := config_lengths N t ht
  rw [actualPadded,indexed_labels_exact _ _ _ _ _ hg hr hc hp hmod]
  simp only [configBalanced,Bool.and_eq_true,and_assoc]
noncomputable def lowCount (Ps : List (List Event)) (pos : List Event→Nat) (p:Nat) : Nat := by
  classical
  exact (Ps.filter fun P => decide (fullCap P ∧ pos P=p)).length
noncomputable def paddedLowCount (N:Nat) (Ps : List (List Event)) (pos : List Event→Nat) (p:Nat) : Nat := by
  classical
  exact (Ps.flatMap fun P => (padConfigs N).filter fun t =>
    decide (anchorCap (actualPadded N P t) ∧ pos P+configPos t=p+padNum N)).length
theorem exact_count_factor (N : Nat) (Ps : List (List Event)) (pos : List Event→Nat) (p:Nat)
    (hp : ∀ P ∈ Ps, ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int))
    (hm : ∀ P ∈ Ps, ∀ a:Int, xpref P a%2=0) :
    paddedLowCount N Ps pos p = lowCount Ps pos p * 2^(padNum N) := by
  classical
  unfold paddedLowCount lowCount
  induction Ps with
  | nil => simp
  | cons P Ps ih =>
    have hpP := hp P (by simp)
    have hmP := hm P (by simp)
    have ht : ∀ t ∈ padConfigs N,
        (anchorCap (actualPadded N P t) ∧ pos P+configPos t=p+padNum N) ↔
          ((fullCap P ∧ pos P=p) ∧ configBalanced t=true) := by
      intro t ht
      rw [config_cap N P t ht hpP hmP]
      constructor
      · rintro ⟨⟨hf,hb⟩,hs⟩
        have hbp := config_balanced_pos N t ht hb
        exact ⟨⟨hf,by omega⟩,hb⟩
      · rintro ⟨⟨hf,hs⟩,hb⟩
        have hbp := config_balanced_pos N t ht hb
        exact ⟨⟨hf,hb⟩,by omega⟩
    have heq : (padConfigs N).filter (fun t => decide (anchorCap (actualPadded N P t) ∧ pos P+configPos t=p+padNum N)) =
      (padConfigs N).filter (fun t => decide ((fullCap P ∧ pos P=p) ∧ configBalanced t=true)) := by
      apply List.filter_congr
      intro t ht'
      simp [ht t ht']
    simp only [List.flatMap_cons,List.length_append,List.filter_cons,heq]
    rw [ih (fun Q hQ => hp Q (by simp [hQ])) (fun Q hQ => hm Q (by simp [hQ]))]
    by_cases hP : fullCap P ∧ pos P=p
    · simp [hP,pad_config_count,Nat.add_mul,Nat.add_comm]
    · simp [hP]
#print axioms exact_count_factor
def anchorCapK (k : Int) (l : List Event) : Prop :=
  ∀ e ∈ l, ∀ L B, -k ≤ quadrant l e.x e.y L B ∧ quadrant l e.x e.y L B ≤ k
def fullCapK (k : Int) (l : List Event) : Prop :=
  ∀ a b : Int, ∀ L B, -k ≤ quadrant l a b L B ∧ quadrant l a b L B ≤ k
theorem anchorCapK_one (l : List Event) : anchorCapK 1 l ↔ anchorCap l := Iff.rfl
theorem fullCapK_one (l : List Event) : fullCapK 1 l ↔ fullCap l := Iff.rfl
theorem scaled_capK (k : Int) (N : Nat) (P : List Event)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int)) :
    fullCapK k (P.map (orig N)) ↔ fullCapK k P := by
  constructor
  · intro hc a b L B
    let ax : Nat := min (N+1) a.toNat
    let byy : Nat := min (N+1) b.toNat
    let x : Int := ((2*K N*(ax+1):Nat):Int)
    let y : Int := ((2*K N*(byy+1):Nat):Int)
    have h := hc x y L B
    have heq : quadrant (P.map (orig N)) x y L B = quadrant P a b L B := by
      unfold quadrant
      rw [filt_map _ _ _ (by intro e; rfl)]
      apply filt_congr
      intro e he
      obtain ⟨hx,hxn,hy,hyn⟩ := hp e he
      have hk : 0<2*K N := by simp [K]
      have h1 : (orig N e).x < x ↔ e.x < a := by
        change (((2*K N*(e.x.toNat+1):Nat):Int)<((2*K N*(ax+1):Nat):Int) ↔ _)
        rw [Int.ofNat_lt,Nat.mul_comm (2*K N) (e.x.toNat+1),Nat.mul_comm (2*K N) (ax+1),Nat.mul_lt_mul_right hk]
        dsimp [ax]
        omega
      have h2 : (orig N e).y < y ↔ e.y < b := by
        change (((2*K N*(e.y.toNat+1):Nat):Int)<((2*K N*(byy+1):Nat):Int) ↔ _)
        rw [Int.ofNat_lt,Nat.mul_comm (2*K N) (e.y.toNat+1),Nat.mul_comm (2*K N) (byy+1),Nat.mul_lt_mul_right hk]
        dsimp [byy]
        omega
      simp [Function.comp_apply,h1,h2]
    rwa [heq] at h
  · intro hc a b L B
    obtain ⟨k',hk,hax⟩ := arbitrary_cut N a
    obtain ⟨j,hj,hby⟩ := arbitrary_cut N b
    have heq : quadrant (P.map (orig N)) a b L B = quadrant P (k':Int) (j:Int) L B := by
      unfold quadrant
      rw [filt_map _ _ _ (by intro e; rfl)]
      apply filt_congr
      intro e he
      obtain ⟨hx,hxn,hy,hyn⟩ := hp e he
      have h1 : (orig N e).x<a ↔ e.x<(k':Int) := by
        change (((2*K N*(e.x.toNat+1):Nat):Int)<a ↔ _)
        rw [hax _ (by omega)]
        omega
      have h2 : (orig N e).y<b ↔ e.y<(j:Int) := by
        change (((2*K N*(e.y.toNat+1):Nat):Int)<b ↔ _)
        rw [hby _ (by omega)]
        omega
      simp [Function.comp_apply,h1,h2]
    rw [heq]
    exact hc _ _ _ _
theorem anchor_fullK (k:Int) (l r : List Event) (hz : ∀ e ∈ r, e.w=0)
    (hcover : ∀ a b : Int, ∃ e ∈ l++r, ∀ f ∈ l,
      (f.x < a ↔ f.x < e.x) ∧ (f.y < b ↔ f.y < e.y)) :
    anchorCapK k (l++r) ↔ fullCapK k l := by
  constructor
  · intro hc a b L B
    obtain ⟨e,he,hcut⟩ := hcover a b
    have h := hc e he L B
    rw [balanced_padding l r hz] at h
    have heq : quadrant l a b L B = quadrant l e.x e.y L B := by
      apply filt_congr
      intro f hf
      obtain ⟨hx,hy⟩ := hcut f hf
      have hx' : decide (f.x<a) = decide (f.x<e.x) := by simp [hx]
      have hy' : decide (f.y<b) = decide (f.y<e.y) := by simp [hy]
      rw [hx',hy']
    rwa [heq]
  · intro hc e he L B
    rw [balanced_padding l r hz]
    exact hc e.x e.y L B
theorem anchor_expandK (k:Int) (P : List Event) (l : List (Event×Pair)) :
    anchorCapK k (P++expandAll l) ↔ anchorCapK k (P++weightedAll l) := by
  have hq : ∀ a b L B, quadrant (P++expandAll l) a b L B =
      quadrant (P++weightedAll l) a b L B := by
    intro a b L B
    rw [quadrant_append,quadrant_append,quad_expandAll]
  obtain ⟨h1,h2⟩ := anchor_coords_expand l
  constructor
  · intro hc f hf L B
    rw [←hq]
    rcases List.mem_append.mp hf with hf | hf
    · exact hc f (List.mem_append.mpr (Or.inl hf)) L B
    · obtain ⟨e,he,hx,hy⟩ := h2 f hf
      rw [←hx,←hy]
      exact hc e (List.mem_append.mpr (Or.inr he)) L B
  · intro hc e he L B
    rw [hq]
    rcases List.mem_append.mp he with he | he
    · exact hc e (List.mem_append.mpr (Or.inl he)) L B
    · obtain ⟨f,hf,hx,hy⟩ := h1 e he
      rw [hx,hy]
      exact hc f (List.mem_append.mpr (Or.inr hf)) L B
theorem observed_threshold_exact (N : Nat) (P : List Event) (tg tr tc : Nat→Pair)
    (hp : ∀ e ∈ P, 0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int))
    (hbalanced : ∀ p ∈ padPairs N tg tr tc, pairPos p.2=1)
    (k:Int) :
    anchorCapK k (P.map (orig N)++expandAll (padPairs N tg tr tc)) ↔ fullCapK k P := by
  rw [anchor_expandK,weighted_pad]
  have hz := (weighted_all_zero _).2 hbalanced
  rw [weighted_pad] at hz
  exact (anchor_fullK k _ _ hz (grid_coverage N P _ _ _ hp)).trans (scaled_capK k N P hp)
#print axioms observed_threshold_exact
end PairPad

namespace PairPad
def pairBits (t : Pair) : List Bool := [t.1,t.2]
def flattenBits (ts : List Pair) := ts.flatMap pairBits
theorem flattenBits_length (ts : List Pair) : (flattenBits ts).length=2*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (pairBits t++flattenBits ts).length = 2*(ts.length+1)
    rw [List.length_append,ih]
    simp [pairBits]; omega
theorem flattenBits_count (ts : List Pair) : (flattenBits ts).count true=positivePairs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    change ([a,b]++flattenBits ts).count true = pairPos (a,b)+positivePairs ts
    rw [List.count_append,ih]
    cases a <;> cases b <;> rfl
theorem flattenBits_inj (ts us : List Pair) (h : flattenBits ts=flattenBits us) : ts=us := by
  induction ts generalizing us with
  | nil =>
    have hh := congrArg List.length h
    rw [flattenBits_length,flattenBits_length] at hh
    have hz : us.length=0 := by simp at hh; omega
    exact (List.length_eq_zero_iff.mp hz).symm
  | cons t ts ih =>
    cases us with
    | nil =>
      have hh := congrArg List.length h
      rw [flattenBits_length,flattenBits_length] at hh
      simp at hh
    | cons u us =>
      obtain ⟨a,b⟩ := t
      obtain ⟨d,e⟩ := u
      change a::b::flattenBits ts=d::e::flattenBits us at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl,rfl,hh⟩ := h
      rw [ih us hh]
theorem flattenBits_surj (n : Nat) (b : List Bool) (h : b.length=2*n) :
    ∃ ts : List Pair, ts.length=n ∧ flattenBits ts=b := by
  induction n generalizing b with
  | zero =>
    have hb : b=[] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],rfl,by simp [flattenBits,hb]⟩
  | succ n ih =>
    cases b with
    | nil => simp at h    | cons a b =>
      cases b with
      | nil => simp at h; omega
      | cons c b =>
        have hh : b.length=2*n := by simp at h; omega
        obtain ⟨ts,ht,he⟩ := ih b hh
        exact ⟨(a,c)::ts,by simp [ht],by change a::c::flattenBits ts = a::c::b; rw [he]⟩
#print axioms flattenBits_inj
#print axioms flattenBits_surj
end PairPad

namespace PairPad
theorem allPairs_nodup (n:Nat) : (allPairs n).Nodup := by
  induction n with
  | zero => simp [allPairs]
  | succ n ih =>
    change List.Pairwise (fun a b => a ≠ b) (pairs.flatMap fun t => (allPairs n).map (List.cons t))
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro a ha
      rw [List.pairwise_map]
      exact ih.imp (fun h heq => h (List.cons.inj heq).2)
    · have h : pairs.Nodup := by decide
      apply h.imp
      intro a b hab x hx y hy he
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
      exact hab (List.cons.inj he).1
theorem padConfigs_mem (N : Nat) (t : List Pair × List Pair × List Pair) :
    t ∈ padConfigs N ↔ t.1.length=(gridIdx N).length ∧ t.2.1.length=U N ∧ t.2.2.length=U N := by
  constructor
  · exact config_lengths N t
  · rintro ⟨hg,hr,hc⟩
    obtain ⟨g,r,c⟩ := t
    exact List.mem_flatMap.mpr ⟨g,by simpa [hg] using allPairs_complete g,
      List.mem_flatMap.mpr ⟨r,by simpa [hr] using allPairs_complete r,
        List.mem_map.mpr ⟨c,by simpa [hc] using allPairs_complete c,rfl⟩⟩⟩
theorem padConfigs_nodup (N : Nat) : (padConfigs N).Nodup := by
  change List.Pairwise (fun a b => a ≠ b) _
  unfold padConfigs
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro g hg
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro r hr
      rw [List.pairwise_map]
      exact (allPairs_nodup _).imp (fun h he=>h (congrArg (fun z => z.2.2) he))
    · apply (allPairs_nodup _).imp
      intro r s hrs x hx y hy he
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
      exact hrs (congrArg (fun z => z.2.1) he)
  · apply (allPairs_nodup _).imp
    intro g h hgh x hx y hy he
    obtain ⟨r,hr,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨s,hs,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    exact hgh (congrArg Prod.fst he)
def encodePad (t:List Pair × List Pair × List Pair) : List Bool :=
  flattenBits t.1 ++ flattenBits t.2.1 ++ flattenBits t.2.2
theorem encodePad_length (N:Nat) (t:List Pair × List Pair × List Pair) (h:t∈padConfigs N) :
    (encodePad t).length=2*padNum N := by
  obtain ⟨hg,hr,hc⟩ := config_lengths N t h
  simp [encodePad,padNum,flattenBits_length,hg,hr,hc]; omega
theorem encodePad_count (t:List Pair × List Pair × List Pair) :
    (encodePad t).count true=configPos t := by
  simp [encodePad,configPos,List.count_append,flattenBits_count,Nat.add_assoc]
theorem encodePad_inj (N:Nat) (s t:List Pair × List Pair × List Pair)
    (hs:s∈padConfigs N) (ht:t∈padConfigs N) (h:encodePad s=encodePad t) : s=t := by
  obtain ⟨hg,hr,hc⟩ := config_lengths N s hs
  obtain ⟨hg',hr',hc'⟩ := config_lengths N t ht
  unfold encodePad at h
  obtain ⟨h12,h3⟩ := List.append_inj h (by simp [flattenBits_length,hg,hg',hr,hr'])
  obtain ⟨h1,h2⟩ := List.append_inj h12 (by simp [flattenBits_length,hg,hg'])
  exact Prod.ext (flattenBits_inj _ _ h1) (Prod.ext (flattenBits_inj _ _ h2) (flattenBits_inj _ _ h3))
theorem encodePad_surj (N:Nat) (b:List Bool) (hb:b.length=2*padNum N) :
    ∃ t∈padConfigs N,encodePad t=b := by
  let g := b.take (2*(gridIdx N).length)
  let rest := b.drop (2*(gridIdx N).length)
  let r := rest.take (2*U N)
  let c := rest.drop (2*U N)
  have hg : g.length=2*(gridIdx N).length := by simp [g,List.length_take,padNum] at *; omega
  have hrest : rest.length=2*(U N+U N) := by simp [rest,List.length_drop,padNum] at *; omega
  have hr : r.length=2*U N := by simp [r,List.length_take,hrest]
  have hc : c.length=2*U N := by simp [c,List.length_drop,hrest]; omega
  obtain ⟨gs,hgs,hegs⟩ := flattenBits_surj _ g hg
  obtain ⟨rs,hrs,hers⟩ := flattenBits_surj _ r hr
  obtain ⟨cs,hcs,hecs⟩ := flattenBits_surj _ c hc
  refine ⟨(gs,rs,cs),(padConfigs_mem N _).2 ⟨hgs,hrs,hcs⟩,?_⟩
  simp only [encodePad,hegs,hers,hecs,List.append_assoc]
  have hr' : r++c=rest := List.take_append_drop _ _
  rw [hr']
  exact List.take_append_drop _ _
#print axioms encodePad_inj
#print axioms encodePad_surj
#print axioms padConfigs_nodup
end PairPad

namespace PairPad
def posBit (e:Event) : Bool := e.w==1
def xyEvent (e:Event) : Int×Int := (e.x,e.y)
theorem expand_bits (e:Event) (t:Pair) :
    (expand e t).map posBit=pairBits t := by
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;> rfl
theorem expandAll_bits (l:List (Event×Pair)) :
    (expandAll l).map posBit=flattenBits (l.map Prod.snd) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (expand p.1 p.2++expandAll l).map posBit=pairBits p.2++flattenBits (l.map Prod.snd)
    rw [List.map_append,expand_bits,ih]
theorem zip_snd (idx:List Nat) (ts:List Pair) (f:Nat→Event) (h:idx.length=ts.length) :
    (List.zipWith (fun u t=>(f u,t)) idx ts).map Prod.snd=ts := by
  induction idx generalizing ts with
  | nil => cases ts <;> simp_all
  | cons a idx ih =>
    cases ts with
    | nil => simp at h
    | cons t ts => simp [List.zipWith_cons_cons,ih ts (by simpa using h)]
theorem zip_fst (idx:List Nat) (ts:List Pair) (f:Nat→Event) (h:idx.length=ts.length) :
    (List.zipWith (fun u t=>(f u,t)) idx ts).map Prod.fst=idx.map f := by
  induction idx generalizing ts with
  | nil => rfl
  | cons a idx ih =>
    cases ts with
    | nil => simp at h
    | cons t ts => simp [List.zipWith_cons_cons,ih ts (by simpa using h)]
theorem padPairs_proj (N:Nat) (t:List Pair × List Pair × List Pair) (ht:t∈padConfigs N) :
    let p := padPairs N (lookupPair (gridIdx N) t.1) (lookupPair (List.range (U N)) t.2.1)
      (lookupPair (List.range (U N)) t.2.2)
    p.map Prod.snd=t.1++t.2.1++t.2.2 ∧
    p.map Prod.fst=grid N (fun _=>0)++row N (fun _=>0)++col N (fun _=>0) := by
  intro p
  obtain ⟨hg,hr,hc⟩ := config_lengths N t ht
  have hG : (gridIdx N).Nodup := List.Sublist.nodup List.filter_sublist List.nodup_range
  have hR : (List.range (U N)).length=t.2.1.length := by simp [hr]
  have hC : (List.range (U N)).length=t.2.2.length := by simp [hc]
  have h1 := indexed_zip (gridIdx N) t.1 (fun u=>gridEvent N u 0) hG hg.symm
  have h2 := indexed_zip (List.range (U N)) t.2.1 (fun u=>⟨((2*u+1:Nat):Int),far N,0⟩) List.nodup_range hR
  have h3 := indexed_zip (List.range (U N)) t.2.2 (fun u=>⟨far N,((2*u+1:Nat):Int),0⟩) List.nodup_range hC
  have h1' : gridPairs N (lookupPair (gridIdx N) t.1) =
      List.zipWith (fun u t=>(gridEvent N u 0,t)) (gridIdx N) t.1 := h1
  have h2' : rowPairs N (lookupPair (List.range (U N)) t.2.1) =
      List.zipWith (fun u t=>(⟨((2*u+1:Nat):Int),far N,0⟩,t)) (List.range (U N)) t.2.1 := h2
  have h3' : colPairs N (lookupPair (List.range (U N)) t.2.2) =
      List.zipWith (fun u t=>(⟨far N,((2*u+1:Nat):Int),0⟩,t)) (List.range (U N)) t.2.2 := h3
  unfold p padPairs
  rw [h1',h2',h3']
  simp only [List.map_append,zip_snd _ _ _ hg.symm,zip_snd _ _ _ hR,zip_snd _ _ _ hC,
    zip_fst _ _ _ hg.symm,zip_fst _ _ _ hR,zip_fst _ _ _ hC]
  exact ⟨True.intro,rfl⟩
theorem expand_coord (e:Event) (t:Pair) :
    (expand e t).map xyEvent=[xyEvent e,xyEvent e] := rfl
theorem expandAll_coords (l:List (Event×Pair)) :
    (expandAll l).map xyEvent=(l.map Prod.fst).flatMap (fun e=>[xyEvent e,xyEvent e]) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change (expand p.1 p.2++expandAll l).map xyEvent = [xyEvent p.1,xyEvent p.1]++(l.map Prod.fst).flatMap _
    rw [List.map_append,expand_coord,ih]
theorem flatten_append (l r:List Pair) : flattenBits (l++r)=flattenBits l++flattenBits r := by simp [flattenBits,List.flatMap_append]
theorem actualPadded_bits (N:Nat) (P:List Event) (t:List Pair × List Pair × List Pair) (ht:t∈padConfigs N) :
    (actualPadded N P t).map posBit = P.map posBit++encodePad t := by
  unfold actualPadded
  rw [List.map_append,expandAll_bits,(padPairs_proj N t ht).1]
  simp only [encodePad,flatten_append,List.map_map,Function.comp_def,posBit,orig]
  rfl
theorem actualPadded_geometry (N:Nat) (P:List Event) (t:List Pair × List Pair × List Pair) (ht:t∈padConfigs N) :
    (actualPadded N P t).map xyEvent = (P.map (orig N)).map xyEvent ++
      (grid N (fun _=>0)++row N (fun _=>0)++col N (fun _=>0)).flatMap (fun e=>[xyEvent e,xyEvent e]) := by
  unfold actualPadded
  rw [List.map_append,expandAll_coords,(padPairs_proj N t ht).2]
#print axioms actualPadded_bits
#print axioms actualPadded_geometry
end PairPad
namespace ParityKS
def delta (S : Grid) (i j:Nat) : Int :=
    S (i+1) (j+1)-S i (j+1)-S (i+1) j+S i j
theorem sum_tel (f : Nat→Int) (n:Nat) :
    sumTo (fun j=>f (j+1)-f j) n=f n-f 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo,ih]; omega
theorem sum_sub (f g : Nat→Int) (n:Nat) :
    sumTo (fun j=>f j-g j) n=sumTo f n-sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo,sumTo,sumTo,ih]; omega
theorem delta_row (S:Grid) (i y:Nat) :
    sumTo (delta S i) y=S (i+1) y-S i y-(S (i+1) 0-S i 0) := by
  have h : delta S i = (fun j => (S (i+1) (j+1)-S i (j+1))-(S (i+1) j-S i j)) := by
    funext j
    unfold delta
    omega
  rw [h]
  exact sum_tel (fun j=>S (i+1) j-S i j) y
theorem prefix_delta (S:Grid) (x y:Nat) :
    prefGrid (delta S) x y = S x y-S 0 y-S x 0+S 0 0 := by
  induction x with
  | zero => simp [prefGrid,sumTo]; omega
  | succ x ih =>
    change prefGrid (delta S) x y + sumTo (delta S x) y = _
    rw [ih,delta_row]
    omega
theorem prefix_zero_x (A:Grid) (y:Nat) : prefGrid A 0 y=0 := rfl
theorem prefix_zero_y (A:Grid) (x:Nat) : prefGrid A x 0=0 := by
  induction x with
  | zero => rfl
  | succ x ih => change prefGrid A x 0 + 0 = 0; omega
theorem sum_add_point (f g:Nat→Int) (n:Nat) (h:∀i,f i=g i) : sumTo f n=sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo,ih,h]
theorem delta_prefix (A:Grid) (i j:Nat) : delta (prefGrid A) i j=A i j := by
  unfold delta prefGrid
  simp only [sumTo]
  omega
def asInt (P:Nat→Nat→Bool) : Grid := fun i j=>if P i j then 1 else 0
theorem delta_parity (P:Nat→Nat→Bool) (i j:Nat) :
    delta (asInt P) i j %2 = (if oddCell P i j then 1 else 0) := by
  unfold delta asInt oddCell
  cases P (i+1) (j+1) <;> cases P i (j+1) <;>
    cases P (i+1) j <;> cases P i j <;> decide
theorem signed_mod (P:Nat→Nat→Bool) (A:Grid) (h:signedCell P A) (i j:Nat) :
    A i j%2=delta (asInt P) i j%2 := by
  rw [delta_parity]
  have hh := h i j
  cases hc:oddCell P i j <;> simp [hc] at hh ⊢
  · omega
  · rcases hh with hh|hh <;> omega
theorem sum_mod_eq (f g:Nat→Int) (n:Nat) (h:∀j,f j%2=g j%2) :
    sumTo f n%2=sumTo g n%2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo,sumTo]
    have hh := h n
    omega
theorem prefix_mod_eq (P:Nat→Nat→Bool) (A:Grid) (h:signedCell P A)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false) (x y:Nat) :
    prefGrid A x y %2=asInt P x y := by
  have he : prefGrid A x y %2=prefGrid (delta (asInt P)) x y%2 := by
    apply sum_mod_eq
    intro i
    apply sum_mod_eq
    exact signed_mod P A h i
  rw [prefix_delta] at he
  simp [asInt,hx,hy] at he
  cases hp:P x y <;> simp [asInt,hp] at he ⊢ <;> exact he
def sign (i j:Nat) : Int := if (i+j)%2=0 then 1 else -1
theorem sign_sq (i j:Nat) : sign i j*sign i j=1 := by unfold sign; split <;> decide
theorem sign_x (i j:Nat) : sign (i+1) j= -sign i j := by
  unfold sign
  by_cases h:(i+j)%2=0 <;> have h' : (i+1+j)%2=0 ↔ ¬(i+j)%2=0 := by omega
  all_goals simp [h,h']
theorem sign_y (i j:Nat) : sign i (j+1)= -sign i j := by
  unfold sign
  by_cases h:(i+j)%2=0 <;> have h' : (i+(j+1))%2=0 ↔ ¬(i+j)%2=0 := by omega
  all_goals simp [h,h']
def flip (S:Grid) : Grid := fun i j=>sign i j*S i j
def corners (Z:Grid) (i j:Nat) : Int := Z i j+Z (i+1) j+Z i (j+1)+Z (i+1) (j+1)
theorem delta_flip (Z:Grid) (i j:Nat) : delta (flip Z) i j=sign i j*corners Z i j := by
  unfold delta flip corners
  rw [sign_x i (j+1),sign_y i j,sign_x i j]
  unfold sign
  split <;> simp <;> omega
theorem flip_flip (S:Grid) : flip (flip S)=S := by
  funext i j
  unfold flip
  rw [←Int.mul_assoc,sign_sq,Int.one_mul]
def spin (P:Nat→Nat→Bool) (Z:Grid) : Prop :=
    ∀i j, if P i j then Z i j=1∨Z i j= -1 else Z i j=0
def localOK (P:Nat→Nat→Bool) (Z:Grid) : Prop :=
    ∀i j, if oddCell P i j then corners Z i j=1∨corners Z i j= -1 else corners Z i j=0
theorem parity_sign (P:Nat→Nat→Bool) (A:Grid) (h:signedCell P A)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false) (hc:capOne (prefGrid A)) :
    spin P (flip (prefGrid A)) := by
  intro i j
  have hmod := prefix_mod_eq P A h hx hy i j
  have hcap := hc i j
  unfold flip
  cases hp:P i j <;> simp [hp,asInt] at hmod ⊢
  · have hz : prefGrid A i j=0 := by omega
    rw [hz,Int.mul_zero]
  · have hz : prefGrid A i j=1∨prefGrid A i j= -1 := by omega
    unfold sign
    split <;> rcases hz with hz|hz <;> simp [hz]
theorem flip_cell (P:Nat→Nat→Bool) (Z:Grid) :
    signedCell P (delta (flip Z)) ↔ localOK P Z := by
  constructor <;> intro h i j <;> have hh := h i j
  · rw [delta_flip] at hh
    unfold sign at hh
    by_cases hsg:(i+j)%2=0 <;> cases hp:oddCell P i j <;> simp [hp,hsg] at hh ⊢ <;> omega
  · rw [delta_flip]
    unfold sign
    by_cases hsg:(i+j)%2=0 <;> cases hp:oddCell P i j <;> simp [hp,hsg] at hh ⊢ <;> omega
#print axioms prefix_delta
#print axioms delta_prefix
#print axioms parity_sign
#print axioms flip_cell
theorem spins_from_labeling (P:Nat→Nat→Bool) (A:Grid)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false)
    (h:signedCell P A) (hc:capOne (prefGrid A)) :
    spin P (flip (prefGrid A)) ∧ localOK P (flip (prefGrid A)) ∧
    delta (flip (flip (prefGrid A)))=A := by
  have hd : delta (flip (flip (prefGrid A)))=A := by
    rw [flip_flip]
    funext i j
    exact delta_prefix A i j
  refine ⟨parity_sign P A h hx hy hc,?_,hd⟩
  apply (flip_cell P _).1
  rw [hd]
  exact h
theorem labels_from_spins (P:Nat→Nat→Bool) (Z:Grid)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false)
    (hs:spin P Z) (hl:localOK P Z) :
    signedCell P (delta (flip Z)) ∧ capOne (prefGrid (delta (flip Z))) ∧
    flip (prefGrid (delta (flip Z)))=Z := by
  have h0x : ∀i,flip Z i 0=0 := by
    intro i
    have h := hs i 0
    simp [hx i] at h
    simp [flip,h]
  have h0y : ∀j,flip Z 0 j=0 := by
    intro j
    have h := hs 0 j
    simp [hy j] at h
    simp [flip,h]
  have heq : prefGrid (delta (flip Z))=flip Z := by
    funext i j
    rw [prefix_delta,h0x,h0y,h0x]
    omega
  refine ⟨(flip_cell P Z).2 hl,?_,by rw [heq,flip_flip]⟩
  rw [heq]
  intro i j
  have h := hs i j
  cases hp:P i j <;> simp [hp] at h
  · simp [flip,h]
  · unfold flip sign
    split <;> rcases h with h|h <;> simp [h]
theorem parity_bijection (P:Nat→Nat→Bool)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false) :
    Function.LeftInverse
      (fun Z: {Z:Grid // spin P Z ∧ localOK P Z} =>
        (⟨delta (flip Z.1), (labels_from_spins P Z.1 hx hy Z.2.1 Z.2.2).1,
          (labels_from_spins P Z.1 hx hy Z.2.1 Z.2.2).2.1⟩ :
          {A:Grid // signedCell P A ∧ capOne (prefGrid A)}))
      (fun A:{A:Grid // signedCell P A ∧ capOne (prefGrid A)} =>
        (⟨flip (prefGrid A.1),(spins_from_labeling P A.1 hx hy A.2.1 A.2.2).1,
          (spins_from_labeling P A.1 hx hy A.2.1 A.2.2).2.1⟩ :
          {Z:Grid // spin P Z ∧ localOK P Z})) := by
  intro A
  apply Subtype.ext
  exact (spins_from_labeling P A.1 hx hy A.2.1 A.2.2).2.2
theorem zero_extreme_prefix (P:Nat→Nat→Bool) (A:Grid)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false)
    (h:signedCell P A) (hc:capOne (prefGrid A))
    (i j:Nat) (hz:P i j=false) : prefGrid A i j=0 := by
  have hmod := prefix_mod_eq P A h hx hy i j
  simp [asInt,hz] at hmod
  have hcap := hc i j
  omega
def quadVal (A:Grid) (X Y x y:Nat) (rx ry:Bool) : Int :=
    if rx then (if ry then prefGrid A X Y-prefGrid A x Y-prefGrid A X y+prefGrid A x y
      else prefGrid A X y-prefGrid A x y)
    else (if ry then prefGrid A x Y-prefGrid A x y else prefGrid A x y)
theorem quadrant_equiv (A:Grid) (X Y:Nat)
    (hx:∀i,prefGrid A i Y=0) (hy:∀j,prefGrid A X j=0)
    (x y:Nat) (rx ry:Bool) :
    quadVal A X Y x y rx ry=if rx==ry then prefGrid A x y else -prefGrid A x y := by
  cases rx <;> cases ry <;> simp [quadVal,hx,hy]
#print axioms spins_from_labeling
#print axioms labels_from_spins
#print axioms parity_bijection
#print axioms quadrant_equiv
def cellIDs (ps:List XY) (i j:Nat) : List Nat :=
  ((List.range ps.length).filter fun k=>
    let p:=ps[k]?.getD (0,0)
    (p.1==i || p.1==i+1) && (p.2==j || p.2==j+1))
def gadgetCells (ps:List XY) : List (List Nat) :=
  (((List.range 6).flatMap fun i=>(List.range 6).map fun j=>cellIDs ps i j).filter fun c=>c.length≥2)
def signBit (z i:Nat) : Int := if z.testBit i then 1 else -1
def checkCell (z:Nat) (c:List Nat) : Bool :=
  let v := (c.map (signBit z)).sum
  decide (-((c.length%2:Int))≤ v ∧ v≤(c.length%2:Int))
def signature (cells:List (List Nat)) (ports inner:Nat) : List Nat :=
  (List.range (2^ports)).map fun p=>
    ((List.range (2^inner)).filter fun q=>cells.all (checkCell (p+2^ports*q))).length
def gadgetF : List XY := [(1,3),(3,1),(3,5),(5,3),(2,2),(2,3),(2,4),(3,2),(3,3),(4,2)]
def fCells : List (List Nat) := [[0,4,5],[0,5,6],[1,4,7],[4,5,7,8],[5,6,8],[2,6],[1,7,9],[7,8,9],[3,9]]
theorem f_cell_exact : gadgetCells gadgetF=fCells := by decide
set_option maxHeartbeats 5000000 in
theorem f_signature_exact :
    signature (gadgetCells gadgetF) 4 6=[4,2,2,1,2,2,2,2,2,2,2,2,1,2,2,4] := by
  rw [f_cell_exact]
  decide
def gadgetEQ3 : List XY := [(1,3),(3,1),(3,5),(2,2),(2,4)]
def eqCells : List (List Nat) := [[0,3],[0,4],[1,3],[2,4]]
theorem eq_cell_exact : gadgetCells gadgetEQ3=eqCells := by decide
theorem eq_signature_exact :
    signature (gadgetCells gadgetEQ3) 3 2=[1,0,0,0,0,0,0,1] := by
  rw [eq_cell_exact]
  decide
def dotParity (a b:Nat) : Nat :=
    ((List.range 4).filter fun i=>a.testBit i && b.testBit i).length%2
def hadamard (f:List Nat) : List Int :=
    (List.range 16).map fun a=>((List.range 16).map fun b=>
      if dotParity a b=0 then (f[b]?.getD 0:Int) else -(f[b]?.getD 0:Int)).sum
def gSignature : List Int := [34,0,0,2,0,6,6,0,0,6,6,0,2,0,0,2]
theorem hadamard_exact : hadamard [4,2,2,1,2,2,2,2,2,2,2,2,1,2,2,4] = gSignature := by decide
theorem matchgate_failure :
    (gSignature[0]?.getD 0)*(gSignature[15]?.getD 0) ≠
    (gSignature[5]?.getD 0)*(gSignature[10]?.getD 0) -
    (gSignature[9]?.getD 0)*(gSignature[6]?.getD 0) +
    (gSignature[3]?.getD 0)*(gSignature[12]?.getD 0) := by decide
#print axioms f_signature_exact
#print axioms eq_signature_exact
#print axioms hadamard_exact
#print axioms matchgate_failure
def gadgetPar (ps:List XY) (i j:Nat) : Bool := ps.contains (i,j)
def gadgetSpin (ps:List XY) (z:Nat) (i j:Nat) : Int :=
    if ps.contains (i,j) then signBit z (ps.idxOf (i,j)) else 0
def checkGridCell (ps:List XY) (z i j:Nat) : Bool :=
    let u := corners (gadgetSpin ps z) i j
    if oddCell (gadgetPar ps) i j then (u==1 || u== -1) else u==0
def checkGrid (ps:List XY) (z:Nat) : Bool :=
    (List.range 6).all fun i=>(List.range 6).all fun j=>checkGridCell ps z i j
def gridSignature (ps:List XY) (ports inner:Nat) : List Nat :=
    (List.range (2^ports)).map fun p=>((List.range (2^inner)).filter fun q=>checkGrid ps (p+2^ports*q)).length
theorem grid_spin_valid (ps:List XY) (z:Nat) : spin (gadgetPar ps) (gadgetSpin ps z) := by
  intro i j
  unfold gadgetPar gadgetSpin
  cases hp:ps.contains (i,j) <;> simp [signBit]
theorem grid_outside (ps:List XY) (h:∀p∈ps,p.1<6∧p.2<6) (z i j:Nat) (hout:6≤i∨6≤j) :
    checkGridCell ps z i j=true := by
  have hz (u v:Nat) (huv:6≤u∨6≤v) : ps.contains (u,v)=false := by
    by_cases hh:(u,v)∈ps
    · have hh' := h (u,v) hh
      simp at hh'
      omega
    · simpa using hh
  have h1 := hz i j hout
  have h2 := hz (i+1) j (by omega)
  have h3 := hz i (j+1) (by omega)
  have h4 := hz (i+1) (j+1) (by omega)
  simp only [checkGridCell,oddCell,gadgetPar,gadgetSpin,corners,h1,h2,h3,h4]
  rfl
theorem grid_check_iff (ps:List XY) (h:∀p∈ps,p.1<6∧p.2<6) (z:Nat) :
    checkGrid ps z=true ↔ localOK (gadgetPar ps) (gadgetSpin ps z) := by
  have he (i j:Nat) :
      checkGridCell ps z i j=true ↔
      (if oddCell (gadgetPar ps) i j then corners (gadgetSpin ps z) i j=1∨corners (gadgetSpin ps z) i j= -1 else corners (gadgetSpin ps z) i j=0) := by
    unfold checkGridCell
    split <;> simp
  constructor
  · intro hc i j
    apply (he i j).mp
    by_cases hi:i<6
    · by_cases hj:j<6
      · exact List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
      · exact grid_outside ps h z i j (by omega)
    · exact grid_outside ps h z i j (by omega)
  · intro hc
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    exact (he i j).mpr (hc i j)
set_option maxHeartbeats 5000000 in
theorem f_grid_signature_exact :
    gridSignature gadgetF 4 6=[4,2,2,1,2,2,2,2,2,2,2,2,1,2,2,4] := by decide
theorem eq_grid_signature_exact :
    gridSignature gadgetEQ3 3 2=[1,0,0,0,0,0,0,1] := by decide
#print axioms grid_check_iff
#print axioms f_grid_signature_exact
#print axioms eq_grid_signature_exact
def labelToSpin (P:Nat→Nat→Bool) (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false)
    (A:{A:Grid // signedCell P A ∧ capOne (prefGrid A)}) :
    {Z:Grid // spin P Z ∧ localOK P Z} :=
  ⟨flip (prefGrid A.1),(spins_from_labeling P A.1 hx hy A.2.1 A.2.2).1,
    (spins_from_labeling P A.1 hx hy A.2.1 A.2.2).2.1⟩
def spinToLabel (P:Nat→Nat→Bool) (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false)
    (Z:{Z:Grid // spin P Z ∧ localOK P Z}) :
    {A:Grid // signedCell P A ∧ capOne (prefGrid A)} :=
  ⟨delta (flip Z.1),(labels_from_spins P Z.1 hx hy Z.2.1 Z.2.2).1,
    (labels_from_spins P Z.1 hx hy Z.2.1 Z.2.2).2.1⟩
theorem label_spin_inverse (P:Nat→Nat→Bool) (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false) :
    Function.LeftInverse (spinToLabel P hx hy) (labelToSpin P hx hy) ∧
    Function.RightInverse (spinToLabel P hx hy) (labelToSpin P hx hy) := by
  constructor
  · intro A
    apply Subtype.ext
    exact (spins_from_labeling P A.1 hx hy A.2.1 A.2.2).2.2
  · intro Z
    apply Subtype.ext
    exact (labels_from_spins P Z.1 hx hy Z.2.1 Z.2.2).2.2
theorem full_boundary (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (hx:∀i,P i 0=false) (hy:∀j,P 0 j=false)
    (hX:∀j,P X j=false) (hY:∀i,P i Y=false)
    (h:signedCell P A) (hc:capOne (prefGrid A)) :
    (∀i,prefGrid A i Y=0) ∧ (∀j,prefGrid A X j=0) ∧
    (∀x y rx ry,-1≤quadVal A X Y x y rx ry ∧ quadVal A X Y x y rx ry≤1) := by
  have hhx : ∀i,prefGrid A i Y=0 := fun i=>zero_extreme_prefix P A hx hy h hc i Y (hY i)
  have hhy : ∀j,prefGrid A X j=0 := fun j=>zero_extreme_prefix P A hx hy h hc X j (hX j)
  refine ⟨hhx,hhy,?_⟩
  intro x y rx ry
  rw [quadrant_equiv A X Y hhx hhy]
  have h := hc x y
  split <;> omega
#print axioms label_spin_inverse
#print axioms full_boundary
abbrev IXY := Int×Int
def kingAdj (a b:IXY) : Bool := decide ((a.1-b.1).natAbs≤1 ∧ (a.2-b.2).natAbs≤1 ∧ a≠b)
def wireCheck (p:List IXY) : Bool :=
    (List.range p.length).all fun i=>(List.range p.length).all fun j=>
      if i<j then
        kingAdj (p[i]?.getD (0,0)) (p[j]?.getD (0,0)) == decide (j=i+1)
      else true
def straightTemplate : List IXY := [(-1,0),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)]
def detourTemplate : List IXY := [(-1,0),(0,0),(1,1),(0,2),(1,3),(2,3),(3,2),(3,1),(4,0),(5,0)]
def turnTemplate : List IXY := [(-3,0),(-2,0),(-1,0),(0,1),(0,2),(0,3)]
theorem straight_wire : wireCheck straightTemplate=true := by decide
theorem detour_wire : wireCheck detourTemplate=true := by decide
theorem turn_wire : wireCheck turnTemplate=true := by decide
theorem parity_toggle : (straightTemplate.length-1)%2 ≠ (detourTemplate.length-1)%2 := by decide
#print axioms straight_wire
#print axioms detour_wire
#print axioms turn_wire
#print axioms parity_toggle
end ParityKS

namespace ParityKS
theorem cell_mem (X Y:Nat) (p:XY) : p∈allCells X Y ↔ p.1<X ∧ p.2<Y := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact ⟨List.mem_range.mp hi,List.mem_range.mp hj⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨p.1,List.mem_range.mpr hx,List.mem_map.mpr ⟨p.2,List.mem_range.mpr hy,rfl⟩⟩
theorem points_mem (P:Nat→Nat→Bool) (X Y:Nat) (p:XY) :
    p∈points P X Y ↔ p.1<X ∧ p.2<Y ∧ oddCell P p.1 p.2=true := by
  simp [points,cell_mem,and_assoc]
theorem allCells_nodup (X Y:Nat) : (allCells X Y).Nodup := by
  change List.Pairwise (fun a b=>a≠b) _
  unfold allCells
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro i hi
    rw [List.pairwise_map]
    exact List.nodup_range.imp (fun h e=>h (congrArg Prod.snd e))
  · apply List.nodup_range.imp
    intro i j h a ha b hb e
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hb
    exact h (congrArg Prod.fst e)
theorem points_nodup (P:Nat→Nat→Bool) (X Y:Nat) : (points P X Y).Nodup :=
  (allCells_nodup X Y).filter _
theorem odd_outside (P:Nat→Nat→Bool) (X Y:Nat) (h:outerZero P X Y) (i j:Nat)
    (ho:X≤i∨Y≤j) : oddCell P i j=false := by
  unfold oddCell
  rw [h i j (by omega),h (i+1) j (by omega),h i (j+1) (by omega),h (i+1) (j+1) (by omega)]
  decide
theorem off_points_zero (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y)
    (h:signedCell P A) (i j:Nat) (hn:(i,j)∉points P X Y) : A i j=0 := by
  by_cases hi:i<X
  · by_cases hj:j<Y
    · have ho : oddCell P i j=false := by
        cases hp:oddCell P i j
        · rfl
        · exact False.elim (hn ((points_mem _ _ _ _).mpr ⟨hi,hj,hp⟩))
      simpa [ho] using h i j
    · simpa [odd_outside P X Y hb i j (by omega)] using h i j
  · simpa [odd_outside P X Y hb i j (by omega)] using h i j
theorem sumTo_range (f:Nat→Int) (n:Nat) : sumTo f n=((List.range n).map f).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo,ih,List.range_succ,List.map_append,List.sum_append]; simp
theorem sum_flatMap (l:List α) (f:α→List Int) :
    (l.flatMap f).sum = (l.map fun a=>(f a).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons,List.sum_append,ih]
theorem prefGrid_sum (A:Grid) (X Y:Nat) :
    prefGrid A X Y = ((allCells X Y).map fun p=>A p.1 p.2).sum := by
  unfold prefGrid allCells
  rw [sumTo_range,List.map_flatMap,sum_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [sumTo_range,List.map_map]
  rfl
theorem filter_zero_sum (l:List α) (p:α→Bool) (f:α→Int)
    (h:∀ a∈l,p a=false→f a=0) :
    ((l.filter p).map f).sum=(l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun b hb=>h b (by simp [hb]))
    cases hp:p a
    · have ha:=h a (by simp) hp
      simp [hp,ha,ht]
    · simp [hp,ht]
theorem point_weight_sum (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (h:signedCell P A) : ((points P X Y).map fun p=>A p.1 p.2).sum=prefGrid A X Y := by
  rw [prefGrid_sum]
  unfold points
  apply filter_zero_sum
  intro a ha hp
  simpa [hp] using h a.1 a.2
def bitsFrom (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) : List Bool :=
    (points P X Y).map fun p=>A p.1 p.2==1
theorem signed_sum_count (l:List Int) (h:∀a∈l,a=1∨a= -1) :
    l.sum=2*((l.filter fun a=>a==1).length:Int)-(l.length:Int) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht:=ih (fun b hb=>h b (by simp [hb]))
    rcases h a (by simp) with rfl|rfl <;> simp at ht ⊢ <;> omega
theorem bits_count (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (h:signedCell P A) (hb:outerZero P X Y) (hc:capOne (prefGrid A)) :
    2*(bitsFrom P A X Y).count true=(points P X Y).length := by
  have hzero : prefGrid A X Y=0 :=
    zero_extreme_prefix P A (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp)) h hc X Y (hb X Y (by omega))
  have hs:=point_weight_sum P A X Y h
  have hsign : ∀a∈(points P X Y).map (fun p=>A p.1 p.2),a=1∨a= -1 := by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
    have hodd := ((points_mem P X Y p).mp hp).2.2
    simpa [hodd] using h p.1 p.2
  have hsum:=signed_sum_count _ hsign
  rw [List.filter_map,List.length_map,List.length_map] at hsum
  have hcount : (bitsFrom P A X Y).count true=((points P X Y).filter fun p=>A p.1 p.2==1).length := by
    unfold bitsFrom
    rw [List.count_eq_length_filter,List.filter_map,List.length_map]
    simp [Function.comp_def]
  simp only [Function.comp_def] at hsum
  rw [hcount]
  omega
#print axioms allCells_nodup
#print axioms prefGrid_sum
#print axioms bits_count
end ParityKS

namespace ParityKS
theorem mask_signed (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) (hb:outerZero P X Y) :
    signedCell P (maskGrid (points P X Y) b) := by
  intro i j
  by_cases h:(i,j)∈points P X Y
  · have ho:=((points_mem P X Y (i,j)).mp h).2.2
    simp [ho,maskGrid,h]
  · by_cases hi:i<X
    · by_cases hj:j<Y
      · have ho:oddCell P i j=false := by
          cases hq:oddCell P i j
          · rfl
          · exact False.elim (h ((points_mem P X Y _).mpr ⟨hi,hj,hq⟩))
        simp [ho,maskGrid,h]
      · simp [odd_outside P X Y hb i j (by omega),maskGrid,h]
    · simp [odd_outside P X Y hb i j (by omega),maskGrid,h]
theorem mask_lookup (ps:List XY) (A:Grid) (p:XY) (hp:p∈ps)
    (h:A p.1 p.2=1∨A p.1 p.2= -1) :
    maskGrid ps (ps.map fun q=>A q.1 q.2==1) p.1 p.2 = A p.1 p.2 := by
  obtain ⟨i,j⟩ := p
  have hlt := List.idxOf_lt_length_iff.mpr hp
  have hget := List.getElem_idxOf hlt
  unfold maskGrid
  rw [ite_eq_left hp]
  have he : ((ps.map fun q=>A q.1 q.2==1)[ps.idxOf (i,j)]?).getD false = (A i j==1) := by
    rw [List.getElem?_eq_getElem (by simpa using hlt),List.getElem_map, hget]
    rfl
  rw [he]
  rcases h with h|h <;> simp [h]
theorem mask_left_inverse (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) :
    maskGrid (points P X Y) (bitsFrom P A X Y)=A := by
  funext i j
  by_cases hp:(i,j)∈points P X Y
  · have hodd:=((points_mem P X Y _).mp hp).2.2
    exact mask_lookup (points P X Y) A (i,j) hp (by simpa [hodd] using h i j)
  · simp [maskGrid,hp,off_points_zero P A X Y hb h i j hp]
theorem idx_map_lookup (l:List XY) (b:List Bool) (hn:l.Nodup) (hl:l.length=b.length) :
    l.map (fun p=>(b[l.idxOf p]?).getD false)=b := by
  induction l generalizing b with
  | nil => cases b <;> simp_all
  | cons a l ih =>
    cases b with
    | nil => simp at hl
    | cons t b =>
      obtain ⟨ha,hn⟩ := List.nodup_cons.mp hn
      have hlen:l.length=b.length := by simpa using hl
      simp only [List.map_cons,List.idxOf_cons,beq_self_eq_true,ite_true,List.getElem?_cons_zero,Option.getD_some]
      congr 1
      calc
        _ = l.map (fun p=>(b[l.idxOf p]?).getD false) := by
          apply List.map_congr_left
          intro p hp
          have hne:a≠p:=by intro h; exact ha (h ▸ hp)
          simp [hne]
        _ = _ := ih b hn hlen
theorem mask_right_inverse (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool)
    (hl:b.length=(points P X Y).length) :
    bitsFrom P (maskGrid (points P X Y) b) X Y=b := by
  unfold bitsFrom
  calc
    _ = (points P X Y).map fun p=>(b[(points P X Y).idxOf p]?).getD false := by
      apply List.map_congr_left
      intro p hp
      unfold maskGrid
      rw [ite_eq_left (by simpa using hp)]
      split <;> simp_all
    _ = _ := idx_map_lookup _ b (points_nodup P X Y) hl.symm
#print axioms mask_signed
#print axioms mask_left_inverse
#print axioms mask_right_inverse
end ParityKS

namespace ParityKS
def dummyParity (X Y:Nat) (i j:Nat) : Bool := i==X+2 && j==Y+2
def appendDummyP (P:Nat→Nat→Bool) (X Y:Nat) (i j:Nat) : Bool := P i j || dummyParity X Y i j
def dummyS (X Y:Nat) (i j:Nat) : Int :=
    if i=X+2 then (if j≤Y+1 then 0 else if j=Y+2 then 1 else 2) else 0
def dummyA (X Y:Nat) : Grid := delta (dummyS X Y)
theorem dummy_pref_exact (X Y i j:Nat) : prefGrid (dummyA X Y) i j=dummyS X Y i j := by
  unfold dummyA
  rw [prefix_delta]
  have h1 : dummyS X Y 0 j=0 := by simp [dummyS]
  have h2 : dummyS X Y i 0=0 := by simp [dummyS]
  have h3 : dummyS X Y 0 0=0 := by simp [dummyS]
  rw [h1,h2,h3]
  omega
theorem dummy_cell (X Y i j:Nat) :
    dummyA X Y i j = if (i=X+1∨i=X+2) ∧ (j=Y+1∨j=Y+2) then (if i=X+1 then 1 else -1) else 0 := by
  have hx : i+1=X+2 ↔ i=X+1 := by omega
  have hy : j+1=Y+2 ↔ j=Y+1 := by omega
  let r : Nat→Int := fun j=>if j≤Y+1 then 0 else if j=Y+2 then 1 else 2
  have hr : r (j+1)-r j=if j=Y+1∨j=Y+2 then 1 else 0 := by
    unfold r
    by_cases hj:j=Y+1 <;> by_cases hj2:j=Y+2 <;>
      by_cases hj3:j≤Y+1 <;> by_cases hj4:j+1≤Y+1 <;>
      simp [hj,hj2,hj3,hj4] <;> omega
  change (if i+1=X+2 then r (j+1) else 0) - (if i=X+2 then r (j+1) else 0) -
    (if i+1=X+2 then r j else 0) + (if i=X+2 then r j else 0)=_
  simp only [hx]
  by_cases hi:i=X+1 <;> by_cases hi2:i=X+2 <;> simp [hi,hi2] at * <;> omega
theorem dummy_odd (X Y i j:Nat) :
    oddCell (dummyParity X Y) i j=true ↔ (i=X+1∨i=X+2) ∧ (j=Y+1∨j=Y+2) := by
  have hp (a b:Nat) : dummyS X Y a b%2=asInt (dummyParity X Y) a b := by
    unfold dummyS asInt dummyParity
    by_cases ha:a=X+2 <;> by_cases hb:b≤Y+1 <;> by_cases hc:b=Y+2 <;>
      simp_all <;> omega
  have h1:=hp (i+1) (j+1)
  have h2:=hp i (j+1)
  have h3:=hp (i+1) j
  have h4:=hp i j
  have hd : dummyA X Y i j %2 = delta (asInt (dummyParity X Y)) i j %2 := by
    unfold dummyA delta
    have b1 : 0≤asInt (dummyParity X Y) (i+1) (j+1) ∧ asInt (dummyParity X Y) (i+1) (j+1)<2 := by unfold asInt; split <;> omega
    have b2 : 0≤asInt (dummyParity X Y) i (j+1) ∧ asInt (dummyParity X Y) i (j+1)<2 := by unfold asInt; split <;> omega
    have b3 : 0≤asInt (dummyParity X Y) (i+1) j ∧ asInt (dummyParity X Y) (i+1) j<2 := by unfold asInt; split <;> omega
    have b4 : 0≤asInt (dummyParity X Y) i j ∧ asInt (dummyParity X Y) i j<2 := by unfold asInt; split <;> omega
    omega
  rw [delta_parity,dummy_cell] at hd
  by_cases h:(i=X+1∨i=X+2) ∧ (j=Y+1∨j=Y+2) <;>
    cases ho:oddCell (dummyParity X Y) i j <;>
    by_cases hi:i=X+1 <;> simp_all <;> omega
theorem dummy_sign (X Y:Nat) : signedCell (dummyParity X Y) (dummyA X Y) := by
  intro i j
  have h:=dummy_odd X Y i j
  rw [dummy_cell]
  by_cases hp:(i=X+1∨i=X+2) ∧ (j=Y+1∨j=Y+2)
  · have hh:=h.mpr hp
    simp [hh,hp]
    exact Classical.em _
  · have hn:oddCell (dummyParity X Y) i j=false:=by cases hh:oddCell (dummyParity X Y) i j <;> simp_all
    simp [hp,hn]
theorem dummy_quad_bound (X Y x y:Nat) (L B:Bool) :
    -2≤quadVal (dummyA X Y) (X+3) (Y+3) x y L B ∧
    quadVal (dummyA X Y) (X+3) (Y+3) x y L B≤2 := by
  unfold quadVal
  simp only [dummy_pref_exact,dummyS]
  have h : X+3 ≠ X+2:=by omega
  have h2 : ¬Y+3≤Y+1:=by omega
  have h3 : Y+3≠Y+2:=by omega
  simp [h2]
  cases L <;> cases B <;> by_cases hx:x=X+2 <;> by_cases hy:y≤Y+1 <;>
    by_cases hy2:y=Y+2 <;> simp [hx,hy,hy2] <;> omega
theorem dummy_attains (X Y:Nat) :
    quadVal (dummyA X Y) (X+3) (Y+3) (X+2) (Y+3) false false=2 := by
  simp [quadVal,dummy_pref_exact,dummyS]
#print axioms dummy_cell
#print axioms dummy_sign
#print axioms dummy_quad_bound
#print axioms dummy_attains
end ParityKS

namespace ParityKS
def addGrid (A B:Grid) : Grid := fun i j=>A i j+B i j
theorem sumTo_add (f g:Nat→Int) (n:Nat) :
    sumTo (fun j=>f j+g j) n=sumTo f n+sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo,sumTo,sumTo,ih]; omega
theorem prefGrid_add (A B:Grid) (x y:Nat) :
    prefGrid (addGrid A B) x y=prefGrid A x y+prefGrid B x y := by
  unfold prefGrid addGrid
  have h : (fun i=>sumTo (fun j=>A i j+B i j) y)=(fun i=>sumTo (A i) y+sumTo (B i) y) :=
    funext fun i=>sumTo_add (A i) (B i) y
  rw [h,sumTo_add]
theorem quad_add (A B:Grid) (X Y x y:Nat) (rx ry:Bool) :
    quadVal (addGrid A B) X Y x y rx ry=quadVal A X Y x y rx ry+quadVal B X Y x y rx ry := by
  cases rx <;> cases ry <;> simp [quadVal,prefGrid_add] <;> omega
theorem combined_observed (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) (hc:capOne (prefGrid A)) :
    (∀x y rx ry,-2≤quadVal (addGrid A (dummyA X Y)) (X+3) (Y+3) x y rx ry ∧
      quadVal (addGrid A (dummyA X Y)) (X+3) (Y+3) x y rx ry≤2) ∧
    quadVal (addGrid A (dummyA X Y)) (X+3) (Y+3) (X+2) (Y+3) false false=2 := by
  have hzero (i j:Nat) (ho:X≤i∨Y≤j) : prefGrid A i j=0 :=
    zero_extreme_prefix P A (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp)) h hc i j (hb i j (by omega))
  have ha (x y:Nat) (rx ry:Bool) :
      quadVal A (X+3) (Y+3) x y rx ry=if rx==ry then prefGrid A x y else -prefGrid A x y :=
    quadrant_equiv A (X+3) (Y+3) (fun i=>hzero i (Y+3) (by omega))
      (fun j=>hzero (X+3) j (by omega)) x y rx ry
  constructor
  · intro x y rx ry
    rw [quad_add,ha]
    have hd := dummy_quad_bound X Y x y rx ry
    by_cases ho:X≤x∨Y≤y
    · rw [hzero x y ho]
      simpa using hd
    · have hx:x<X := by omega
      have hy:y<Y := by omega
      have hds : quadVal (dummyA X Y) (X+3) (Y+3) x y rx ry=0 := by
        cases rx <;> cases ry <;> simp [quadVal,dummy_pref_exact,dummyS,show x≠X+2 by omega]
      rw [hds]
      have hh:=hc x y
      split <;> omega
  · rw [quad_add,ha,dummy_attains,hzero (X+2) (Y+3) (by omega)]
    rfl
#print axioms combined_observed
end ParityKS

namespace ParityKS
theorem spin_false {P:Nat→Nat→Bool} {Z:Grid} (hs:spin P Z) (i j:Nat) (h:P i j=false) : Z i j=0 := by
  simpa [h] using hs i j
def onlyDummy (X Y:Nat) (v:Int) : Grid := fun i j=>if dummyParity X Y i j then v else 0
theorem dummy_local (X Y:Nat) (v:Int) (hv:v=1∨v= -1) :
    spin (dummyParity X Y) (onlyDummy X Y v) ∧ localOK (dummyParity X Y) (onlyDummy X Y v) := by
  constructor
  · intro i j
    cases h:dummyParity X Y i j <;> simp [onlyDummy,h,hv]
  · intro i j
    have h₁ : ¬(dummyParity X Y i j=true ∧ dummyParity X Y (i+1) j=true) := by simp [dummyParity]; omega
    have h₂ : ¬(dummyParity X Y i j=true ∧ dummyParity X Y i (j+1)=true) := by simp [dummyParity]; omega
    have h₃ : ¬(dummyParity X Y i j=true ∧ dummyParity X Y (i+1) (j+1)=true) := by simp [dummyParity]; omega
    have h₄ : ¬(dummyParity X Y (i+1) j=true ∧ dummyParity X Y i (j+1)=true) := by simp [dummyParity]; omega
    have h₅ : ¬(dummyParity X Y (i+1) j=true ∧ dummyParity X Y (i+1) (j+1)=true) := by simp [dummyParity]; omega
    have h₆ : ¬(dummyParity X Y i (j+1)=true ∧ dummyParity X Y (i+1) (j+1)=true) := by simp [dummyParity]; omega
    unfold oddCell corners onlyDummy
    cases h1:dummyParity X Y i j <;> cases h2:dummyParity X Y (i+1) j <;>
      cases h3:dummyParity X Y i (j+1) <;> cases h4:dummyParity X Y (i+1) (j+1) <;>
      simp_all
theorem dummy_false_left (X Y i j:Nat) (h:i≤X) : dummyParity X Y i j=false := by
  have hn:i≠X+2:=by omega
  simp [dummyParity,hn]
theorem original_false_right (P:Nat→Nat→Bool) (X Y i j:Nat) (hb:outerZero P X Y) (h:X≤i) : P i j=false :=
  hb i j (by omega)
theorem appendDummy_outer (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) :
    outerZero (appendDummyP P X Y) (X+3) (Y+3) := by
  intro i j h
  have hp:P i j=false:=hb i j (by omega)
  have hd:dummyParity X Y i j=false:=by
    unfold dummyParity
    rcases h with h|h|h|h
    · simp [h]
    · simp [h]
    · simp [show i≠X+2 by omega]
    · simp [show j≠Y+2 by omega]
  simp [appendDummyP,hp,hd]
theorem appendDummy_odd (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (i j:Nat) :
    oddCell (appendDummyP P X Y) i j = if i<X then oddCell P i j else oddCell (dummyParity X Y) i j := by
  by_cases hi:i<X
  · simp [appendDummyP,oddCell,hi,dummy_false_left X Y i j (by omega),
      dummy_false_left X Y (i+1) j (by omega),dummy_false_left X Y i (j+1) (by omega),
      dummy_false_left X Y (i+1) (j+1) (by omega)]
  · simp [appendDummyP,oddCell,hi,hb i j (by omega),hb (i+1) j (by omega),hb i (j+1) (by omega),hb (i+1) (j+1) (by omega)]
theorem spin_combine (P:Nat→Nat→Bool) (X Y:Nat) (Z:Grid) (v:Int) (hb:outerZero P X Y)
    (hs:spin P Z) (hl:localOK P Z) (hv:v=1∨v= -1) :
    spin (appendDummyP P X Y) (addGrid Z (onlyDummy X Y v)) ∧
    localOK (appendDummyP P X Y) (addGrid Z (onlyDummy X Y v)) := by
  have hd:=dummy_local X Y v hv
  constructor
  · intro i j
    by_cases hi:i<X
    · have he:=dummy_false_left X Y i j (by omega)
      simpa [appendDummyP,addGrid,onlyDummy,he] using hs i j
    · have hp:=hb i j (by omega)
      simpa [appendDummyP,addGrid,spin_false hs i j hp,hp] using hd.1 i j
  · intro i j
    rw [appendDummy_odd P X Y hb]
    by_cases hi:i<X
    · simpa [hi,corners,addGrid,onlyDummy,dummy_false_left X Y i j (by omega),
        dummy_false_left X Y (i+1) j (by omega),dummy_false_left X Y i (j+1) (by omega),
        dummy_false_left X Y (i+1) (j+1) (by omega)] using hl i j
    · simpa [hi,corners,addGrid,spin_false hs i j (hb i j (by omega)),spin_false hs (i+1) j (hb (i+1) j (by omega)),
        spin_false hs i (j+1) (hb i (j+1) (by omega)),spin_false hs (i+1) (j+1) (hb (i+1) (j+1) (by omega))] using hd.2 i j
#print axioms spin_combine
end ParityKS

namespace ParityKS
def takeMain (X:Nat) (W:Grid) : Grid := fun i j=>if i<X then W i j else 0
theorem takeMain_left (P:Nat→Nat→Bool) (X Y:Nat) (W:Grid) (hb:outerZero P X Y)
    (hs:spin (appendDummyP P X Y) W) (i j:Nat) (h:i≤X) : takeMain X W i j=W i j := by
  by_cases hi:i<X
  · simp [takeMain,hi]
  · have hp:P i j=false:=hb i j (by omega)
    have hd:=dummy_false_left X Y i j h
    have he:appendDummyP P X Y i j=false:=by simp [appendDummyP,hp,hd]
    simp [takeMain,hi,spin_false hs i j he]
theorem spin_decompose (P:Nat→Nat→Bool) (X Y:Nat) (W:Grid) (hb:outerZero P X Y)
    (hs:spin (appendDummyP P X Y) W) (hl:localOK (appendDummyP P X Y) W) :
    spin P (takeMain X W) ∧ localOK P (takeMain X W) ∧
    (W (X+2) (Y+2)=1∨W (X+2) (Y+2)= -1) ∧
    addGrid (takeMain X W) (onlyDummy X Y (W (X+2) (Y+2)))=W := by
  have hv: W (X+2) (Y+2)=1∨W (X+2) (Y+2)= -1 := by
    simpa [appendDummyP,dummyParity] using hs (X+2) (Y+2)
  refine ⟨?_,?_,hv,?_⟩
  · intro i j
    by_cases hi:i<X
    · simpa [appendDummyP,takeMain,hi,dummy_false_left X Y i j (by omega)] using hs i j
    · simp [takeMain,hi,hb i j (by omega)]
  · intro i j
    by_cases hi:i<X
    · have hm:=hl i j
      rw [appendDummy_odd P X Y hb] at hm
      simpa [hi,corners,takeMain_left P X Y W hb hs i j (by omega),takeMain_left P X Y W hb hs (i+1) j (by omega),
        takeMain_left P X Y W hb hs i (j+1) (by omega),takeMain_left P X Y W hb hs (i+1) (j+1) (by omega)] using hm
    · have hi2:¬i+1<X:=by omega
      simp [odd_outside P X Y hb i j (by omega),corners,takeMain,hi,hi2]
  · funext i j
    by_cases hi:i<X
    · simp [addGrid,takeMain,hi,onlyDummy,dummy_false_left X Y i j (by omega)]
    · have hp:=hb i j (by omega)
      cases h:dummyParity X Y i j
      · have he:appendDummyP P X Y i j=false:=by simp [appendDummyP,hp,h]
        simp [addGrid,takeMain,hi,onlyDummy,h,spin_false hs i j he]
      · have hh:i=X+2 ∧ j=Y+2:=by simpa [dummyParity] using h
        rcases hh with ⟨rfl,rfl⟩
        simp [addGrid,takeMain,hi,onlyDummy,dummyParity]
theorem spin_combine_restrict (P:Nat→Nat→Bool) (X Y:Nat) (Z:Grid) (v:Int) (hb:outerZero P X Y)
    (hs:spin P Z) :
    takeMain X (addGrid Z (onlyDummy X Y v))=Z ∧ addGrid Z (onlyDummy X Y v) (X+2) (Y+2)=v := by
  constructor
  · funext i j
    by_cases hi:i<X
    · simp [takeMain,hi,addGrid,onlyDummy,dummy_false_left X Y i j (by omega)]
    · simp [takeMain,hi,spin_false hs i j (hb i j (by omega))]
  · simp [addGrid,onlyDummy,dummyParity,spin_false hs (X+2) (Y+2) (hb (X+2) (Y+2) (by omega))]
#print axioms spin_decompose
#print axioms spin_combine_restrict
end ParityKS

namespace ParityKS
theorem combined_signed (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) :
    signedCell (appendDummyP P X Y) (addGrid A (dummyA X Y)) := by
  intro i j
  rw [appendDummy_odd P X Y hb]
  by_cases hi:i<X
  · have hd:dummyA X Y i j=0:=by rw [dummy_cell]; simp [show i≠X+1 by omega,show i≠X+2 by omega]
    simpa [hi,addGrid,hd] using h i j
  · have ha:A i j=0:=by simpa [odd_outside P X Y hb i j (by omega)] using h i j
    simpa [hi,addGrid,ha] using dummy_sign X Y i j
theorem combined_total (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) (hc:capOne (prefGrid A)) :
    prefGrid (addGrid A (dummyA X Y)) (X+3) (Y+3)=0 := by
  rw [prefGrid_add,dummy_pref_exact]
  have hzero := zero_extreme_prefix P A (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp)) h hc (X+3) (Y+3) (hb (X+3) (Y+3) (by omega))
  simp [hzero,dummyS]
abbrev SpinSol (P:Nat→Nat→Bool) := {Z:Grid // spin P Z ∧ localOK P Z}
def dummyCombine (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y)
    (p:SpinSol P × Bool) : SpinSol (appendDummyP P X Y) :=
  ⟨addGrid p.1.1 (onlyDummy X Y (if p.2 then 1 else -1)),
    spin_combine P X Y p.1.1 _ hb p.1.2.1 p.1.2.2 (by cases p.2 <;> simp)⟩
def dummyRecover (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y)
    (W:SpinSol (appendDummyP P X Y)) : SpinSol P × Bool :=
  (⟨takeMain X W.1,(spin_decompose P X Y W.1 hb W.2.1 W.2.2).1,
      (spin_decompose P X Y W.1 hb W.2.1 W.2.2).2.1⟩,W.1 (X+2) (Y+2)==1)
theorem dummy_left_inverse (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) :
    Function.LeftInverse (dummyRecover P X Y hb) (dummyCombine P X Y hb) := by
  intro p
  obtain ⟨Z,b⟩:=p
  have h:=spin_combine_restrict P X Y Z.1 (if b then 1 else -1) hb Z.2.1
  apply Prod.ext
  · apply Subtype.ext
    exact h.1
  · change (addGrid Z.1 (onlyDummy X Y (if b then 1 else -1)) (X+2) (Y+2)==1)=b
    rw [h.2]
    cases b <;> decide
theorem dummy_right_inverse (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) :
    Function.RightInverse (dummyRecover P X Y hb) (dummyCombine P X Y hb) := by
  intro W
  have h:=spin_decompose P X Y W.1 hb W.2.1 W.2.2
  apply Subtype.ext
  change addGrid (takeMain X W.1) (onlyDummy X Y (if W.1 (X+2) (Y+2)==1 then 1 else -1))=W.1
  rcases h.2.2.1 with hv|hv <;> simpa [hv] using h.2.2.2
#print axioms combined_signed
#print axioms combined_total
#print axioms dummy_left_inverse
#print axioms dummy_right_inverse
end ParityKS

namespace ParityKS
theorem allStates_mem (n : Nat) (bs : List Bool) :
    bs ∈ allStates n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero => simp [allStates]
  | succ n ih =>
    cases bs with
    | nil => simp [allStates]
    | cons b bs =>
      cases b <;> simp [allStates,List.mem_append,List.mem_map,ih]
theorem allStates_nodup (n : Nat) : (allStates n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [allStates,List.nodup_append]
    refine ⟨?_,?_,?_⟩
    · change List.Pairwise (fun a b => a ≠ b) (List.map (List.cons false) (allStates n))
      rw [List.pairwise_map]
      exact ih.imp (fun h eq => h (List.cons.inj eq).2)
    · change List.Pairwise (fun a b => a ≠ b) (List.map (List.cons true) (allStates n))
      rw [List.pairwise_map]
      exact ih.imp (fun h eq => h (List.cons.inj eq).2)
    · intro a ha b hb
      obtain ⟨a',_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨b',_,rfl⟩ := List.mem_map.mp hb
      simp

theorem fixedLabels_mem (n k : Nat) (bs : List Bool) :
    bs ∈ fixedLabels n k ↔ bs.length = n ∧ bs.count true = k := by
  simp [fixedLabels,allStates_mem]
theorem fixedLabels_nodup (n k : Nat) : (fixedLabels n k).Nodup :=
  (allStates_nodup n).filter _
theorem fixedLabels_count (n k : Nat) :
    (fixedLabels n k).length = pascalChoose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [fixedLabels,allStates,pascalChoose]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [fixedLabels,allStates,List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def,List.count_cons]
      simp [pascalChoose,← ih 0,fixedLabels]
    | succ k =>
      simp only [fixedLabels,allStates,List.filter_append,List.length_append,List.filter_map,List.length_map,Function.comp_def,List.count_cons]
      simp [pascalChoose,← ih (k+1),← ih k,fixedLabels]
#print axioms fixedLabels_count




theorem goodMasks_mem (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) :
    b∈goodMasks P X Y ↔ b.length=(points P X Y).length ∧ capOne (prefGrid (maskGrid (points P X Y) b)) := by
  classical
  simp [goodMasks,allStates_mem]
theorem goodMasks_nodup (P:Nat→Nat→Bool) (X Y:Nat) : (goodMasks P X Y).Nodup := by
  classical
  unfold goodMasks
  exact (allStates_nodup _).filter _
theorem goodMasks_balanced (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks P X Y) : 2*b.count true=(points P X Y).length := by
  obtain ⟨hlen,hcap⟩:=(goodMasks_mem P X Y b).mp hm
  have h:=bits_count P (maskGrid (points P X Y) b) X Y (mask_signed P X Y b hb) hb hcap
  rwa [mask_right_inverse P X Y b hlen] at h
def spinOfMask (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks P X Y) : SpinSol P :=
  let A:=maskGrid (points P X Y) b
  let h:=spins_from_labeling P A (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp))
     (mask_signed P X Y b hb) ((goodMasks_mem P X Y b).mp hm).2
  ⟨flip (prefGrid A),h.1,h.2.1⟩
def maskOfSpin (P:Nat→Nat→Bool) (X Y:Nat) (Z:SpinSol P) : List Bool :=
  bitsFrom P (delta (flip Z.1)) X Y
theorem maskOfSpin_mem (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (Z:SpinSol P) :
    maskOfSpin P X Y Z∈goodMasks P X Y := by
  have h:=labels_from_spins P Z.1 (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp)) Z.2.1 Z.2.2
  apply (goodMasks_mem P X Y _).mpr
  refine ⟨by simp [maskOfSpin,bitsFrom],?_⟩
  unfold maskOfSpin
  rw [mask_left_inverse P _ X Y hb h.1]
  exact h.2.1
theorem mask_spin_left (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks P X Y) : maskOfSpin P X Y (spinOfMask P X Y hb b hm)=b := by
  unfold maskOfSpin spinOfMask
  simp only [flip_flip]
  have hd : delta (prefGrid (maskGrid (points P X Y) b))=maskGrid (points P X Y) b := by
    funext i j
    exact delta_prefix _ i j
  rw [hd,mask_right_inverse P X Y b ((goodMasks_mem P X Y b).mp hm).1]
theorem mask_spin_right (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (Z:SpinSol P) :
    spinOfMask P X Y hb (maskOfSpin P X Y Z) (maskOfSpin_mem P X Y hb Z)=Z := by
  apply Subtype.ext
  have h:=labels_from_spins P Z.1 (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp)) Z.2.1 Z.2.2
  change flip (prefGrid (maskGrid (points P X Y) (bitsFrom P (delta (flip Z.1)) X Y)))=Z.1
  rw [mask_left_inverse P _ X Y hb h.1]
  exact h.2.2
#print axioms goodMasks_balanced
#print axioms mask_spin_left
#print axioms mask_spin_right
end ParityKS

namespace ParityKS
def combineMasks (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) (t:Bool) : List Bool :=
  bitsFrom (appendDummyP P X Y)
    (delta (flip (addGrid (flip (prefGrid (maskGrid (points P X Y) b))) (onlyDummy X Y (if t then 1 else -1))))) (X+3) (Y+3)
def recoverMasks (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) : List Bool × Bool :=
  let Z:=flip (prefGrid (maskGrid (points (appendDummyP P X Y) (X+3) (Y+3)) b))
  (bitsFrom P (delta (flip (takeMain X Z))) X Y,Z (X+2) (Y+2)==1)
theorem combineMasks_good (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks P X Y) (t:Bool) :
    combineMasks P X Y b t∈goodMasks (appendDummyP P X Y) (X+3) (Y+3) :=
  maskOfSpin_mem _ _ _ (appendDummy_outer P X Y hb) (dummyCombine P X Y hb (spinOfMask P X Y hb b hm,t))
theorem recoverMasks_good (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks (appendDummyP P X Y) (X+3) (Y+3)) :
    (recoverMasks P X Y b).1∈goodMasks P X Y :=
  maskOfSpin_mem P X Y hb (dummyRecover P X Y hb (spinOfMask _ _ _ (appendDummy_outer P X Y hb) b hm)).1
theorem combineMasks_inverse (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks P X Y) (t:Bool) : recoverMasks P X Y (combineMasks P X Y b t)=(b,t) := by
  let Z:=spinOfMask P X Y hb b hm
  let W:=dummyCombine P X Y hb (Z,t)
  let hp:=appendDummy_outer P X Y hb
  have he:combineMasks P X Y b t=maskOfSpin _ _ _ W:=rfl
  have hr:recoverMasks P X Y (combineMasks P X Y b t)=
      (maskOfSpin P X Y (dummyRecover P X Y hb (spinOfMask _ _ _ hp (maskOfSpin _ _ _ W) (maskOfSpin_mem _ _ _ hp W))).1,
      (dummyRecover P X Y hb (spinOfMask _ _ _ hp (maskOfSpin _ _ _ W) (maskOfSpin_mem _ _ _ hp W))).2):=rfl
  rw [hr,mask_spin_right,show dummyRecover P X Y hb W=(Z,t) from dummy_left_inverse P X Y hb (Z,t)]
  exact Prod.ext (mask_spin_left P X Y hb b hm) rfl
theorem recoverMasks_inverse (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) (b:List Bool)
    (hm:b∈goodMasks (appendDummyP P X Y) (X+3) (Y+3)) :
    combineMasks P X Y (recoverMasks P X Y b).1 (recoverMasks P X Y b).2=b := by
  let hp:=appendDummy_outer P X Y hb
  let W:=spinOfMask _ _ _ hp b hm
  let p:=dummyRecover P X Y hb W
  have hr:recoverMasks P X Y b=(maskOfSpin P X Y p.1,p.2):=rfl
  have he:combineMasks P X Y (recoverMasks P X Y b).1 (recoverMasks P X Y b).2=
    maskOfSpin _ _ _ (dummyCombine P X Y hb (spinOfMask P X Y hb (maskOfSpin P X Y p.1) (maskOfSpin_mem P X Y hb p.1),p.2)):=rfl
  rw [he,mask_spin_right,show dummyCombine P X Y hb p=W from dummy_right_inverse P X Y hb W]
  exact mask_spin_left _ _ _ hp b hm
def twiceList (l:List α) : List (α×Bool) := (l.map fun a=>(a,false))++(l.map fun a=>(a,true))
theorem twice_mem (l:List α) (p:α×Bool) : p∈twiceList l ↔ p.1∈l := by
  obtain ⟨a,t⟩:=p
  cases t <;> simp [twiceList]
theorem twice_nodup (l:List α) (hn:l.Nodup) : (twiceList l).Nodup := by
  unfold twiceList
  rw [List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    exact hn.imp (fun h he=>h (congrArg Prod.fst he))
  · change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    exact hn.imp (fun h he=>h (congrArg Prod.fst he))
  · intro a ha b hb
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp ha
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hb
    simp
theorem twice_length (l:List α) : (twiceList l).length=2*l.length := by
  simp [twiceList]; omega
theorem dummy_good_count (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) :
    (goodMasks (appendDummyP P X Y) (X+3) (Y+3)).length=2*(goodMasks P X Y).length := by
  let orig:=goodMasks P X Y
  let new:=goodMasks (appendDummyP P X Y) (X+3) (Y+3)
  let pairs:=twiceList orig
  let f:=fun p:List Bool×Bool=>combineMasks P X Y p.1 p.2
  have hn:(pairs.map f).Nodup := by
    change List.Pairwise (fun a b=>a≠b) (pairs.map f)
    rw [List.pairwise_map]
    apply (twice_nodup orig (goodMasks_nodup P X Y)).imp_of_mem
    intro a b ha hb' hneq he
    apply hneq
    have h:=congrArg (recoverMasks P X Y) he
    change recoverMasks P X Y (combineMasks P X Y a.1 a.2)=recoverMasks P X Y (combineMasks P X Y b.1 b.2) at h
    rw [combineMasks_inverse P X Y hb a.1 ((twice_mem orig a).mp ha) a.2,
        combineMasks_inverse P X Y hb b.1 ((twice_mem orig b).mp hb') b.2] at h
    exact h
  have hm (b:List Bool) : b∈pairs.map f ↔ b∈new := by
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp h
      exact combineMasks_good P X Y hb p.1 ((twice_mem orig p).mp hp) p.2
    · intro h
      exact List.mem_map.mpr ⟨recoverMasks P X Y b,(twice_mem orig _).mpr (recoverMasks_good P X Y hb b h),recoverMasks_inverse P X Y hb b h⟩
  have hp : (pairs.map f).Perm new := by
    rw [List.perm_iff_count]
    intro b
    rw [hn.count,(goodMasks_nodup _ _ _).count]
    simp [hm,new]
  have hh:=hp.length_eq
  rw [List.length_map,twice_length] at hh
  exact hh.symm
#print axioms dummy_good_count
end ParityKS

namespace ParityKS
theorem bits_count_total (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (h:signedCell P A) (hzero:prefGrid A X Y=0) :
    2*(bitsFrom P A X Y).count true=(points P X Y).length := by
  have hs:=point_weight_sum P A X Y h
  have hsign : ∀a∈(points P X Y).map (fun p=>A p.1 p.2),a=1∨a= -1 := by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=List.mem_map.mp ha
    have hodd := ((points_mem P X Y p).mp hp).2.2
    simpa [hodd] using h p.1 p.2
  have hsum:=signed_sum_count _ hsign
  rw [List.filter_map,List.length_map,List.length_map] at hsum
  have hcount : (bitsFrom P A X Y).count true=((points P X Y).filter fun p=>A p.1 p.2==1).length := by
    unfold bitsFrom
    rw [List.count_eq_length_filter,List.filter_map,List.length_map]
    simp [Function.comp_def]
  simp only [Function.comp_def] at hsum
  rw [hcount]
  omega

noncomputable def tailMasks (P:Nat→Nat→Bool) (X Y p:Nat) : List (List Bool) := by
  classical
  exact (fixedLabels (points P X Y).length p).filter fun b=>decide (¬capOne (prefGrid (maskGrid (points P X Y) b)))
theorem partition_count (l:List α) (q:α→Bool) :
    (l.filter q).length+(l.filter fun a=>!(q a)).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases h:q a <;> simp [h] <;> omega
theorem good_tail_count (P:Nat→Nat→Bool) (X Y p:Nat) (hb:outerZero P X Y)
    (hp:2*p=(points P X Y).length) :
    (tailMasks P X Y p).length+(goodMasks P X Y).length=pascalChoose (points P X Y).length p := by
  classical
  let l:=fixedLabels (points P X Y).length p
  let q:=fun b=>decide (capOne (prefGrid (maskGrid (points P X Y) b)))
  have hgood : (l.filter q).Perm (goodMasks P X Y) := by
    rw [List.perm_iff_count]
    intro b
    have hn:(l.filter q).Nodup := (fixedLabels_nodup _ _).filter _
    rw [hn.count,(goodMasks_nodup _ _ _).count]
    by_cases h:b∈goodMasks P X Y
    · have ⟨hlen,hcap⟩:=(goodMasks_mem _ _ _ _).mp h
      have hcnt:=goodMasks_balanced P X Y hb b h
      have hcnt':b.count true=p:=by omega
      simp [l,q,h,fixedLabels_mem,hlen,hcnt',hcap]
    · have hn:¬(b.length=(points P X Y).length ∧ capOne (prefGrid (maskGrid (points P X Y) b))):=by
        intro h'; exact h ((goodMasks_mem _ _ _ _).mpr h')
      simp [l,q,h,fixedLabels_mem]
      intro ha hc hcap
      exact hn ⟨ha,hcap⟩
  have hpart:=partition_count l q
  have ht : l.filter (fun b=>!(q b))=tailMasks P X Y p := by
    unfold tailMasks
    apply List.filter_congr
    intro b _
    simp [q]
  rw [ht,hgood.length_eq] at hpart
  have hl:=fixedLabels_count (points P X Y).length p
  change l.length=_ at hl
  omega
theorem dummy_tail_exact (P:Nat→Nat→Bool) (X Y p:Nat) (hb:outerZero P X Y)
    (hp:2*p=(points (appendDummyP P X Y) (X+3) (Y+3)).length) :
    (tailMasks (appendDummyP P X Y) (X+3) (Y+3) p).length+2*(goodMasks P X Y).length=
      pascalChoose (points (appendDummyP P X Y) (X+3) (Y+3)).length p := by
  rw [←dummy_good_count P X Y hb]
  exact good_tail_count _ _ _ _ (appendDummy_outer P X Y hb) hp
#print axioms bits_count_total
#print axioms dummy_tail_exact
end ParityKS

namespace ParityKS
theorem sumTo_cut (f:Nat→Int) (x n:Nat) :
    sumTo (fun i=>if i<x then f i else 0) n=sumTo f (min n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo,ih]
    by_cases hn:n<x
    · have h1:min n x=n:=Nat.min_eq_left (by omega)
      have h2:min (n+1) x=n+1:=Nat.min_eq_left (by omega)
      simp [hn,h1,h2,sumTo]
    · have h1:min n x=x:=Nat.min_eq_right (by omega)
      have h2:min (n+1) x=x:=Nat.min_eq_right (by omega)
      simp [hn,h1,h2]
theorem sumTo_zero (n:Nat) : sumTo (fun _=>0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo,ih]
theorem cut_prefGrid (A:Grid) (X Y x y:Nat) :
    prefGrid (fun i j=>if i<x ∧ j<y then A i j else 0) X Y=prefGrid A (min X x) (min Y y) := by
  unfold prefGrid
  have h : (fun i=>sumTo (fun j=>if i<x ∧ j<y then A i j else 0) Y)=
      (fun i=>if i<x then sumTo (A i) (min Y y) else 0) := by
    funext i
    by_cases hi:i<x
    · simpa [hi] using sumTo_cut (A i) y Y
    · simp [hi,sumTo_zero]
  rw [h,sumTo_cut]
theorem prefGrid_clamp (A:Grid) (X Y x y:Nat)
    (hz:∀i j,X≤i∨Y≤j→A i j=0) :
    prefGrid A (min X x) (min Y y)=prefGrid A x y := by
  have hr (i:Nat) : sumTo (A i) (min Y y)=sumTo (A i) y := by
    rw [Nat.min_comm Y y,←sumTo_cut (A i) Y y]
    apply sum_add_point
    intro j
    by_cases hj:j<Y
    · simp [hj]
    · simp [hj,hz i j (by omega)]
  unfold prefGrid
  have h : (fun i=>sumTo (A i) (min Y y))=(fun i=>sumTo (A i) y) := funext hr
  rw [h,Nat.min_comm X x,←sumTo_cut]
  apply sum_add_point
  intro i
  by_cases hi:i<X
  · simp [hi]
  · have hzj : ∀j,A i j=0 := fun j=>hz i j (by omega)
    have hA : A i=(fun _=>0) := funext hzj
    simp [hi,hA,sumTo_zero]
theorem filtered_points_prefix (P:Nat→Nat→Bool) (A:Grid) (X Y x y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) :
    (((points P X Y).filter fun p=>decide (p.1<x ∧ p.2<y)).map fun p=>A p.1 p.2).sum=prefGrid A x y := by
  have hfilter : (((points P X Y).filter fun p=>decide (p.1<x ∧ p.2<y)).map fun p=>A p.1 p.2).sum =
      ((points P X Y).map fun p=>if p.1<x ∧ p.2<y then A p.1 p.2 else 0).sum := by
    generalize points P X Y = l
    induction l with
    | nil => rfl
    | cons p l ih =>
      by_cases hp:p.1<x ∧ p.2<y <;> simp [hp] at ih ⊢ <;> omega
  rw [hfilter]
  unfold points
  rw [filter_zero_sum (allCells X Y) _ _ (by
    intro p hp hp'
    have hz : A p.1 p.2=0 := by simpa [hp'] using h p.1 p.2
    simp [hz])]
  change ((allCells X Y).map (fun p=>(fun i j=>if i<x ∧ j<y then A i j else 0) p.1 p.2)).sum = _
  rw [←prefGrid_sum (fun i j=>if i<x ∧ j<y then A i j else 0) X Y,cut_prefGrid]
  exact prefGrid_clamp A X Y x y (fun i j ho=>by simpa [odd_outside P X Y hb i j ho] using h i j)
#print axioms filtered_points_prefix
end ParityKS

namespace ParityBridge
open ParityKS PairPad
def toEvent (A:Grid) (p:XY) : Event := ⟨p.1,p.2,A p.1 p.2⟩
def events (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) := (points P X Y).map (toEvent A)
theorem event_filt (A:Grid) (ps:List XY) (p:XY→Bool) (q:Event→Bool)
    (h:∀a∈ps,p a=q (toEvent A a)) :
    ((ps.filter p).map fun a=>A a.1 a.2).sum=filt (ps.map (toEvent A)) q := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    have hr:=ih (fun b hb=>h b (by simp [hb]))
    have ha:=h a (by simp)
    rw [List.map_cons,filt_cons,←ha,←hr]
    cases hp:p a
    · simp [hp]
    · simp [hp,toEvent]
theorem LL_bridge (P:Nat→Nat→Bool) (A:Grid) (X Y x y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) :
    quadrant (events P A X Y) (x:Int) (y:Int) true true=prefGrid A x y := by
  rw [←filtered_points_prefix P A X Y x y hb h]
  unfold quadrant events
  symm
  apply event_filt
  intro p hp
  simp [toEvent]
theorem events_bound (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) :
    ∀ e∈events P A X Y, e.x<(X:Int) ∧ e.y<(Y:Int) := by
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  obtain ⟨hx,hy,ho⟩ := (points_mem P X Y p).mp hp
  exact ⟨Int.ofNat_lt.mpr hx,Int.ofNat_lt.mpr hy⟩
theorem marg_x (P:Nat→Nat→Bool) (A:Grid) (X Y x:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) :
    xpref (events P A X Y) (x:Int)=prefGrid A x Y := by
  rw [←LL_bridge P A X Y x Y hb h]
  apply filt_congr
  intro e he
  have hy := (events_bound P A X Y e he).2
  simp [hy]
theorem marg_y (P:Nat→Nat→Bool) (A:Grid) (X Y y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) :
    ypref (events P A X Y) (y:Int)=prefGrid A X y := by
  rw [←LL_bridge P A X Y X y hb h]
  apply filt_congr
  intro e he
  have hx := (events_bound P A X Y e he).1
  simp [hx]
theorem total_bridge (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (h:signedCell P A) :
    total (events P A X Y)=prefGrid A X Y := by
  rw [←point_weight_sum P A X Y h]
  simp [total,events,List.map_map,Function.comp_def,toEvent]
theorem quad_formula (l:List Event) (x y:Int) (L B:Bool) :
    quadrant l x y L B =
    if L then (if B then quadrant l x y true true else xpref l x-quadrant l x y true true)
    else (if B then ypref l y-quadrant l x y true true else total l-xpref l x-ypref l y+quadrant l x y true true) := by
  induction l with
  | nil => cases L <;> cases B <;> rfl
  | cons a l ih =>
    cases L <;> cases B <;>
      by_cases hx:a.x<x <;> by_cases hy:a.y<y <;>
      simp only [quadrant,xpref,ypref,filt_cons,total,List.map_cons,List.sum_cons] at ih ⊢ <;>
      simp [hx,hy] at ih ⊢ <;> omega
theorem quad_bridge (P:Nat→Nat→Bool) (A:Grid) (X Y x y:Nat) (L B:Bool)
    (hb:outerZero P X Y) (h:signedCell P A) :
    quadrant (events P A X Y) (x:Int) (y:Int) L B = quadVal A X Y x y (!L) (!B) := by
  rw [quad_formula,LL_bridge P A X Y x y hb h,marg_x P A X Y x hb h,marg_y P A X Y y hb h,total_bridge P A X Y h]
  cases L <;> cases B <;> rfl
theorem int_quad (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (x y:Int) (L B:Bool) :
    quadrant (events P A X Y) x y L B = quadrant (events P A X Y) (x.toNat:Int) (y.toNat:Int) L B := by
  apply filt_congr
  intro e he
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
  have hx:(toEvent A p).x<x ↔ (toEvent A p).x<(x.toNat:Int) := by simp [toEvent]; omega
  have hy:(toEvent A p).y<y ↔ (toEvent A p).y<(y.toNat:Int) := by simp [toEvent]; omega
  simp [hx,hy]
theorem fullCap_bridge (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (h:signedCell P A) :
    fullCap (events P A X Y) ↔ capOne (prefGrid A) := by
  constructor
  · intro hc x y
    have hh := hc (x:Int) (y:Int) true true
    rw [LL_bridge P A X Y x y hb h] at hh
    exact hh
  · intro hc x y L B
    rw [int_quad,quad_bridge P A X Y x.toNat y.toNat L B hb h]
    have hh := full_boundary P A X Y (fun i=>hb i 0 (by simp))
      (fun j=>hb 0 j (by simp)) (fun j=>hb X j (by omega)) (fun i=>hb i Y (by omega)) h hc
    exact hh.2.2 _ _ _ _
theorem prefix_div2 (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) (hb:outerZero P X Y) (h:signedCell P A) :
    ∀ a:Int,xpref (events P A X Y) a%2=0 := by
  intro a
  have he : xpref (events P A X Y) a=xpref (events P A X Y) (a.toNat:Int) := by
    apply filt_congr
    intro e he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    have hh:(toEvent A p).x<a ↔ (toEvent A p).x<(a.toNat:Int) := by simp [toEvent]; omega
    simp [hh]
  rw [he,marg_x P A X Y a.toNat hb h,prefix_mod_eq P A h (fun i=>hb i 0 (by simp)) (fun j=>hb 0 j (by simp))]
  simp [asInt,hb a.toNat Y (by omega)]
#print axioms fullCap_bridge
#print axioms prefix_div2
end ParityBridge

namespace ParityBridge
open ParityKS PairPad
def posCount (l:List Event) : Nat := (l.map PairPad.posBit).count true
theorem event_bits (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) :
    (events P A X Y).map PairPad.posBit=bitsFrom P A X Y := by
  simp [events,bitsFrom,List.map_map,Function.comp_def,toEvent,PairPad.posBit]
def maskEvents (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool) : List Event :=
  events P (maskGrid (points P X Y) b) X Y
theorem maskEvents_bits (P:Nat→Nat→Bool) (X Y:Nat) (b:List Bool)
    (hlen:b.length=(points P X Y).length) : (maskEvents P X Y b).map PairPad.posBit=b := by
  rw [maskEvents,event_bits,mask_right_inverse P X Y b hlen]
def eventPopulation (P:Nat→Nat→Bool) (X Y:Nat) : List (List Event) :=
  (allStates (points P X Y).length).map (maskEvents P X Y)
theorem lowCount_eq_good (P:Nat→Nat→Bool) (X Y p:Nat) (hb:outerZero P X Y)
    (hp:2*p=(points P X Y).length) :
    lowCount (eventPopulation P X Y) posCount p=(goodMasks P X Y).length := by
  classical
  unfold lowCount eventPopulation
  rw [List.filter_map,List.length_map]
  unfold goodMasks
  apply congrArg List.length
  apply List.filter_congr
  intro b hmem
  have hlen:=(allStates_mem _ _).mp hmem
  have hcap:=fullCap_bridge P (maskGrid (points P X Y) b) X Y hb (mask_signed P X Y b hb)
  change decide (fullCap (maskEvents P X Y b) ∧ posCount (maskEvents P X Y b)=p)=
    decide (capOne (prefGrid (maskGrid (points P X Y) b)))
  rw [show fullCap (maskEvents P X Y b) ↔ capOne (prefGrid (maskGrid (points P X Y) b)) from hcap]
  unfold posCount
  rw [maskEvents_bits P X Y b hlen]
  by_cases hc:capOne (prefGrid (maskGrid (points P X Y) b))
  · have hg: b∈goodMasks P X Y:=(goodMasks_mem _ _ _ _).mpr ⟨hlen,hc⟩
    have hcnt:=goodMasks_balanced P X Y hb b hg
    have hcnt':b.count true=p:=by omega
    simp [hc,hcnt']
  · simp [hc]
theorem population_bounds (P:Nat→Nat→Bool) (X Y N:Nat) (hx:X≤N) (hy:Y≤N) :
    ∀ l∈eventPopulation P X Y,∀ e∈l,0≤e.x ∧ e.x≤(N:Int) ∧ 0≤e.y ∧ e.y≤(N:Int) := by
  intro l hl e he
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hl
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp he
  obtain ⟨h1,h2,h3⟩:=(points_mem P X Y a).mp ha
  simp [toEvent]
  omega
theorem population_even (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) :
    ∀ l∈eventPopulation P X Y,∀ a:Int,xpref l a%2=0 := by
  intro l hl a
  obtain ⟨b,hm,rfl⟩:=List.mem_map.mp hl
  exact prefix_div2 P _ X Y hb (mask_signed P X Y b hb) a
theorem paddedLowCount_exact (P:Nat→Nat→Bool) (X Y p N:Nat) (hb:outerZero P X Y)
    (hp:2*p=(points (appendDummyP P X Y) (X+3) (Y+3)).length)
    (hx:X+3≤N) (hy:Y+3≤N) :
    paddedLowCount N (eventPopulation (appendDummyP P X Y) (X+3) (Y+3)) posCount p =
      2*(goodMasks P X Y).length*2^(padNum N) := by
  let Q:=appendDummyP P X Y
  have hq:=appendDummy_outer P X Y hb
  rw [exact_count_factor N _ posCount p (population_bounds Q _ _ N hx hy) (population_even Q _ _ hq),
    lowCount_eq_good Q _ _ p hq hp,dummy_good_count P X Y hb]
theorem observed_full_exact (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat)
    (hb:outerZero P X Y) (h:signedCell P A) (hc:capOne (prefGrid A)) :
    fullCapK 2 (events (appendDummyP P X Y) (addGrid A (dummyA X Y)) (X+3) (Y+3)) ∧
    ¬fullCap (events (appendDummyP P X Y) (addGrid A (dummyA X Y)) (X+3) (Y+3)) := by
  let Q:=appendDummyP P X Y
  let B:=addGrid A (dummyA X Y)
  have hq:=appendDummy_outer P X Y hb
  have hs:=combined_signed P A X Y hb h
  have ho:=combined_observed P A X Y hb h hc
  constructor
  · intro x y L R
    rw [int_quad,quad_bridge Q B _ _ x.toNat y.toNat L R hq hs]
    exact ho.1 _ _ _ _
  · intro hl
    have hp:=hl (Int.ofNat (X+2)) (Int.ofNat (Y+3)) true true
    change cap (quadrant (events Q B (X+3) (Y+3)) ((X+2:Nat):Int) ((Y+3:Nat):Int) true true) at hp
    rw [quad_bridge Q B _ _ (X+2) (Y+3) true true hq hs] at hp
    change -1≤quadVal B (X+3) (Y+3) (X+2) (Y+3) false false ∧ quadVal B (X+3) (Y+3) (X+2) (Y+3) false false≤1 at hp
    rw [ho.2] at hp
    omega
#print axioms lowCount_eq_good
#print axioms paddedLowCount_exact
#print axioms observed_full_exact
end ParityBridge

namespace ParityBridge
open ParityKS PairPad
abbrev Cfg := List Bool × (List Pair × List Pair × List Pair)
def cfgList (m N:Nat) : List Cfg :=
    (allStates m).flatMap fun b=>(padConfigs N).map fun t=>(b,t)
def cfgBits (p:Cfg) : List Bool := p.1++encodePad p.2
theorem cfg_mem (m N:Nat) (p:Cfg) : p∈cfgList m N ↔ p.1.length=m ∧ p.2∈padConfigs N := by
  obtain ⟨b,t⟩:=p
  simp [cfgList,List.mem_flatMap,List.mem_map,allStates_mem]
theorem cfg_nodup (m N:Nat) : (cfgList m N).Nodup := by
  change List.Pairwise (fun a b=>a≠b) _
  unfold cfgList
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro b hb
    rw [List.pairwise_map]
    exact (padConfigs_nodup N).imp (fun h e=>h (congrArg Prod.snd e))
  · apply (allStates_nodup m).imp
    intro a b hn x hx y hy he
    obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hx
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hy
    exact hn (congrArg Prod.fst he)
theorem cfg_bits_len (m N:Nat) (p:Cfg) (h:p∈cfgList m N) :
    (cfgBits p).length=m+2*padNum N := by
  obtain ⟨h1,h2⟩:=(cfg_mem m N p).mp h
  simp [cfgBits,h1,encodePad_length N p.2 h2]
theorem cfg_bits_count (p:Cfg) : (cfgBits p).count true=p.1.count true+configPos p.2 := by
  simp [cfgBits,List.count_append,encodePad_count]
theorem cfg_bits_inj (m N:Nat) (p q:Cfg) (hp:p∈cfgList m N) (hq:q∈cfgList m N)
    (h:cfgBits p=cfgBits q) : p=q := by
  obtain ⟨hl,ht⟩:=(cfg_mem m N p).mp hp
  obtain ⟨hl',ht'⟩:=(cfg_mem m N q).mp hq
  obtain ⟨hb,hs⟩:=List.append_inj h (by omega)
  exact Prod.ext hb (encodePad_inj N p.2 q.2 ht ht' hs)
theorem cfg_bits_surj (m N:Nat) (b:List Bool) (h:b.length=m+2*padNum N) :
    ∃ p∈cfgList m N,cfgBits p=b := by
  let a:=b.take m
  let c:=b.drop m
  have ha:a.length=m:=by simp [a,List.length_take,h]
  have hc:c.length=2*padNum N:=by simp [c,List.length_drop,h]
  obtain ⟨t,ht,he⟩:=encodePad_surj N c hc
  exact ⟨(a,t),(cfg_mem m N _).mpr ⟨ha,ht⟩,by simp [cfgBits,he,a,c]⟩
theorem cfg_bits_perm (m N:Nat) : ((cfgList m N).map cfgBits).Perm (allStates (m+2*padNum N)) := by
  have hn:((cfgList m N).map cfgBits).Nodup := by
    change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    apply (cfg_nodup m N).imp_of_mem
    intro a b ha hb hn he
    exact hn (cfg_bits_inj m N a b ha hb he)
  rw [List.perm_iff_count]
  intro b
  rw [hn.count,(allStates_nodup _).count]
  have h:b∈(cfgList m N).map cfgBits ↔ b∈allStates (m+2*padNum N) := by
    constructor
    · intro hm
      obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hm
      exact (allStates_mem _ _).mpr (cfg_bits_len m N p hp)
    · intro hm
      obtain ⟨p,hp,he⟩:=cfg_bits_surj m N b ((allStates_mem _ _).mp hm)
      exact List.mem_map.mpr ⟨p,hp,he⟩
  simp [h]
def cfgEvents (P:Nat→Nat→Bool) (X Y N:Nat) (q:Cfg) : List Event :=
    actualPadded N (maskEvents P X Y q.1) q.2
theorem cfgEvents_bits (P:Nat→Nat→Bool) (X Y N:Nat) (q:Cfg)
    (h:q∈cfgList (points P X Y).length N) :
    (cfgEvents P X Y N q).map posBit=cfgBits q := by
  obtain ⟨hl,ht⟩:=(cfg_mem _ _ _).mp h
  rw [cfgEvents,actualPadded_bits N _ q.2 ht,maskEvents_bits P X Y q.1 hl]
  rfl
theorem cfgEvents_coords (P:Nat→Nat→Bool) (X Y N:Nat) (q:Cfg)
    (h:q∈cfgList (points P X Y).length N) :
    (cfgEvents P X Y N q).map xyEvent =
      ((points P X Y).map fun a=>xyEvent (orig N ⟨a.1,a.2,0⟩)) ++
      (grid N (fun _=>0)++row N (fun _=>0)++col N (fun _=>0)).flatMap (fun e=>[xyEvent e,xyEvent e]) := by
  rw [cfgEvents,actualPadded_geometry N _ q.2 ((cfg_mem _ _ _).mp h).2]
  simp [maskEvents,events,List.map_map,Function.comp_def,xyEvent,orig,toEvent]
#print axioms cfg_bits_perm
#print axioms cfgEvents_bits
#print axioms cfgEvents_coords
end ParityBridge

namespace ParityBridge
open ParityKS PairPad
noncomputable def fixedConfigs (m N p:Nat) : List Cfg :=
    (cfgList m N).filter fun q=>(cfgBits q).count true==p+padNum N
theorem fixedConfigs_count (m N p:Nat) :
    (fixedConfigs m N p).length=pascalChoose (m+2*padNum N) (p+padNum N) := by
  have h:=((cfg_bits_perm m N).filter (fun b=>b.count true==p+padNum N)).length_eq
  rw [List.filter_map,List.length_map] at h
  change (fixedConfigs m N p).length=(fixedLabels (m+2*padNum N) (p+padNum N)).length at h
  rwa [fixedLabels_count] at h
noncomputable def cfgLow (P:Nat→Nat→Bool) (X Y N p:Nat) : List Cfg := by
  classical
  exact (fixedConfigs (points P X Y).length N p).filter fun q=>decide (anchorCap (cfgEvents P X Y N q))
noncomputable def cfgTail (P:Nat→Nat→Bool) (X Y N p:Nat) : List Cfg := by
  classical
  exact (fixedConfigs (points P X Y).length N p).filter fun q=>decide (¬anchorCap (cfgEvents P X Y N q))
theorem cfgLow_eq_padded (P:Nat→Nat→Bool) (X Y N p:Nat) :
    (cfgLow P X Y N p).length=paddedLowCount N (eventPopulation P X Y) posCount p := by
  classical
  unfold cfgLow fixedConfigs cfgList paddedLowCount eventPopulation
  rw [List.filter_filter,List.filter_flatMap,List.flatMap_map]
  let m:=(points P X Y).length
  have hgen (bs:List (List Bool)) (hlen:∀ b∈bs,b.length=m) :
      (bs.flatMap fun b=>((padConfigs N).map fun t=>(b,t)).filter
        (fun q=> decide (anchorCap (cfgEvents P X Y N q)) && (cfgBits q).count true==p+padNum N)).length=
      (bs.flatMap fun b=> (padConfigs N).filter fun t=>decide
        (anchorCap (actualPadded N (maskEvents P X Y b) t) ∧ posCount (maskEvents P X Y b)+configPos t=p+padNum N)).length := by
    induction bs with
    | nil=>rfl
    | cons b bs ih=>
      rw [List.flatMap_cons,List.flatMap_cons,List.length_append,List.length_append,List.filter_map,List.length_map]
      have ht:=ih (fun b hb=>hlen b (by simp [hb]))
      rw [ht]
      apply congrArg (fun n=>n+_)
      apply congrArg List.length
      apply List.filter_congr
      intro t hmem
      have hb:=hlen b (by simp)
      have hp:posCount (maskEvents P X Y b)=b.count true:=by
        unfold posCount
        rw [maskEvents_bits P X Y b hb]
      by_cases h1:b.count true+configPos t=p+padNum N <;>
        by_cases h2:anchorCap (actualPadded N (maskEvents P X Y b) t) <;>
        simp [cfgEvents,cfg_bits_count,hp,h1,h2]
  exact hgen (allStates m) (fun b hb=>(allStates_mem _ _).mp hb)
theorem cfg_tail_exact (P:Nat→Nat→Bool) (X Y N p:Nat) :
    (cfgTail P X Y N p).length+(cfgLow P X Y N p).length=
      pascalChoose ((points P X Y).length+2*padNum N) (p+padNum N) := by
  classical
  have h:=partition_count (fixedConfigs (points P X Y).length N p)
    (fun q=>decide (anchorCap (cfgEvents P X Y N q)))
  have hl:=fixedConfigs_count (points P X Y).length N p
  simp [cfgTail,cfgLow] at *
  omega
theorem padded_tail_formula (P:Nat→Nat→Bool) (X Y N p:Nat) (hb:outerZero P X Y)
    (hp:2*p=(points (appendDummyP P X Y) (X+3) (Y+3)).length)
    (hx:X+3≤N) (hy:Y+3≤N) :
    (cfgTail (appendDummyP P X Y) (X+3) (Y+3) N p).length+
       2*(goodMasks P X Y).length*2^(padNum N)=
      pascalChoose ((points (appendDummyP P X Y) (X+3) (Y+3)).length+2*padNum N) (p+padNum N) := by
  let Q:=appendDummyP P X Y
  have h:=cfg_tail_exact Q (X+3) (Y+3) N p
  rw [cfgLow_eq_padded Q _ _ N p,paddedLowCount_exact P X Y p N hb hp hx hy] at h
  exact h
#print axioms fixedConfigs_count
#print axioms cfgLow_eq_padded
#print axioms padded_tail_formula
end ParityBridge

namespace ParityBridge
open ParityKS PairPad
def balancedCfg (N:Nat) : List Pair × List Pair × List Pair :=
    (List.replicate (gridIdx N).length (true,false),List.replicate (U N) (true,false),List.replicate (U N) (true,false))
theorem balancedCfg_mem (N:Nat) : balancedCfg N∈padConfigs N := by
  apply (padConfigs_mem N _).mpr
  simp [balancedCfg]
theorem balancedCfg_pos (N:Nat) : configPos (balancedCfg N)=padNum N := by
  apply config_balanced_pos N _ (balancedCfg_mem N)
  simp [balancedCfg,configBalanced,isBalanced,pairW,bitW]
def obsMask (P:Nat→Nat→Bool) (A:Grid) (X Y:Nat) : List Bool :=
  bitsFrom (appendDummyP P X Y) (addGrid A (dummyA X Y)) (X+3) (Y+3)
def obsCfg (P:Nat→Nat→Bool) (A:Grid) (X Y N:Nat) : Cfg :=
  (obsMask P A X Y,balancedCfg N)
theorem obsCfg_mem (P:Nat→Nat→Bool) (A:Grid) (X Y N:Nat) :
    obsCfg P A X Y N∈cfgList (points (appendDummyP P X Y) (X+3) (Y+3)).length N := by
  apply (cfg_mem _ _ _).mpr
  exact ⟨by simp [obsCfg,obsMask,bitsFrom],balancedCfg_mem N⟩
theorem obsCfg_fixed (P:Nat→Nat→Bool) (A:Grid) (X Y N:Nat) (hb:outerZero P X Y)
    (h:signedCell P A) (hc:capOne (prefGrid A)) :
    let p:=(points (appendDummyP P X Y) (X+3) (Y+3)).length/2
    2*p=(points (appendDummyP P X Y) (X+3) (Y+3)).length ∧
    obsCfg P A X Y N∈fixedConfigs (points (appendDummyP P X Y) (X+3) (Y+3)).length N p := by
  intro p
  have hh:=bits_count_total (appendDummyP P X Y) (addGrid A (dummyA X Y)) (X+3) (Y+3)
    (combined_signed P A X Y hb h) (combined_total P A X Y hb h hc)
  have hcnt:(obsMask P A X Y).count true=p:=by unfold obsMask; dsimp [p]; omega
  refine ⟨by dsimp [p]; omega,?_⟩
  unfold fixedConfigs
  apply List.mem_filter.mpr
  exact ⟨obsCfg_mem P A X Y N,by simp [cfg_bits_count,obsCfg,hcnt,balancedCfg_pos]⟩
theorem observed_padded_exact (P:Nat→Nat→Bool) (A:Grid) (X Y N:Nat) (hb:outerZero P X Y)
    (h:signedCell P A) (hc:capOne (prefGrid A)) (hx:X+3≤N) (hy:Y+3≤N) :
    anchorCapK 2 (cfgEvents (appendDummyP P X Y) (X+3) (Y+3) N (obsCfg P A X Y N)) ∧
    ¬anchorCap (cfgEvents (appendDummyP P X Y) (X+3) (Y+3) N (obsCfg P A X Y N)) := by
  let Q:=appendDummyP P X Y
  let B:=addGrid A (dummyA X Y)
  let l:=events Q B (X+3) (Y+3)
  have hmask:maskEvents Q (X+3) (Y+3) (obsMask P A X Y)=l:=by
    unfold obsMask maskEvents l Q B
    rw [mask_left_inverse _ _ _ _ (appendDummy_outer P X Y hb) (combined_signed P A X Y hb h)]
  have hpop:l∈eventPopulation Q (X+3) (Y+3):=by
    apply List.mem_map.mpr
    exact ⟨obsMask P A X Y, (allStates_mem _ _).mpr (by simp [obsMask,bitsFrom,Q]),hmask⟩
  have hbound:=population_bounds Q (X+3) (Y+3) N hx hy l hpop
  let t:=balancedCfg N
  let g:=lookupPair (gridIdx N) t.1
  let r:=lookupPair (List.range (U N)) t.2.1
  let c:=lookupPair (List.range (U N)) t.2.2
  have hbal:∀ a∈padPairs N g r c,pairPos a.2=1 := by
    have he: (padPairs N g r c).map Prod.snd=t.1++t.2.1++t.2.2:=
      (padPairs_proj N t (balancedCfg_mem N)).1
    intro a ha
    have hm:a.2∈(padPairs N g r c).map Prod.snd:=List.mem_map.mpr ⟨a,ha,rfl⟩
    rw [he] at hm
    have ht:a.2=(true,false):=by
      simp [t,balancedCfg] at hm
      exact hm.2
    rw [ht]
    decide
  have he:cfgEvents Q (X+3) (Y+3) N (obsCfg P A X Y N)=
    l.map (orig N)++expandAll (padPairs N g r c):=by
      unfold cfgEvents obsCfg actualPadded
      rw [hmask]
  have hf:=observed_full_exact P A X Y hb h hc
  rw [he,←anchorCapK_one,observed_threshold_exact N l g r c hbound hbal 2,
    observed_threshold_exact N l g r c hbound hbal 1,fullCapK_one]
  exact hf
#print axioms obsCfg_fixed
#print axioms observed_padded_exact
end ParityBridge

namespace ParityBridge
open ParityKS PairPad
theorem equalPaddedKernel (P:Nat→Nat→Bool) (A:Grid) (X Y N:Nat) (hb:outerZero P X Y)
    (h:signedCell P A) (hc:capOne (prefGrid A)) (hx:X+3≤N) (hy:Y+3≤N) :
    let Q:=appendDummyP P X Y
    let m:=(points Q (X+3) (Y+3)).length
    let p:=m/2
    let a:=padNum N
    let obs:=obsCfg P A X Y N
    let pop:=fixedConfigs m N p
    let l:=cfgEvents Q (X+3) (Y+3) N obs
    2*p=m ∧ obs∈pop ∧ anchorCapK 2 l ∧ ¬anchorCap l ∧
    pop.length=pascalChoose (m+2*a) (p+a) ∧
    (cfgTail Q (X+3) (Y+3) N p).length+2*(goodMasks P X Y).length*2^a=pop.length ∧
    (∀ q∈pop,(cfgBits q).length=m+2*a ∧ (cfgBits q).count true=p+a ∧
         (cfgEvents Q (X+3) (Y+3) N q).map posBit=cfgBits q ∧
         (cfgEvents Q (X+3) (Y+3) N q).map xyEvent=l.map xyEvent) ∧
    (∀ q∈pop,∀ r∈pop,cfgBits q=cfgBits r→q=r) ∧
    (∀ b∈fixedLabels (m+2*a) (p+a),∃ q∈pop,cfgBits q=b) := by
  intro Q m p a obs pop l
  have ho:=obsCfg_fixed P A X Y N hb h hc
  have hgeom:=observed_padded_exact P A X Y N hb h hc hx hy
  have hcount:=fixedConfigs_count m N p
  refine ⟨ho.1,ho.2,hgeom.1,hgeom.2,hcount,?_,?_,?_,?_⟩
  · rw [hcount]
    exact padded_tail_formula P X Y N p hb ho.1 hx hy
  · intro q hq
    obtain ⟨hm,hc⟩:=List.mem_filter.mp hq
    have he:=cfgEvents_coords Q (X+3) (Y+3) N q hm
    have heobs:=cfgEvents_coords Q (X+3) (Y+3) N obs (obsCfg_mem P A X Y N)
    exact ⟨cfg_bits_len m N q hm,beq_iff_eq.mp hc,cfgEvents_bits Q _ _ N q hm,he.trans heobs.symm⟩
  · intro q hq r hr he
    exact cfg_bits_inj m N q r (List.mem_filter.mp hq).1 (List.mem_filter.mp hr).1 he
  · intro b hb'
    obtain ⟨hl,hpos⟩:=(fixedLabels_mem _ _ _).mp hb'
    obtain ⟨q,hq,he⟩:=cfg_bits_surj m N b hl
    exact ⟨q,List.mem_filter.mpr ⟨hq,by simp [he,hpos,a]⟩,he⟩
#print axioms equalPaddedKernel
end ParityBridge

namespace ParityBridge
open ParityKS PairPad
theorem cfg_tail_membership (P:Nat→Nat→Bool) (X Y N p:Nat) (q:Cfg) :
    q∈cfgTail P X Y N p ↔ q∈fixedConfigs (points P X Y).length N p ∧
      ∃ e∈cfgEvents P X Y N q,∃ L R:Bool,
        quadrant (cfgEvents P X Y N q) e.x e.y L R≤ -2 ∨
        2≤quadrant (cfgEvents P X Y N q) e.x e.y L R := by
  classical
  unfold cfgTail
  rw [List.mem_filter]
  constructor
  · rintro ⟨hm,hn⟩
    refine ⟨hm,?_⟩
    have hn':¬anchorCap (cfgEvents P X Y N q):=of_decide_eq_true hn
    apply Classical.byContradiction
    intro hnone
    apply hn'
    intro e he L R
    have hh:¬(quadrant (cfgEvents P X Y N q) e.x e.y L R≤ -2 ∨ 2≤quadrant (cfgEvents P X Y N q) e.x e.y L R):=fun hbad=>hnone ⟨e,he,L,R,hbad⟩
    unfold cap
    omega
  · rintro ⟨hm,e,he,L,R,hh⟩
    refine ⟨hm,?_⟩
    apply decide_eq_true
    intro ha
    have hh':=ha e he L R
    change -1≤quadrant (cfgEvents P X Y N q) e.x e.y L R ∧ quadrant (cfgEvents P X Y N q) e.x e.y L R≤1 at hh'
    omega
theorem expanded_sign (l:List (Event×Pair)) : ∀ e∈expandAll l,e.w=1∨e.w= -1 := by
  induction l with
  | nil=>simp [expandAll]
  | cons a l ih=>
    intro e he
    change e∈expand a.1 a.2++expandAll l at he
    rcases List.mem_append.mp he with he|he
    · simp [expand] at he
      rcases he with rfl|rfl <;> simp [bitW]
    · exact ih e he
theorem cfgEvents_sign (P:Nat→Nat→Bool) (X Y N:Nat) (q:Cfg) (hb:outerZero P X Y) :
    ∀ e∈cfgEvents P X Y N q,e.w=1∨e.w= -1 := by
  intro e he
  unfold cfgEvents actualPadded at he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨f,hf,rfl⟩:=List.mem_map.mp he
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hf
    have hodd:=((points_mem P X Y a).mp ha).2.2
    have h:=mask_signed P X Y q.1 hb a.1 a.2
    simpa [hodd,orig,toEvent] using h
  · exact expanded_sign _ e he
theorem padded_nonempty (P:Nat→Nat→Bool) (X Y:Nat) (hb:outerZero P X Y) :
    0<(points (appendDummyP P X Y) (X+3) (Y+3)).length := by
  have h:(X+1,Y+1)∈points (appendDummyP P X Y) (X+3) (Y+3):=by
    apply (points_mem _ _ _ _).mpr
    refine ⟨by omega,by omega,?_⟩
    rw [appendDummy_odd P X Y hb]
    simp [show ¬X+1<X by omega,dummy_odd]
  exact List.length_pos_of_mem h
#print axioms cfg_tail_membership
#print axioms cfgEvents_sign
#print axioms padded_nonempty
end ParityBridge


namespace ParityKS
def cornerPoints (i j:Nat) : List XY := [(i,j),(i+1,j),(i,j+1),(i+1,j+1)]
def activeCorners (P:Nat→Nat→Bool) (i j:Nat) : List XY :=
    (cornerPoints i j).filter fun p=>P p.1 p.2
def spinSum (Z:Grid) (l:List XY) : Int := (l.map fun p=>Z p.1 p.2).sum
def constraint (Z:Grid) (l:List XY) : Prop :=
  if l.length%2=1 then spinSum Z l=1∨spinSum Z l= -1 else spinSum Z l=0
theorem active_parity (P:Nat→Nat→Bool) (i j:Nat) :
    (activeCorners P i j).length%2=1 ↔ oddCell P i j=true := by
  unfold activeCorners cornerPoints oddCell
  cases h1:P i j <;> cases h2:P (i+1) j <;> cases h3:P i (j+1) <;> cases h4:P (i+1) (j+1) <;>
    simp [h1,h2,h3,h4]
theorem active_sum (P:Nat→Nat→Bool) (Z:Grid) (hs:spin P Z) (i j:Nat) :
    spinSum Z (activeCorners P i j)=corners Z i j := by
  unfold spinSum activeCorners
  rw [filter_zero_sum _ _ _ (fun a _ h=>spin_false hs a.1 a.2 h)]
  simp [cornerPoints,corners]
  omega
theorem local_constraint_iff (P:Nat→Nat→Bool) (Z:Grid) (hs:spin P Z) :
    localOK P Z ↔ ∀i j,constraint Z (activeCorners P i j) := by
  unfold localOK
  constructor <;> intro h i j <;> have hh:=h i j
  · unfold constraint
    simp only [active_sum P Z hs,active_parity P i j]
    exact hh
  · unfold constraint at hh
    simp only [active_sum P Z hs,active_parity P i j] at hh
    exact hh
theorem constraint_perm (Z:Grid) (l r:List XY) (h:l.Perm r) :
    constraint Z l ↔ constraint Z r := by
  have hs:spinSum Z l=spinSum Z r:=by
    induction h with
    | nil=>rfl
    | cons a h ih=>simp [spinSum] at ih ⊢; omega
    | swap a b l=>simp [spinSum]; omega
    | trans h1 h2 ih1 ih2=>exact ih1.trans ih2
  unfold constraint
  rw [h.length_eq,hs]
theorem trivial_constraint (P:Nat→Nat→Bool) (Z:Grid) (hs:spin P Z) (i j:Nat)
    (h:(activeCorners P i j).length<2) : constraint Z (activeCorners P i j) := by
  cases hcs:activeCorners P i j with
  | nil=>simp [constraint,spinSum]
  | cons a l=>
    have hl:l=[]:=List.length_eq_zero_iff.mp (by rw [hcs] at h; simp at h; omega)
    have hm:a∈activeCorners P i j:=by rw [hcs]; simp
    have hp:P a.1 a.2=true:=(List.mem_filter.mp hm).2
    have ha:=hs a.1 a.2
    simp [hp] at ha
    simpa [hcs,hl,constraint,spinSum] using ha
theorem two_constraint (Z:Grid) (a b:XY) :
    constraint Z [a,b] ↔ Z a.1 a.2= -Z b.1 b.2 := by
  simp [constraint,spinSum]
  omega
theorem layout_constraints (P:Nat→Nat→Bool) (Z:Grid) (hs:spin P Z)
    (roster:List (List XY))
    (cover:∀i j,2≤(activeCorners P i j).length→∃ c∈roster,(activeCorners P i j).Perm c)
    (sound:∀ c∈roster,∃i j,(activeCorners P i j).Perm c) :
    localOK P Z ↔ ∀c∈roster,constraint Z c := by
  rw [local_constraint_iff P Z hs]
  constructor
  · intro h c hm
    obtain ⟨i,j,hp⟩:=sound c hm
    exact (constraint_perm Z _ _ hp).mp (h i j)
  · intro h i j
    by_cases hlen:2≤(activeCorners P i j).length
    · obtain ⟨c,hm,hp⟩:=cover i j hlen
      exact (constraint_perm Z _ _ hp).mpr (h c hm)
    · exact trivial_constraint P Z hs i j (by omega)
#print axioms layout_constraints
#print axioms two_constraint
end ParityKS


namespace ParityKS
def adjacentPairs (l:List α) : List (List α) :=
  match l with
  | a::b::r=>[a,b]::adjacentPairs (b::r)
  | _=>[]
theorem wire_to_alt (Z:Grid) (l:List XY) :
    (∀c∈adjacentPairs l,constraint Z c) ↔
      ∀ i:Nat,∀ hi:i+1<l.length, Z l[i].1 l[i].2 = -Z l[i+1].1 l[i+1].2 := by
  induction l with
  | nil=>simp [adjacentPairs]
  | cons a l ih=>
    cases l with
    | nil=>simp [adjacentPairs]
    | cons b r=>
      constructor
      · intro h i hi
        cases i with
        | zero=>exact (two_constraint Z a b).mp (h [a,b] (by simp [adjacentPairs]))
        | succ i=>
          have hr:∀c∈adjacentPairs (b::r),constraint Z c:=fun c hc=>h c (by simp [adjacentPairs,hc])
          exact (ih.mp hr) i (by simpa using hi)
      · intro h c hc
        simp only [adjacentPairs,List.mem_cons] at hc
        rcases hc with rfl|hc
        · exact (two_constraint Z a b).mpr (h 0 (by simp))
        · apply ih.mpr _ c hc
          intro i hi
          exact h (i+1) (by simpa using hi)
theorem wire_spin_value (Z:Grid) (l:List XY) (h:∀c∈adjacentPairs l,constraint Z c) (i:Nat) (hi:i<l.length) :
    Z l[i].1 l[i].2 = if i%2=0 then Z l[0].1 l[0].2 else -Z l[0].1 l[0].2 := by
  have ha:∀ j:Nat,∀ hj:j+1<l.length,Z l[j].1 l[j].2 = -Z l[j+1].1 l[j+1].2:=(wire_to_alt Z l).mp h
  induction i with
  | zero=>simp
  | succ i ih=>
    have he:=ha i hi
    have hh:=ih (by omega) ha
    have heq : Z l[i+1].1 l[i+1].2 = -Z l[i].1 l[i].2 := by omega
    rw [heq,hh]
    by_cases hp:i%2=0
    · have hnot:¬(i+1)%2=0:=by omega
      simp [hp,hnot]
    · have hyes:(i+1)%2=0:=by omega
      simp [hp,hyes]
#print axioms wire_to_alt
#print axioms wire_spin_value
end ParityKS

namespace ParityKS
def readSpin (ps:List XY) (Z:Grid) : List Bool := ps.map fun p=>Z p.1 p.2==1
theorem maskGrid_spin (ps:List XY) (b:List Bool) : spin (gadgetPar ps) (maskGrid ps b) := by
  intro i j
  unfold gadgetPar maskGrid
  by_cases h:(i,j)∈ps <;> simp [h]
theorem readSpin_left (ps:List XY) (Z:Grid) (hs:spin (gadgetPar ps) Z) :
    maskGrid ps (readSpin ps Z)=Z := by
  funext i j
  by_cases hm:(i,j)∈ps
  · apply mask_lookup ps Z (i,j) hm
    have h:=hs i j
    simpa [gadgetPar,hm] using h
  · have h:=hs i j
    have hz:Z i j=0:=by simpa [gadgetPar,hm] using h
    simp [maskGrid,hm,hz]
theorem readSpin_right (ps:List XY) (b:List Bool) (hn:ps.Nodup) (hl:b.length=ps.length) :
    readSpin ps (maskGrid ps b)=b := by
  unfold readSpin
  calc
    _ = ps.map fun p=>(b[ps.idxOf p]?).getD false := by
      apply List.map_congr_left
      intro p hp
      unfold maskGrid
      rw [ite_eq_left (by simpa using hp)]
      split <;> simp_all
    _ = _ := idx_map_lookup _ b hn hl.symm
def checkMaskCell (ps:List XY) (b:List Bool) (i j:Nat) : Bool :=
  let u:=corners (maskGrid ps b) i j
  if oddCell (gadgetPar ps) i j then (u==1 || u== -1) else u==0
def checkMask (ps:List XY) (b:List Bool) : Bool :=
    (List.range 6).all fun i=>(List.range 6).all fun j=>checkMaskCell ps b i j
theorem checkMask_iff (ps:List XY) (h:∀p∈ps,p.1<6∧p.2<6) (b:List Bool) :
    checkMask ps b=true ↔ localOK (gadgetPar ps) (maskGrid ps b) := by
  have he (i j:Nat) :
      checkMaskCell ps b i j=true ↔
      (if oddCell (gadgetPar ps) i j then corners (maskGrid ps b) i j=1∨corners (maskGrid ps b) i j= -1 else corners (maskGrid ps b) i j=0) := by
    unfold checkMaskCell
    split <;> simp
  constructor
  · intro hc i j
    apply (he i j).mp
    by_cases hi:i<6
    · by_cases hj:j<6
      · exact List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
      · have ho:6≤i∨6≤j:=by omega
        have hz (u v:Nat) (huv:6≤u∨6≤v) : (u,v)∉ps := by intro hm; have hh:=h (u,v) hm; simp at hh; omega
        have h1:=hz i j ho
        have h2:=hz (i+1) j (by omega)
        have h3:=hz i (j+1) (by omega)
        have h4:=hz (i+1) (j+1) (by omega)
        simp [checkMaskCell,oddCell,gadgetPar,maskGrid,corners,h1,h2,h3,h4]
    · have ho:6≤i∨6≤j:=by omega
      have hz (u v:Nat) (huv:6≤u∨6≤v) : (u,v)∉ps := by intro hm; have hh:=h (u,v) hm; simp at hh; omega
      have h1:=hz i j ho
      have h2:=hz (i+1) j (by omega)
      have h3:=hz i (j+1) (by omega)
      have h4:=hz (i+1) (j+1) (by omega)
      simp [checkMaskCell,oddCell,gadgetPar,maskGrid,corners,h1,h2,h3,h4]
  · intro hc
    exact List.all_eq_true.mpr (fun i hi=>List.all_eq_true.mpr (fun j hj=>(he i j).mpr (hc i j)))
def innerMasks (ps:List XY) (ports:List Bool) (n:Nat) : List (List Bool) :=
    (allStates n).filter fun inner=>checkMask ps (ports++inner)
def listSignature (ps:List XY) (ports inner:Nat) : List Nat :=
    (allStates ports).map fun p=>(innerMasks ps p inner).length
set_option maxHeartbeats 8000000 in
theorem f_list_signature : listSignature gadgetF 4 6=[4,2,2,1,2,2,2,2,2,2,2,2,1,2,2,4] := by decide
theorem eq_list_signature : listSignature gadgetEQ3 3 2=[1,0,0,0,0,0,0,1] := by decide
#print axioms maskGrid_spin
#print axioms readSpin_left
#print axioms readSpin_right
#print axioms checkMask_iff
#print axioms f_list_signature
#print axioms eq_list_signature
end ParityKS


namespace ParityKS
def witnessTuples (ls:List (List α)) : List (List α) :=
    match ls with
    | []=>[[]]
    | l::r=>l.flatMap fun a=>(witnessTuples r).map fun u=>a::u
theorem flatMap_same_len (l:List α) (f:α→List β) (k:Nat) (h:∀a∈l,(f a).length=k) :
    (l.flatMap f).length=l.length*k := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    rw [List.flatMap_cons,List.length_append,h a (by simp),ih (fun b hb=>h b (by simp [hb]))]
    simp [Nat.add_mul,Nat.add_comm]
theorem witnessTuples_count (ls:List (List α)) :
    (witnessTuples ls).length=(ls.map List.length).prod := by
  induction ls with
  | nil=>rfl
  | cons l r ih=>
    unfold witnessTuples
    rw [flatMap_same_len l _ (witnessTuples r).length (by intro a ha; simp),ih]
    rfl
theorem witnessTuples_nodup (ls:List (List α)) (h:∀l∈ls,l.Nodup) :
    (witnessTuples ls).Nodup := by
  induction ls with
  | nil=>simp [witnessTuples]
  | cons l r ih=>
    change List.Pairwise (fun a b=>a≠b) (l.flatMap fun a=>(witnessTuples r).map (List.cons a))
    rw [List.pairwise_flatMap]
    refine ⟨?_,?_⟩
    · intro a ha
      rw [List.pairwise_map]
      exact (ih (fun l hl=>h l (by simp [hl]))).imp (fun h he=>h (List.cons.inj he).2)
    · apply (h l (by simp)).imp
      intro a b hn x hx y hy he
      obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hy
      exact hn (List.cons.inj he).1
def partitionWitnesses (keys:List α) (choices:α→List (List β)) :
    List (α×List β) := keys.flatMap fun k=>(witnessTuples (choices k)).map fun w=>(k,w)
theorem sum_lengths_flatMap (l:List α) (f:α→List β) :
    (l.flatMap f).length=(l.map fun a=>(f a).length).sum := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [List.flatMap_cons,List.length_append,ih]
theorem partitionWitnesses_count (keys:List α) (choices:α→List (List β)) :
   (partitionWitnesses keys choices).length=(keys.map fun k=>((choices k).map List.length).prod).sum := by
  unfold partitionWitnesses
  rw [sum_lengths_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  simp [witnessTuples_count]
theorem partitionWitnesses_nodup (keys:List α) (choices:α→List (List β))
    (hk:keys.Nodup) (hc:∀ k∈keys,∀ l∈choices k,l.Nodup) :
    (partitionWitnesses keys choices).Nodup := by
  change List.Pairwise (fun a b=>a≠b) _
  unfold partitionWitnesses
  rw [List.pairwise_flatMap]
  refine ⟨?_,?_⟩
  · intro k h
    rw [List.pairwise_map]
    exact (witnessTuples_nodup _ (hc k h)).imp (fun h e=>h (congrArg Prod.snd e))
  · apply hk.imp
    intro a b hn x hx y hy he
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hy
    exact hn (congrArg Prod.fst he)
#print axioms partitionWitnesses_count
#print axioms partitionWitnesses_nodup
end ParityKS


namespace ParityKS
theorem roster_partition_count (P:Nat→Nat→Bool) (X Y:Nat)
    (keys:List α) (choices:α→List (List β))
    [DecidableEq α] [DecidableEq β]
    (hk:keys.Nodup) (hc:∀ k∈keys,∀ l∈choices k,l.Nodup)
    (encode:List Bool→α×List β) (decode:α×List β→List Bool)
    (he:∀ b∈goodMasks P X Y, encode b∈partitionWitnesses keys choices)
    (hd:∀ w∈partitionWitnesses keys choices,decode w∈goodMasks P X Y)
    (hleft:∀ b∈goodMasks P X Y,decode (encode b)=b)
    (hright:∀ w∈partitionWitnesses keys choices,encode (decode w)=w) :
    (goodMasks P X Y).length=(keys.map fun k=>((choices k).map List.length).prod).sum := by
  have hn:((goodMasks P X Y).map encode).Nodup := by
    change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    apply (goodMasks_nodup P X Y).imp_of_mem
    intro a b ha hb hn he
    exact hn (by rw [←hleft a ha,←hleft b hb,he])
  have hperm:((goodMasks P X Y).map encode).Perm (partitionWitnesses keys choices) := by
    rw [List.perm_iff_count]
    intro w
    rw [hn.count,(partitionWitnesses_nodup keys choices hk hc).count]
    have hm:w∈(goodMasks P X Y).map encode ↔ w∈partitionWitnesses keys choices := by
      constructor
      · intro h
        obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
        exact he b hb
      · intro h
        exact List.mem_map.mpr ⟨decode w,hd w h,hright w h⟩
    simp [hm]
  have hl:=hperm.length_eq
  rw [List.length_map,partitionWitnesses_count] at hl
  exact hl
#print axioms roster_partition_count
end ParityKS


namespace ParityKS
structure Ref where
  root : XY
  neg : Bool
deriving DecidableEq
def evalRef (Z:Grid) (r:Ref) : Int := if r.neg then -Z r.root.1 r.root.2 else Z r.root.1 r.root.2
def RefValid (P:Nat→Nat→Bool) (R:XY→Ref) (roster:List (List XY)) : Prop :=
    ∀ i j,P i j=true→
      ∃ l:List XY,∃ k:Nat,∃ hk:k<l.length,
        l[0]=(R (i,j)).root ∧ l[k]=(i,j) ∧
        (R (i,j)).neg=decide (k%2≠0) ∧ ∀ c∈adjacentPairs l,c∈roster
theorem ref_valid_eval (P:Nat→Nat→Bool) (Z:Grid) (R:XY→Ref) (roster:List (List XY))
    (hv:RefValid P R roster) (hc:∀c∈roster,constraint Z c) (i j:Nat) (hp:P i j=true) :
    Z i j=evalRef Z (R (i,j)) := by
  obtain ⟨l,k,hk,hroot,hend,hneg,hpath⟩:=hv i j hp
  have h:=wire_spin_value Z l (fun c hc'=>hc c (hpath c hc')) k hk
  rw [hend,hroot] at h
  unfold evalRef
  rw [hneg]
  by_cases hk':k%2=0 <;> simp [hk'] at h ⊢ <;> exact h
def refRender (P:Nat→Nat→Bool) (R:XY→Ref) (V:Grid) : Grid :=
    fun i j=>if P i j then evalRef V (R (i,j)) else 0
theorem render_recover (P:Nat→Nat→Bool) (Z:Grid) (R:XY→Ref) (roster:List (List XY))
    (hs:spin P Z) (hv:RefValid P R roster) (hc:∀c∈roster,constraint Z c) :
    refRender P R Z=Z := by
  funext i j
  cases hp:P i j
  · simp [refRender,hp,spin_false hs i j hp]
  · simp [refRender,hp,ref_valid_eval P Z R roster hv hc i j hp]
theorem render_root (P:Nat→Nat→Bool) (R:XY→Ref) (V:Grid) (p:XY)
    (hp:P p.1 p.2=true) (hr:R p=⟨p,false⟩) :
    refRender P R V p.1 p.2=V p.1 p.2 := by
  obtain ⟨i,j⟩:=p
  simp [refRender,hp,hr,evalRef]
theorem render_spin (P:Nat→Nat→Bool) (R:XY→Ref) (V:Grid)
    (hv:∀ i j,P i j=true→V (R (i,j)).root.1 (R (i,j)).root.2=1∨V (R (i,j)).root.1 (R (i,j)).root.2= -1) :
    spin P (refRender P R V) := by
  intro i j
  cases hp:P i j
  · simp [refRender,hp]
  · have h:=hv i j hp
    unfold refRender evalRef
    simp only [hp,ite_true]
    split <;> rcases h with he|he <;> simp [he]
theorem render_wire (P:Nat→Nat→Bool) (R:XY→Ref) (V:Grid) (p q:XY)
    (hp:P p.1 p.2=true) (hq:P q.1 q.2=true)
    (hr:(R p).root=(R q).root) (hn:(R p).neg= !(R q).neg) :
    constraint (refRender P R V) [p,q] := by
  apply (two_constraint _ _ _).mpr
  obtain ⟨i,j⟩:=p
  obtain ⟨u,v⟩:=q
  simp [refRender,hp,hq,evalRef,hr,hn]
  cases (R (u,v)).neg <;> simp
#print axioms ref_valid_eval
#print axioms render_recover
#print axioms render_root
#print axioms render_spin
#print axioms render_wire
end ParityKS


namespace ParityKS
noncomputable def rootMasks (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) : List (List Bool) := by
  classical
  exact (allStates roots.length).filter fun b=>decide (localOK P (refRender P R (maskGrid roots b)))
theorem rootMasks_mem (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (b:List Bool) :
    b∈rootMasks P R roots ↔ b.length=roots.length ∧ localOK P (refRender P R (maskGrid roots b)) := by
  classical
  simp [rootMasks,allStates_mem]
theorem rootMasks_nodup (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) :
    (rootMasks P R roots).Nodup := by
  classical
  unfold rootMasks
  exact (allStates_nodup _).filter _
structure RootLayout (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY)) : Prop where
  nodup : roots.Nodup
  activeRoot : ∀ p∈roots,P p.1 p.2=true ∧ R p=⟨p,false⟩
  covered : ∀ i j,P i j=true→(R (i,j)).root∈roots
  wirePath : RefValid P R roster
  cover : ∀ i j,2≤(activeCorners P i j).length→∃ c∈roster,(activeCorners P i j).Perm c
  sound : ∀ c∈roster,∃ i j,(activeCorners P i j).Perm c
theorem root_mask_render_spin (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (b:List Bool) :
    spin P (refRender P R (maskGrid roots b)) := by
  apply render_spin
  intro i j hp
  have hh:=h.covered i j hp
  unfold maskGrid
  simp [hh]
theorem root_render_read (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (Z:Grid) (hs:spin P Z) (hl:localOK P Z) :
    refRender P R (maskGrid roots (readSpin roots Z))=Z := by
  have hc:∀ c∈roster,constraint Z c:=(layout_constraints P Z hs roster h.cover h.sound).mp hl
  have he:=render_recover P Z R roster hs h.wirePath hc
  funext i j
  cases hp:P i j
  · simp [refRender,hp,spin_false hs i j hp]
  · have hm:=h.covered i j hp
    have hr:=h.activeRoot _ hm
    have hsign:=hs (R (i,j)).root.1 (R (i,j)).root.2
    have hsign':Z (R (i,j)).root.1 (R (i,j)).root.2=1∨Z (R (i,j)).root.1 (R (i,j)).root.2= -1:=by simpa [hr.1] using hsign
    have hlook:=mask_lookup roots Z (R (i,j)).root hm hsign'
    have heval:=ref_valid_eval P Z R roster h.wirePath hc i j hp
    change maskGrid roots (readSpin roots Z) (R (i,j)).root.1 (R (i,j)).root.2=Z (R (i,j)).root.1 (R (i,j)).root.2 at hlook
    simp only [refRender,hp,ite_true,evalRef,hlook]
    exact heval.symm
theorem root_read_render (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (b:List Bool) (hb:b.length=roots.length) :
    readSpin roots (refRender P R (maskGrid roots b))=b := by
  calc
    _ = readSpin roots (maskGrid roots b) := by
      unfold readSpin
      apply List.map_congr_left
      intro p hp
      have hr:=h.activeRoot p hp
      rw [render_root P R _ p hr.1 hr.2]
    _ = b := readSpin_right roots b h.nodup hb
def rootEncode (P:Nat→Nat→Bool) (X Y:Nat) (roots:List XY) (b:List Bool) :=
    readSpin roots (flip (prefGrid (maskGrid (points P X Y) b)))
def rootDecode (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (b:List Bool) :=
    bitsFrom P (delta (flip (refRender P R (maskGrid roots b)))) X Y
theorem rootEncode_mem (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (hb:outerZero P X Y) (b:List Bool) (hm:b∈goodMasks P X Y) :
    rootEncode P X Y roots b∈rootMasks P R roots := by
  let Z:=spinOfMask P X Y hb b hm
  apply (rootMasks_mem _ _ _ _).mpr
  refine ⟨by simp [rootEncode,readSpin],?_⟩
  change localOK P (refRender P R (maskGrid roots (readSpin roots Z.1)))
  rw [root_render_read P R roots roster h Z.1 Z.2.1 Z.2.2]
  exact Z.2.2
theorem rootDecode_mem (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (hb:outerZero P X Y) (b:List Bool) (hm:b∈rootMasks P R roots) :
    rootDecode P X Y R roots b∈goodMasks P X Y :=
  maskOfSpin_mem P X Y hb ⟨refRender P R (maskGrid roots b),
    root_mask_render_spin P R roots roster h b,((rootMasks_mem _ _ _ _).mp hm).2⟩
theorem rootDecode_inverse (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (hb:outerZero P X Y) (b:List Bool) (hm:b∈goodMasks P X Y) :
    rootDecode P X Y R roots (rootEncode P X Y roots b)=b := by
  let Z:=spinOfMask P X Y hb b hm
  change bitsFrom P (delta (flip (refRender P R (maskGrid roots (readSpin roots Z.1))))) X Y=b
  rw [root_render_read P R roots roster h Z.1 Z.2.1 Z.2.2]
  exact mask_spin_left P X Y hb b hm
theorem rootEncode_inverse (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (hb:outerZero P X Y) (b:List Bool) (hm:b∈rootMasks P R roots) :
    rootEncode P X Y roots (rootDecode P X Y R roots b)=b := by
  let Z:SpinSol P:=⟨refRender P R (maskGrid roots b),
    root_mask_render_spin P R roots roster h b,((rootMasks_mem _ _ _ _).mp hm).2⟩
  have he:=mask_spin_right P X Y hb Z
  have hh:=congrArg Subtype.val he
  change flip (prefGrid (maskGrid (points P X Y) (rootDecode P X Y R roots b)))=Z.1 at hh
  unfold rootEncode
  rw [hh]
  exact root_read_render P R roots roster h b ((rootMasks_mem _ _ _ _).mp hm).1
#print axioms rootDecode_inverse
#print axioms rootEncode_inverse
end ParityKS

namespace ParityKS
theorem root_count_exact (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (h:RootLayout P R roots roster) (hb:outerZero P X Y) :
    (goodMasks P X Y).length=(rootMasks P R roots).length := by
  have hn:((goodMasks P X Y).map (rootEncode P X Y roots)).Nodup := by
    change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    apply (goodMasks_nodup P X Y).imp_of_mem
    intro a b ha hb' hn he
    exact hn (by rw [←rootDecode_inverse P X Y R roots roster h hb a ha,←rootDecode_inverse P X Y R roots roster h hb b hb',he])
  have hp:((goodMasks P X Y).map (rootEncode P X Y roots)).Perm (rootMasks P R roots) := by
    rw [List.perm_iff_count]
    intro b
    rw [hn.count,(rootMasks_nodup P R roots).count]
    have hm:b∈(goodMasks P X Y).map (rootEncode P X Y roots) ↔ b∈rootMasks P R roots := by
      constructor
      · intro h'
        obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h'
        exact rootEncode_mem P X Y R roots roster h hb a ha
      · intro h'
        exact List.mem_map.mpr ⟨rootDecode P X Y R roots b,rootDecode_mem P X Y R roots roster h hb b h',rootEncode_inverse P X Y R roots roster h hb b h'⟩
    simp [hm]
  simpa using hp.length_eq
#print axioms root_count_exact
end ParityKS


namespace ParityKS
def splitBlocks (n k:Nat) (l:List α) : List (List α) :=
  match k with
  | 0=>[]
  | k+1=>l.take n::splitBlocks n k (l.drop n)
theorem splitBlocks_length (n k:Nat) (l:List α) : (splitBlocks n k l).length=k := by
  induction k generalizing l with
  | zero=>rfl
  | succ k ih=>simp [splitBlocks,ih]
theorem splitBlocks_join (n k:Nat) (l:List α) (h:l.length=n*k) :
    (splitBlocks n k l).flatten=l := by
  induction k generalizing l with
  | zero=>simp [splitBlocks] at h ⊢; exact h
  | succ k ih=>
    have hd:(l.drop n).length=n*k:=by simp [List.length_drop,Nat.mul_succ] at *; omega
    simp [splitBlocks,ih _ hd,List.take_append_drop]
theorem splitBlocks_flatten (n:Nat) (ls:List (List α)) (h:∀ l∈ls,l.length=n) :
    splitBlocks n ls.length ls.flatten=ls := by
  induction ls with
  | nil=>rfl
  | cons l ls ih=>
    have hl:l.length=n:=h l (by simp)
    have hrest:∀ u∈ls,u.length=n:=fun u hu=>h u (by simp [hu])
    simp [splitBlocks,List.flatten_cons,←hl]
    simpa [hl] using ih hrest
#print axioms splitBlocks_join
#print axioms splitBlocks_flatten
end ParityKS


namespace ParityKS
def witnessMatches (w:List α) (choices:List (List α)) : Prop :=
  match w,choices with
  | [],[]=>True
  | a::r,l::ls=>a∈l ∧ witnessMatches r ls
  | _,_=>False
theorem witnessTuples_mem (w:List α) (choices:List (List α)) :
    w∈witnessTuples choices ↔ witnessMatches w choices := by
  induction choices generalizing w with
  | nil=>cases w <;> simp [witnessTuples,witnessMatches]
  | cons l ls ih=>
    cases w with
    | nil=>simp [witnessTuples,witnessMatches,List.mem_flatMap,List.mem_map]
    | cons a r=>simp [witnessTuples,witnessMatches,List.mem_flatMap,List.mem_map,ih]
theorem matches_lengths (w:List (List α)) (choices:List (List (List α))) (n:Nat)
    (hm:witnessMatches w choices) (hl:∀ l∈choices,∀ a∈l,a.length=n) :
    w.length=choices.length ∧ ∀ a∈w,a.length=n := by
  induction choices generalizing w with
  | nil=>cases w <;> simp_all [witnessMatches]
  | cons l ls ih=>
    cases w with
    | nil=>simp [witnessMatches] at hm
    | cons a r=>
      have ha:=hm.1
      have hr:=ih r hm.2 (fun l' hl'=>hl l' (by simp [hl']))
      simp only [List.length_cons]
      refine ⟨by rw [hr.1],?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with he|he
      · rw [he]
        exact hl l (by simp) a ha
      · exact hr.2 b he
#print axioms witnessTuples_mem
#print axioms matches_lengths
end ParityKS

namespace ParityKS
theorem partitionWitnesses_mem (keys:List α) (choices:α→List (List β)) (p:α×List β) :
    p∈partitionWitnesses keys choices ↔ p.1∈keys ∧ witnessMatches p.2 (choices p.1) := by
  obtain ⟨k,w⟩:=p
  simp [partitionWitnesses,List.mem_flatMap,List.mem_map,witnessTuples_mem]
theorem flatten_blocks_length (w:List (List α)) (n:Nat) (h:∀ a∈w,a.length=n) :
    w.flatten.length=n*w.length := by
  induction w with
  | nil=>rfl
  | cons a w ih=>
    have ha:=h a (by simp)
    have hw:=ih (fun a ha=>h a (by simp [ha]))
    simp [List.flatten_cons,ha,hw,Nat.mul_succ,Nat.add_comm]
theorem decode_blocks_encode (n v k:Nat) (b:List α) (h:b.length=v+n*k) :
    b.take v++(splitBlocks n k (b.drop v)).flatten=b := by
  have hl:(b.drop v).length=n*k:=by simp [List.length_drop,h]
  rw [splitBlocks_join n k _ hl]
  exact List.take_append_drop _ _
theorem encode_blocks_decode (n v k:Nat) (a:List α) (w:List (List α))
    (ha:a.length=v) (hw:w.length=k) (hl:∀ r∈w,r.length=n) :
    (a++w.flatten).take v=a ∧ splitBlocks n k ((a++w.flatten).drop v)=w := by
  constructor
  · simp [←ha]
  · rw [←ha,←hw]
    simp
    exact splitBlocks_flatten n w hl
#print axioms partitionWitnesses_mem
#print axioms decode_blocks_encode
#print axioms encode_blocks_decode
end ParityKS


namespace ParityKS
def pullGrid (ps:List XY) (f:XY→XY) (Z:Grid) : Grid :=
  fun i j=>if (i,j)∈ps then Z (f (i,j)).1 (f (i,j)).2 else 0
theorem pull_constraint (ps:List XY) (f:XY→XY) (Z:Grid) (c:List XY)
    (hc:∀ p∈c,p∈ps) :
    constraint (pullGrid ps f Z) c ↔ constraint Z (c.map f) := by
  have he:spinSum (pullGrid ps f Z) c=spinSum Z (c.map f) := by
    unfold spinSum
    rw [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    simp [pullGrid,hc p hp]
  simp [constraint,he]
theorem gadget_pull_spin (ps:List XY) (f:XY→XY) (Z:Grid) (P:Nat→Nat→Bool)
    (hs:spin P Z) (hp:∀ p∈ps,P (f p).1 (f p).2=true) :
    spin (gadgetPar ps) (pullGrid ps f Z) := by
  intro i j
  by_cases h:(i,j)∈ps
  · have he:=hs (f (i,j)).1 (f (i,j)).2
    simpa [gadgetPar,pullGrid,h,hp (i,j) h] using he
  · simp [gadgetPar,pullGrid,h]
theorem pull_roster_iff (ps:List XY) (f:XY→XY) (Z:Grid) (P:Nat→Nat→Bool)
    (hs:spin P Z) (hp:∀ p∈ps,P (f p).1 (f p).2=true)
    (roster:List (List XY))
    (cover:∀i j,2≤(activeCorners (gadgetPar ps) i j).length→∃ c∈roster,(activeCorners (gadgetPar ps) i j).Perm c)
    (sound:∀ c∈roster,∃i j,(activeCorners (gadgetPar ps) i j).Perm c) :
    localOK (gadgetPar ps) (pullGrid ps f Z) ↔ ∀ c∈roster,constraint Z (c.map f) := by
  rw [layout_constraints _ _ (gadget_pull_spin ps f Z P hs hp) _ cover sound]
  have hsub:∀ c∈roster,∀ p∈c,p∈ps := by
    intro c hc p hp'
    obtain ⟨i,j,he⟩:=sound c hc
    have ha:p∈activeCorners (gadgetPar ps) i j:=he.mem_iff.mpr hp'
    have hh: gadgetPar ps p.1 p.2=true:=(List.mem_filter.mp ha).2
    simpa [gadgetPar] using hh
  constructor <;> intro h c hc
  · exact (pull_constraint ps f Z c (hsub c hc)).mp (h c hc)
  · exact (pull_constraint ps f Z c (hsub c hc)).mpr (h c hc)
#print axioms pull_roster_iff
end ParityKS

namespace ParityKS
def factorChoices (ports:List (List Nat)) (key:List Bool) : List (List (List Bool)) :=
    ports.map fun ix=>innerMasks gadgetF (ix.map fun i=>(key[i]?).getD false) 6
def cspValue (v:Nat) (ports:List (List Nat)) : Nat :=
    ((allStates v).map fun key=>((factorChoices ports key).map List.length).prod).sum
theorem factorChoices_length (ports:List (List Nat)) (key:List Bool) : (factorChoices ports key).length=ports.length := by simp [factorChoices]
theorem factorChoices_witness_length (ports:List (List Nat)) (key:List Bool) :
    ∀ l∈factorChoices ports key,∀ a∈l,a.length=6 := by
  intro l hl a ha
  obtain ⟨ix,hix,rfl⟩:=List.mem_map.mp hl
  exact (allStates_mem _ _).mp (List.mem_filter.mp ha).1
theorem factorChoices_nodup (ports:List (List Nat)) (key:List Bool) :
    ∀ l∈factorChoices ports key,l.Nodup := by
  intro l hl
  obtain ⟨ix,hix,rfl⟩:=List.mem_map.mp hl
  exact (allStates_nodup _).filter _
def factorEncode (v k:Nat) (b:List Bool) : List Bool×List (List Bool) :=
    (b.take v,splitBlocks 6 k (b.drop v))
def factorDecode (p:List Bool×List (List Bool)) : List Bool := p.1++p.2.flatten
theorem factorDecode_inverse (v k:Nat) (b:List Bool) (hb:b.length=v+6*k) :
    factorDecode (factorEncode v k b)=b :=
  decode_blocks_encode 6 v k b hb
theorem factorEncode_inverse (v:Nat) (ports:List (List Nat)) (p:List Bool×List (List Bool))
    (hp:p∈partitionWitnesses (allStates v) (factorChoices ports)) :
    factorEncode v ports.length (factorDecode p)=p := by
  have hm:=(partitionWitnesses_mem _ _ _).mp hp
  have hk:= (allStates_mem _ _).mp hm.1
  have hw:=matches_lengths p.2 _ 6 hm.2 (factorChoices_witness_length ports p.1)
  rw [factorChoices_length] at hw
  have he:=encode_blocks_decode 6 v ports.length p.1 p.2 hk hw.1 hw.2
  exact Prod.ext he.1 he.2
#print axioms factorEncode_inverse
end ParityKS

namespace ParityKS
theorem factorDecoded_len (v:Nat) (ports:List (List Nat)) (p:List Bool×List (List Bool))
    (hp:p∈partitionWitnesses (allStates v) (factorChoices ports)) :
    (factorDecode p).length=v+6*ports.length := by
  have hm:=(partitionWitnesses_mem _ _ _).mp hp
  have hk:= (allStates_mem _ _).mp hm.1
  have hw:=matches_lengths p.2 _ 6 hm.2 (factorChoices_witness_length ports p.1)
  rw [factorChoices_length] at hw
  simp [factorDecode,hk,flatten_blocks_length p.2 6 hw.2,hw.1]
theorem root_factor_count (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (v:Nat) (ports:List (List Nat))
    (hl:roots.length=v+6*ports.length)
    (hmatch:∀ b, b.length=roots.length →
       (b∈rootMasks P R roots ↔ factorEncode v ports.length b∈partitionWitnesses (allStates v) (factorChoices ports))) :
    (rootMasks P R roots).length=cspValue v ports := by
  have hn:((rootMasks P R roots).map (factorEncode v ports.length)).Nodup := by
    change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    apply (rootMasks_nodup P R roots).imp_of_mem
    intro a b ha hb hn he
    have ha':a.length=v+6*ports.length:=((rootMasks_mem _ _ _ _).mp ha).1.trans hl
    have hb':b.length=v+6*ports.length:=((rootMasks_mem _ _ _ _).mp hb).1.trans hl
    exact hn (by rw [←factorDecode_inverse v ports.length a ha',←factorDecode_inverse v ports.length b hb',he])
  have hp:((rootMasks P R roots).map (factorEncode v ports.length)).Perm
       (partitionWitnesses (allStates v) (factorChoices ports)) := by
    rw [List.perm_iff_count]
    intro p
    rw [hn.count,(partitionWitnesses_nodup _ _ (allStates_nodup v) (fun k _=>factorChoices_nodup ports k)).count]
    have hm:p∈(rootMasks P R roots).map (factorEncode v ports.length) ↔
        p∈partitionWitnesses (allStates v) (factorChoices ports) := by
      constructor
      · intro h
        obtain ⟨b,hb,rfl⟩:=List.mem_map.mp h
        exact (hmatch b ((rootMasks_mem _ _ _ _).mp hb).1).mp hb
      · intro h
        have he:=factorEncode_inverse v ports p h
        have hb:(factorDecode p).length=roots.length:=(factorDecoded_len v ports p h).trans hl.symm
        have hg:factorDecode p∈rootMasks P R roots:=(hmatch _ hb).mpr (he.symm ▸ h)
        exact List.mem_map.mpr ⟨factorDecode p,hg,he⟩
    simp [hm]
  have he:=hp.length_eq
  rw [List.length_map,partitionWitnesses_count] at he
  exact he
#print axioms root_factor_count
end ParityKS

namespace ParityKS
def localRoster (ps:List XY) : List (List XY) :=
    ((allCells 6 6).map fun p=>activeCorners (gadgetPar ps) p.1 p.2).filter fun c=>c.length≥2
theorem localRoster_cover (ps:List XY) (h:∀ p∈ps,p.1<6∧p.2<6) :
    ∀i j,2≤(activeCorners (gadgetPar ps) i j).length→∃ c∈localRoster ps,(activeCorners (gadgetPar ps) i j).Perm c := by
  intro i j hl
  have hbound:i<6∧j<6:=by
    apply Classical.byContradiction
    intro hc
    have hz (a b:Nat) (ho:6≤a∨6≤b) : gadgetPar ps a b=false:=by
      unfold gadgetPar
      by_cases hh:(a,b)∈ps
      · have hh':=h (a,b) hh
        simp at hh'
        omega
      · simpa using hh
    have ho:6≤i∨6≤j:=by omega
    have h1:=hz i j ho
    have h2:=hz (i+1) j (by omega)
    have h3:=hz i (j+1) (by omega)
    have h4:=hz (i+1) (j+1) (by omega)
    simp [activeCorners,cornerPoints,h1,h2,h3,h4] at hl
  refine ⟨activeCorners (gadgetPar ps) i j,?_,List.Perm.refl _⟩
  unfold localRoster
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(i,j),(cell_mem _ _ _).mpr hbound,rfl⟩,by simpa using hl⟩
theorem localRoster_sound (ps:List XY) :
    ∀ c∈localRoster ps,∃i j,(activeCorners (gadgetPar ps) i j).Perm c := by
  intro c hc
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp (List.mem_filter.mp hc).1
  exact ⟨p.1,p.2,List.Perm.refl _⟩
theorem fRoster_bounds : ∀ p∈gadgetF,p.1<6∧p.2<6 := by
  intro p hp
  have h:gadgetF.all (fun q=>decide (q.1<6∧q.2<6))=true:=by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)
theorem f_pull_iff (f:XY→XY) (Z:Grid) (P:Nat→Nat→Bool)
    (hs:spin P Z) (hp:∀ p∈gadgetF,P (f p).1 (f p).2=true) :
    localOK (gadgetPar gadgetF) (pullGrid gadgetF f Z) ↔
       ∀ c∈localRoster gadgetF,constraint Z (c.map f) :=
  pull_roster_iff gadgetF f Z P hs hp _ (localRoster_cover _ fRoster_bounds) (localRoster_sound _)
#print axioms f_pull_iff
end ParityKS

namespace ParityKS
def rootBit (b:List Bool) (i:Nat) : Int := if (b[i]?).getD false then 1 else -1
theorem root_mask_index (roots:List XY) (b:List Bool) (hn:roots.Nodup) (i:Nat) (hi:i<roots.length) :
    maskGrid roots b roots[i].1 roots[i].2=rootBit b i := by
  have hm:roots[i]∈roots:=List.getElem_mem hi
  have he:roots.idxOf roots[i]=i:=by
    exact (List.Nodup.getElem_inj hn).mp (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm))
  have hp:(roots[i].1,roots[i].2)=roots[i]:=by cases roots[i]; rfl
  simp [maskGrid,rootBit,hp,hm,he]
theorem root_render_index (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (b:List Bool)
    (hn:roots.Nodup) (p:XY) (hp:P p.1 p.2=true) (i:Nat) (hi:i<roots.length)
    (hr:R p=⟨roots[i],false⟩) :
    refRender P R (maskGrid roots b) p.1 p.2=rootBit b i := by
  obtain ⟨x,y⟩:=p
  simp [refRender,evalRef,hp,hr,root_mask_index roots b hn i hi]
#print axioms root_render_index
end ParityKS

namespace ParityKS
def gadgetIndices (v g:Nat) (ix:List Nat) : List Nat := ix++(List.range 6).map fun j=>v+6*g+j
def extractGadget (v g:Nat) (ix:List Nat) (b:List Bool) : List Bool :=
    (gadgetIndices v g ix).map (fun i=>(b[i]?).getD false)
theorem gadgetIndices_len (v g:Nat) (ix:List Nat) (h:ix.length=4) :
    (gadgetIndices v g ix).length=gadgetF.length := by simp [gadgetIndices,h,gadgetF]
theorem gadgetIndices_bound (v k g:Nat) (ix:List Nat) (hg:g<k) (hi:∀i∈ix,i<v) :
    ∀ i∈gadgetIndices v g ix,i<v+6*k := by
  intro i hm
  unfold gadgetIndices at hm
  rcases List.mem_append.mp hm with ha|ha
  · have hh:=hi i ha
    omega
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ha
    have hj':=List.mem_range.mp hj
    omega
theorem extractGadget_length (v g:Nat) (ix:List Nat) (h:ix.length=4) (b:List Bool) :
    (extractGadget v g ix b).length=gadgetF.length := by simp [extractGadget,gadgetIndices_len v g ix h]
#print axioms gadgetIndices_bound
end ParityKS

namespace ParityKS
theorem gadget_render_eq (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (b:List Bool)
    (hn:roots.Nodup) (v k g:Nat) (ix:List Nat) (f:XY→XY)
    (hl:roots.length=v+6*k) (hg:g<k) (hix:ix.length=4) (hiv:∀ i∈ix,i<v)
    (hp:∀ p∈gadgetF,P (f p).1 (f p).2=true)
    (href:∀ p∈gadgetF,
        let j:=(gadgetIndices v g ix)[gadgetF.idxOf p]?.getD 0
        R (f p)=⟨roots[j]?.getD (0,0),false⟩) :
    pullGrid gadgetF f (refRender P R (maskGrid roots b))=maskGrid gadgetF (extractGadget v g ix b) := by
  funext i j
  let p:XY:=(i,j)
  by_cases hm:p∈gadgetF
  · have hi:gadgetF.idxOf p<gadgetF.length:=List.idxOf_lt_length_iff.mpr hm
    have hi':gadgetF.idxOf p<(gadgetIndices v g ix).length:=by rw [gadgetIndices_len v g ix hix]; exact hi
    let r:Nat:=(gadgetIndices v g ix)[gadgetF.idxOf p]
    have hr:r∈gadgetIndices v g ix:=List.getElem_mem hi'
    have hbound:r<roots.length:=by rw [hl]; exact gadgetIndices_bound v k g ix hg hiv r hr
    have hh:=href p hm
    simp only [List.getElem?_eq_getElem hi',Option.getD_some] at hh
    change R (f p)=⟨roots[r]?.getD (0,0),false⟩ at hh
    rw [List.getElem?_eq_getElem hbound] at hh
    have hroot: R (f p)=⟨roots[r],false⟩:=hh
    have hval:=root_render_index P R roots b hn (f p) (hp p hm) r hbound hroot
    change pullGrid gadgetF f (refRender P R (maskGrid roots b)) p.1 p.2 =
      maskGrid gadgetF (extractGadget v g ix b) p.1 p.2
    have hpr:(p.1,p.2)=p:=by cases p; rfl
    simp only [pullGrid,maskGrid,hpr,hm,ite_true,hval,extractGadget,List.getElem?_map,List.getElem?_eq_getElem hi',Option.map_some,Option.getD_some]
    rfl
  · simp [pullGrid,maskGrid,show (i,j)∉gadgetF from hm]
#print axioms gadget_render_eq
end ParityKS

namespace ParityKS
theorem splitBlocks_nth (n k g:Nat) (l:List α) (hg:g<k) :
    (splitBlocks n k l)[g]?=some ((l.drop (n*g)).take n) := by
  induction k generalizing g l with
  | zero=>omega
  | succ k ih=>
    cases g with
    | zero=>simp [splitBlocks]
    | succ g=>
      have he:=ih g (l.drop n) (by omega)
      simp [splitBlocks,he,List.drop_drop,Nat.mul_succ,Nat.add_comm]
theorem inner_extract (v g:Nat) (b:List Bool) (hb:v+6*g+6≤b.length) :
    ((List.range 6).map fun j=>(b[v+6*g+j]?).getD false)=
      (b.drop (v+6*g)).take 6 := by
  apply List.ext_getElem
  · simp [List.length_take,List.length_drop]; omega
  · intro i hi hj
    have hi':i<6:=by simpa using hi
    simp only [List.getElem_map,List.getElem_range]
    have h1:v+6*g+i<b.length:=by omega
    rw [List.getElem?_eq_getElem h1]
    simp [List.getElem_take,List.getElem_drop]
theorem port_extract (v:Nat) (ix:List Nat) (b:List Bool) (h:∀ i∈ix,i<v) :
    (ix.map fun i=>(b[i]?).getD false)=(ix.map fun i=>((b.take v)[i]?).getD false) := by
  apply List.map_congr_left
  intro i hi
  simp [h i hi]
theorem extractGadget_eq (v k g:Nat) (ix:List Nat) (b:List Bool) (hg:g<k)
    (h:∀i∈ix,i<v) (hb:b.length=v+6*k) :
    extractGadget v g ix b=
      (ix.map fun i=>((b.take v)[i]?).getD false)++
      ((splitBlocks 6 k (b.drop v))[g]?).getD [] := by
  unfold extractGadget gadgetIndices
  rw [List.map_append,List.map_map,port_extract v ix b h,splitBlocks_nth 6 k g (b.drop v) hg]
  simp only [Option.getD_some,List.drop_drop]
  simpa [Function.comp_def] using inner_extract v g b (by omega)
#print axioms extractGadget_eq
end ParityKS

namespace ParityKS
theorem witnessMatches_nth (w:List α) (choices:List (List α)) (hl:w.length=choices.length) :
    witnessMatches w choices ↔ ∀ i:Nat,∀ hi:i<w.length,
      w[i]∈choices[i]'(by omega) := by
  induction choices generalizing w with
  | nil=>have he:w=[]:=List.length_eq_zero_iff.mp (by simpa using hl); subst w; simp [witnessMatches]
  | cons c cs ih=>
    cases w with
    | nil=>simp at hl
    | cons a ws=>
      have hlen:ws.length=cs.length:=by simpa using hl
      constructor
      · intro h i hi
        cases i with
        | zero=>exact h.1
        | succ i=>exact (ih ws hlen).mp h.2 i (by simpa using hi)
      · intro h
        refine ⟨h 0 (by simp),?_⟩
        apply (ih ws hlen).mpr
        intro i hi
        exact h (i+1) (by simpa using hi)
#print axioms witnessMatches_nth
end ParityKS

namespace ParityKS
structure FactorGeometry (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (v:Nat) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) : Prop where
  rootLayout : RootLayout P R roots roster
  rootLength : roots.length=v+6*ports.length
  portCount : ∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4
  portBounds : ∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v
  placementActive : ∀ g<ports.length,∀ p∈gadgetF,P (place g p).1 (place g p).2=true
  placementRef : ∀ g:Nat,∀ hg:g<ports.length,∀ p∈gadgetF,
      let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
      R (place g p)=⟨roots[j]?.getD (0,0),false⟩
  wireOK : ∀ a∈wires,P a.1.1 a.1.2=true ∧ P a.2.1 a.2.2=true ∧
       (R a.1).root=(R a.2).root ∧ (R a.1).neg= !(R a.2).neg
  rosterExact : ∀ c,c∈roster ↔ (∃ a∈wires,c=[a.1,a.2]) ∨
       (∃ g<ports.length,∃ d∈localRoster gadgetF,c=d.map (place g))
theorem factor_geometry_check (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (v:Nat) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:FactorGeometry P R roots roster v ports place wires) (b:List Bool) :
    localOK P (refRender P R (maskGrid roots b)) ↔
       ∀ g:Nat,∀ hg:g<ports.length,checkMask gadgetF (extractGadget v g ports[g] b)=true := by
  let Z:=refRender P R (maskGrid roots b)
  have hs:spin P Z:=root_mask_render_spin P R roots roster h.rootLayout b
  have he (g:Nat) (hg:g<ports.length) :
      localOK (gadgetPar gadgetF) (pullGrid gadgetF (place g) Z) ↔
         checkMask gadgetF (extractGadget v g ports[g] b)=true := by
    rw [gadget_render_eq P R roots b h.rootLayout.nodup v ports.length g ports[g] (place g) h.rootLength hg
       (h.portCount g hg) (h.portBounds g hg) (h.placementActive g hg) (h.placementRef g hg)]
    exact (checkMask_iff gadgetF fRoster_bounds _).symm
  rw [layout_constraints P Z hs roster h.rootLayout.cover h.rootLayout.sound]
  constructor
  · intro hlocal g hg
    apply (he g hg).mp
    apply (f_pull_iff (place g) Z P hs (h.placementActive g hg)).mpr
    intro c hc
    exact hlocal _ ((h.rosterExact _).mpr (Or.inr ⟨g,hg,c,hc,rfl⟩))
  · intro hg c hc
    rcases (h.rosterExact c).mp hc with hw|hf
    · obtain ⟨a,ha,rfl⟩:=hw
      obtain ⟨h1,h2,h3,h4⟩:=h.wireOK a ha
      exact render_wire P R _ a.1 a.2 h1 h2 h3 h4
    · obtain ⟨g,hg',d,hd,rfl⟩:=hf
      exact (f_pull_iff (place g) Z P hs (h.placementActive g hg')).mp ((he g hg').mpr (hg g hg')) d hd
#print axioms factor_geometry_check
end ParityKS

namespace ParityKS
theorem factor_geometry_member (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (v:Nat) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:FactorGeometry P R roots roster v ports place wires) (b:List Bool) (hb:b.length=roots.length) :
    b∈rootMasks P R roots ↔ factorEncode v ports.length b∈partitionWitnesses (allStates v) (factorChoices ports) := by
  have hbl:=hb.trans h.rootLength
  let k:=ports.length
  let key:=b.take v
  let blocks:=splitBlocks 6 k (b.drop v)
  have hkey:key.length=v:=by simp [key,List.length_take,hbl]
  have hbLen:blocks.length=k:=splitBlocks_length _ _ _
  have hcLen:blocks.length=(factorChoices ports key).length:=by rw [hbLen,factorChoices_length]
  rw [partitionWitnesses_mem]
  change b∈rootMasks P R roots ↔ key∈allStates v ∧ witnessMatches blocks (factorChoices ports key)
  rw [allStates_mem,hkey,witnessMatches_nth _ _ hcLen,rootMasks_mem, factor_geometry_check P R roots roster v ports place wires h]
  simp only [hb,true_and]
  have he (g:Nat) (hg:g<k) :
      checkMask gadgetF (extractGadget v g ports[g] b)=true ↔
        blocks[g]'(by omega)∈(factorChoices ports key)[g]'(by rw [factorChoices_length]; exact hg) := by
    have hget:=splitBlocks_nth 6 k g (b.drop v) hg
    have hlen:g<blocks.length:=by omega
    change blocks[g]?=some (((b.drop v).drop (6*g)).take 6) at hget
    rw [List.getElem?_eq_getElem hlen,Option.some.injEq] at hget
    have hblock:(blocks[g]'hlen).length=6:=by rw [hget]; simp [List.length_take,List.length_drop,hbl]; omega
    rw [extractGadget_eq v k g ports[g] b hg (h.portBounds g hg) hbl]
    change checkMask gadgetF ((ports[g].map fun i=>(key[i]?).getD false)++(blocks[g]?).getD [])=true ↔ _
    rw [List.getElem?_eq_getElem hlen]
    simp only [Option.getD_some,factorChoices,List.getElem_map,innerMasks,List.mem_filter,allStates_mem,hblock,true_and]
  constructor
  · intro hf g hg
    exact (he g (by omega)).mp (hf g (by omega))
  · intro hf g hg
    exact (he g hg).mpr (hf g (by omega))
theorem certified_factor_count (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (v:Nat) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:FactorGeometry P R roots roster v ports place wires) (hb:outerZero P X Y) :
    (goodMasks P X Y).length=cspValue v ports := by
  rw [root_count_exact P X Y R roots roster h.rootLayout hb]
  exact root_factor_count P R roots v ports h.rootLength (factor_geometry_member P R roots roster v ports place wires h)
#print axioms certified_factor_count
end ParityKS

namespace ParityKS
def constantWitness : List Bool := [true,true,true,false,false,true]
theorem constantWitness_check : checkMask gadgetF ([false,false,false,false]++constantWitness)=true := by decide
theorem falsePortWord (v:Nat) (ix:List Nat) (h:ix.length=4) :
    (ix.map fun i=>((List.replicate v false)[i]?).getD false)=[false,false,false,false] := by
  have he:(ix.map fun i=>((List.replicate v false)[i]?).getD false)=ix.map (fun _=>false):=by
    apply List.map_congr_left
    intro i hi
    rw [List.getElem?_replicate]
    split <;> rfl
  rw [he]
  change ix.map (Function.const Nat false)=_
  rw [List.map_const,h]
  rfl
theorem factor_nonempty (v:Nat) (ports:List (List Nat))
    (hp:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4) :
    ∃ p, p∈partitionWitnesses (allStates v) (factorChoices ports) := by
  let key:=List.replicate v false
  let w:=List.replicate ports.length constantWitness
  refine ⟨(key,w),(partitionWitnesses_mem _ _ _).mpr ⟨(allStates_mem _ _).mpr (by simp [key]),?_⟩⟩
  have hl:w.length=(factorChoices ports key).length:=by simp [w,factorChoices_length]
  apply (witnessMatches_nth _ _ hl).mpr
  intro i hi
  have hip:i<ports.length:=by simpa [w] using hi
  simp only [w,List.getElem_replicate,factorChoices,List.getElem_map,innerMasks,List.mem_filter,allStates_mem]
  exact ⟨rfl,by rw [falsePortWord v ports[i] (hp i hip)]; exact constantWitness_check⟩
theorem certified_grid_observation (P:Nat→Nat→Bool) (X Y:Nat) (R:XY→Ref) (roots:List XY) (roster:List (List XY))
    (v:Nat) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:FactorGeometry P R roots roster v ports place wires) (hb:outerZero P X Y) :
    ∃ A:Grid,signedCell P A ∧ capOne (prefGrid A) := by
  obtain ⟨p,hp⟩:=factor_nonempty v ports h.portCount
  let b:=factorDecode p
  have hlen:b.length=roots.length:=(factorDecoded_len v ports p hp).trans h.rootLength.symm
  have hmem:b∈rootMasks P R roots:=by
    apply (factor_geometry_member P R roots roster v ports place wires h b hlen).mpr
    rw [show factorEncode v ports.length b=p from factorEncode_inverse v ports p hp]
    exact hp
  let a:=rootDecode P X Y R roots b
  have ha:=rootDecode_mem P X Y R roots roster h.rootLayout hb b hmem
  exact ⟨maskGrid (points P X Y) a,mask_signed P X Y a hb,((goodMasks_mem _ _ _ _).mp ha).2⟩
#print axioms certified_grid_observation
end ParityKS

namespace ParityBridge
open ParityKS PairPad
theorem certified_equal_count (P:Nat→Nat→Bool) (X Y N:Nat)
    (R:XY→Ref) (roots:List XY) (roster:List (List XY)) (v:Nat)
    (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:FactorGeometry P R roots roster v ports place wires) (hb:outerZero P X Y)
    (hx:X+3≤N) (hy:Y+3≤N) :
    let Q:=appendDummyP P X Y
    let m:=(points Q (X+3) (Y+3)).length
    let p:=m/2
    let a:=padNum N
    let pop:=fixedConfigs m N p
    ∃ A:Grid, signedCell P A ∧ capOne (prefGrid A) ∧
    let obs:=obsCfg P A X Y N
    let l:=cfgEvents Q (X+3) (Y+3) N obs
    2*p=m ∧ obs∈pop ∧ anchorCapK 2 l ∧ ¬anchorCap l ∧
    pop.length=pascalChoose (m+2*a) (p+a) ∧
    (cfgTail Q (X+3) (Y+3) N p).length+2*(cspValue v ports)*2^a=pop.length ∧
    (∀ q∈pop,(cfgBits q).length=m+2*a ∧ (cfgBits q).count true=p+a ∧
         (cfgEvents Q (X+3) (Y+3) N q).map posBit=cfgBits q ∧
         (cfgEvents Q (X+3) (Y+3) N q).map xyEvent=l.map xyEvent) ∧
    (∀ q∈pop,∀ r∈pop,cfgBits q=cfgBits r→q=r) ∧
    (∀ b∈fixedLabels (m+2*a) (p+a),∃ q∈pop,cfgBits q=b) := by
  intro Q m p a pop
  obtain ⟨A,hs,hc⟩:=certified_grid_observation P X Y R roots roster v ports place wires h hb
  refine ⟨A,hs,hc,?_⟩
  have he:=equalPaddedKernel P A X Y N hb hs hc hx hy
  rw [certified_factor_count P X Y R roots roster v ports place wires h hb] at he
  exact he
#print axioms certified_equal_count
end ParityBridge


namespace ParityKS
def closeXY (p q:XY) : Prop := p.1≤q.1+1 ∧ q.1≤p.1+1 ∧ p.2≤q.2+1 ∧ q.2≤p.2+1
theorem corner_mem_iff (p:XY) (i j:Nat) :
    p∈cornerPoints i j ↔ (p.1=i∨p.1=i+1)∧(p.2=j∨p.2=j+1) := by
  obtain ⟨a,b⟩:=p
  simp [cornerPoints,Prod.mk.injEq]
  omega
theorem corner_close (p q:XY) (i j:Nat) (hp:p∈cornerPoints i j) (hq:q∈cornerPoints i j) :
    closeXY p q := by
  have h1:=(corner_mem_iff p i j).mp hp
  have h2:=(corner_mem_iff q i j).mp hq
  unfold closeXY
  omega
theorem close_cell (p q:XY) (h:closeXY p q) :
    ∃ i j,p∈cornerPoints i j ∧ q∈cornerPoints i j := by
  refine ⟨min p.1 q.1,min p.2 q.2,?_,?_⟩ <;> rw [corner_mem_iff] <;> unfold closeXY at h <;> omega
theorem activeCorners_nodup (P:Nat→Nat→Bool) (i j:Nat) : (activeCorners P i j).Nodup := by
  unfold activeCorners
  exact (show (cornerPoints i j).Nodup from by simp [cornerPoints]).filter _
theorem activeCorners_mem (P:Nat→Nat→Bool) (i j:Nat) (p:XY) :
    p∈activeCorners P i j ↔ p∈cornerPoints i j ∧ P p.1 p.2=true := by
  exact List.mem_filter
theorem roster_wire_pair (P:Nat→Nat→Bool) (p q:XY)
    (hp:P p.1 p.2=true) (hq:P q.1 q.2=true) (hn:p≠q) (hc:closeXY p q)
    (hiso:∀ r,P r.1 r.2=true→closeXY p r→closeXY q r→r=p∨r=q) :
    ∃ i j,(activeCorners P i j).Perm [p,q] := by
  obtain ⟨i,j,h1,h2⟩:=close_cell p q hc
  have hp':p∈activeCorners P i j:=(activeCorners_mem _ _ _ _).mpr ⟨h1,hp⟩
  have hq':q∈activeCorners P i j:=(activeCorners_mem _ _ _ _).mpr ⟨h2,hq⟩
  have hm (r:XY):r∈activeCorners P i j ↔ r∈[p,q] := by
    constructor
    · intro hr
      obtain ⟨hr1,hr2⟩:=(activeCorners_mem _ _ _ _).mp hr
      have hh:=hiso r hr2 (corner_close p r i j h1 hr1) (corner_close q r i j h2 hr1)
      simpa using hh
    · intro hr
      simp at hr
      rcases hr with rfl|rfl <;> assumption
  refine ⟨i,j,?_⟩
  rw [List.perm_iff_count]
  intro r
  have hn2:([p,q]:List XY).Nodup:=by simp [hn]
  rw [(activeCorners_nodup _ _ _).count,hn2.count]
  simp [hm]
#print axioms roster_wire_pair
end ParityKS

namespace ParityKS
def placed (place:Nat→XY→XY) (g:Nat) := gadgetF.map (place g)
def inBox (place:Nat→XY→XY) (g:Nat) (p:XY) : Prop := p∈placed place g
def boxPart (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g i j:Nat) : List XY :=
    (activeCorners P i j).filter fun p=>p∈placed place g
def assembledRoster (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) : List (List XY) :=
  (wires.map fun a=>[a.1,a.2]) ++ ((List.range ports.length).flatMap fun g=>(localRoster gadgetF).map fun d=>d.map (place g))
theorem assembled_mem (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) (c:List XY) :
    c∈assembledRoster ports place wires ↔ (∃ a∈wires,c=[a.1,a.2])∨
       (∃ g<ports.length,∃ d∈localRoster gadgetF,c=d.map (place g)) := by
  simp [assembledRoster,List.mem_flatMap,List.mem_map,eq_comm]
structure PairGeometry (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) : Prop where
  boxDisjoint : ∀ g h, g<ports.length→h<ports.length→g≠h→
      ∀ p∈placed place g,p∉placed place h
  pairsCover : ∀ p q, P p.1 p.2=true→P q.1 q.2=true→p≠q→closeXY p q→
       ((p,q)∈wires∨(q,p)∈wires)∨∃ g<ports.length,p∈placed place g∧q∈placed place g
  wireSeparate : ∀ a∈wires, P a.1.1 a.1.2=true ∧ P a.2.1 a.2.2=true ∧ a.1≠a.2 ∧ closeXY a.1 a.2 ∧
       (∀ r,P r.1 r.2=true→closeXY a.1 r→closeXY a.2 r→r=a.1∨r=a.2) ∧
       (∀ g<ports.length,¬(a.1∈placed place g∧a.2∈placed place g))
  boxCover : ∀ g<ports.length,∀ i j,2≤(boxPart P place g i j).length→
       ∃ d∈localRoster gadgetF,(boxPart P place g i j).Perm (d.map (place g))
  boxSound : ∀ g<ports.length,∀ d∈localRoster gadgetF,
       ∃ i j,(boxPart P place g i j).Perm (d.map (place g))
theorem active_subset_box (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:PairGeometry P ports place wires) (g i j:Nat) (hg:g<ports.length) (p q:XY) (hn:p≠q)
    (hp:p∈activeCorners P i j) (hq:q∈activeCorners P i j)
    (hpg:p∈placed place g) (hqg:q∈placed place g) :
    ∀ r∈activeCorners P i j,r∈placed place g := by
  intro r hr
  by_cases he:r=p
  · rwa [he]
  by_cases he':r=q
  · rwa [he']
  have hp1:=(activeCorners_mem _ _ _ _).mp hp
  have hq1:=(activeCorners_mem _ _ _ _).mp hq
  have hr1:=(activeCorners_mem _ _ _ _).mp hr
  have hpr:=corner_close p r i j hp1.1 hr1.1
  have hqr:=corner_close q r i j hq1.1 hr1.1
  have hpq:=corner_close p q i j hp1.1 hq1.1
  have hrq:=corner_close r q i j hr1.1 hq1.1
  rcases h.pairsCover p r hp1.2 hr1.2 (Ne.symm he) hpr with hw|⟨g',hg',hpg',hrg'⟩
  · rcases hw with hw|hw
    · have hw' := (h.wireSeparate (p,r) hw).2.2.2.2.1 q hq1.2 hpq hrq
      rcases hw' with heq|heq
      · exact False.elim (hn heq.symm)
      · exact False.elim (he' heq.symm)
    · have hw' := (h.wireSeparate (r,p) hw).2.2.2.2.1 q hq1.2 hrq hpq
      rcases hw' with heq|heq
      · exact False.elim (he' heq.symm)
      · exact False.elim (hn heq.symm)
  · by_cases hh:g=g'
    · simpa [hh] using hrg'
    · exact False.elim (h.boxDisjoint g g' hg hg' hh p hpg hpg')
#print axioms active_subset_box
end ParityKS

namespace ParityKS
theorem list_two_distinct (l:List α) (hn:l.Nodup) (hl:2≤l.length) :
    ∃ p∈l,∃ q∈l,p≠q := by
  cases l with
  | nil=>simp at hl
  | cons p l=>
    cases l with
    | nil=>simp at hl
    | cons q r=>
      have hp:=List.nodup_cons.mp hn
      have he:p≠q:=fun h=>hp.1 (by simp [h])
      exact ⟨p,by simp,q,by simp,he⟩
theorem boxPart_nodup (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g i j:Nat) :
    (boxPart P place g i j).Nodup :=
  (activeCorners_nodup P i j).filter _
theorem boxPart_mem (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g i j:Nat) (p:XY) :
    p∈boxPart P place g i j ↔ p∈activeCorners P i j∧p∈placed place g := by
  simp [boxPart]
theorem boxPart_eq (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g i j:Nat)
    (h:∀ r∈activeCorners P i j,r∈placed place g) :
    boxPart P place g i j=activeCorners P i j := by
  unfold boxPart
  apply List.filter_eq_self.mpr
  intro p hp
  exact decide_eq_true (h p hp)
theorem wire_cell_unique (P:Nat→Nat→Bool) (p q:XY) (i j:Nat)
    (hp:p∈activeCorners P i j) (hq:q∈activeCorners P i j) (hn:p≠q)
    (hiso:∀ r,P r.1 r.2=true→closeXY p r→closeXY q r→r=p∨r=q) :
    (activeCorners P i j).Perm [p,q] := by
  have h1:=(activeCorners_mem _ _ _ _).mp hp
  have h2:=(activeCorners_mem _ _ _ _).mp hq
  have hm (r:XY):r∈activeCorners P i j ↔ r∈[p,q] := by
    constructor
    · intro hr
      obtain ⟨hr1,hr2⟩:=(activeCorners_mem _ _ _ _).mp hr
      simpa using hiso r hr2 (corner_close p r i j h1.1 hr1) (corner_close q r i j h2.1 hr1)
    · intro hr
      simp at hr
      rcases hr with rfl|rfl <;> assumption
  rw [List.perm_iff_count]
  intro r
  have hn2:([p,q]:List XY).Nodup:=by simp [hn]
  rw [(activeCorners_nodup _ _ _).count,hn2.count]
  simp [hm]
theorem pair_geometry_cover (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:PairGeometry P ports place wires) :
    ∀ i j,2≤(activeCorners P i j).length→
       ∃ c∈assembledRoster ports place wires,(activeCorners P i j).Perm c := by
  intro i j hl
  obtain ⟨p,hp,q,hq,hn⟩:=list_two_distinct _ (activeCorners_nodup P i j) hl
  have hp1:=(activeCorners_mem _ _ _ _).mp hp
  have hq1:=(activeCorners_mem _ _ _ _).mp hq
  rcases h.pairsCover p q hp1.2 hq1.2 hn (corner_close p q i j hp1.1 hq1.1) with hw|⟨g,hg,hpg,hqg⟩
  · rcases hw with hw|hw
    · exact ⟨[p,q],(assembled_mem _ _ _ _).mpr (Or.inl ⟨(p,q),hw,rfl⟩),
        wire_cell_unique P p q i j hp hq hn (h.wireSeparate (p,q) hw).2.2.2.2.1⟩
    · exact ⟨[q,p],(assembled_mem _ _ _ _).mpr (Or.inl ⟨(q,p),hw,rfl⟩),
        wire_cell_unique P q p i j hq hp (Ne.symm hn) (h.wireSeparate (q,p) hw).2.2.2.2.1⟩
  · have he:=boxPart_eq P place g i j (active_subset_box P ports place wires h g i j hg p q hn hp hq hpg hqg)
    obtain ⟨d,hd,hp'⟩:=h.boxCover g hg i j (by rw [he]; exact hl)
    rw [he] at hp'
    exact ⟨d.map (place g),(assembled_mem _ _ _ _).mpr (Or.inr ⟨g,hg,d,hd,rfl⟩),hp'⟩
theorem localRoster_len (ps:List XY) (d:List XY) (hd:d∈localRoster ps) : 2≤d.length := by
  exact of_decide_eq_true (List.mem_filter.mp hd).2
theorem pair_geometry_sound (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:PairGeometry P ports place wires) :
    ∀ c∈assembledRoster ports place wires,∃ i j,(activeCorners P i j).Perm c := by
  intro c hc
  rcases (assembled_mem _ _ _ _).mp hc with ⟨a,ha,rfl⟩|⟨g,hg,d,hd,rfl⟩
  · obtain ⟨hp,hq,hn,hc,hi,_⟩:=h.wireSeparate a ha
    exact roster_wire_pair P a.1 a.2 hp hq hn hc hi
  · obtain ⟨i,j,he⟩:=h.boxSound g hg d hd
    have hl:2≤(boxPart P place g i j).length:=by rw [he.length_eq,List.length_map]; exact localRoster_len _ _ hd
    obtain ⟨p,hp,q,hq,hn⟩:=list_two_distinct _ (boxPart_nodup P place g i j) hl
    obtain ⟨hp',hpg⟩:=(boxPart_mem _ _ _ _ _ _).mp hp
    obtain ⟨hq',hqg⟩:=(boxPart_mem _ _ _ _ _ _).mp hq
    have heq:=boxPart_eq P place g i j (active_subset_box P ports place wires h g i j hg p q hn hp' hq' hpg hqg)
    rw [heq] at he
    exact ⟨i,j,he⟩
#print axioms pair_geometry_cover
#print axioms pair_geometry_sound
end ParityKS

namespace ParityKS
inductive QuarterTurn where | zero | one | two | three
deriving DecidableEq
def rotateAt (a b:Nat) (r:QuarterTurn) (p:XY) : XY :=
  match r with
  | .zero=>(a+p.1,b+p.2)
  | .one=>(a+p.2,b+(6-p.1))
  | .two=>(a+(6-p.1),b+(6-p.2))
  | .three=>(a+(6-p.2),b+p.1)
def rotateCell (a b:Nat) (r:QuarterTurn) (i j:Nat) : XY :=
  match r with
  | .zero=>(a+i,b+j)
  | .one=>(a+j,b+(5-i))
  | .two=>(a+(5-i),b+(5-j))
  | .three=>(a+(5-j),b+i)
theorem rotate_inj (a b:Nat) (r:QuarterTurn) (p q:XY)
    (hp:p.1≤6∧p.2≤6) (hq:q.1≤6∧q.2≤6) (he:rotateAt a b r p=rotateAt a b r q) : p=q := by
  obtain ⟨x,y⟩:=p
  obtain ⟨u,v⟩:=q
  cases r <;> simp [rotateAt,Prod.mk.injEq] at he hp hq ⊢ <;> omega
theorem rotate_corner_iff (a b:Nat) (r:QuarterTurn) (p:XY) (i j:Nat)
    (hp:p.1≤6∧p.2≤6) (hi:i<6) (hj:j<6) :
    rotateAt a b r p∈cornerPoints (rotateCell a b r i j).1 (rotateCell a b r i j).2 ↔ p∈cornerPoints i j := by
  rw [corner_mem_iff,corner_mem_iff]
  cases r <;> simp [rotateAt,rotateCell] <;> omega
theorem rotateCell_surj (a b:Nat) (r:QuarterTurn) (x y:Nat)
    (hx:a≤x∧x<a+6) (hy:b≤y∧y<b+6) :
    ∃ i j,i<6∧j<6∧rotateCell a b r i j=(x,y) := by
  cases r
  · exact ⟨x-a,y-b,by omega,by omega,by simp [rotateCell]; omega⟩
  · exact ⟨5-(y-b),x-a,by omega,by omega,by simp [rotateCell,Prod.mk.injEq]; omega⟩
  · exact ⟨5-(x-a),5-(y-b),by omega,by omega,by simp [rotateCell,Prod.mk.injEq]; omega⟩
  · exact ⟨y-b,5-(x-a),by omega,by omega,by simp [rotateCell,Prod.mk.injEq]; omega⟩
theorem rotate_f_inner_bounds (a b:Nat) (r:QuarterTurn) (p:XY) (hp:p∈gadgetF) :
    a+1≤(rotateAt a b r p).1 ∧ (rotateAt a b r p).1≤a+5 ∧
    b+1≤(rotateAt a b r p).2 ∧ (rotateAt a b r p).2≤b+5 := by
  have h:gadgetF.all (fun q=>decide (1≤q.1∧q.1≤5∧1≤q.2∧q.2≤5))=true:=by decide
  have hh:=of_decide_eq_true (List.all_eq_true.mp h p hp)
  cases r <;> simp [rotateAt] <;> omega
#print axioms rotate_corner_iff
#print axioms rotateCell_surj
end ParityKS


namespace ParityKS
theorem rotate_boxPart (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g a b:Nat) (r:QuarterTurn)
    (hplace:place g=rotateAt a b r) (ha:∀ p∈gadgetF,P (place g p).1 (place g p).2=true)
    (i j:Nat) (hi:i<6) (hj:j<6) :
    (boxPart P place g (rotateCell a b r i j).1 (rotateCell a b r i j).2).Perm
       ((activeCorners (gadgetPar gadgetF) i j).map (place g)) := by
  let l:=activeCorners (gadgetPar gadgetF) i j
  have hmem (p:XY) (hp:p∈l) : p∈gadgetF := by
    have hh:=((activeCorners_mem _ _ _ _).mp hp).2
    simpa [gadgetPar] using hh
  have hn:(l.map (place g)).Nodup := by
    change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    apply (activeCorners_nodup _ _ _).imp_of_mem
    intro p q hp hq hne he
    apply hne
    have hp':=fRoster_bounds p (hmem p hp)
    have hq':=fRoster_bounds q (hmem q hq)
    rw [hplace] at he
    exact rotate_inj a b r p q (by omega) (by omega) he
  have hm (p:XY) : p∈boxPart P place g (rotateCell a b r i j).1 (rotateCell a b r i j).2 ↔ p∈l.map (place g) := by
    constructor
    · intro hp
      obtain ⟨hac,hpl⟩:=(boxPart_mem _ _ _ _ _ _).mp hp
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hpl
      have hqB:=fRoster_bounds q hq
      have hco:=((activeCorners_mem _ _ _ _).mp hac).1
      rw [hplace] at hco
      have hco':q∈cornerPoints i j:=(rotate_corner_iff a b r q i j (by omega) hi hj).mp hco
      exact List.mem_map.mpr ⟨q,(activeCorners_mem _ _ _ _).mpr ⟨hco',by simpa [gadgetPar] using hq⟩,rfl⟩
    · intro hp
      obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      have hqB:=fRoster_bounds q (hmem q hq)
      have hco:=((activeCorners_mem _ _ _ _).mp hq).1
      have hco':rotateAt a b r q∈cornerPoints (rotateCell a b r i j).1 (rotateCell a b r i j).2:=
        (rotate_corner_iff a b r q i j (by omega) hi hj).mpr hco
      apply (boxPart_mem _ _ _ _ _ _).mpr
      exact ⟨(activeCorners_mem _ _ _ _).mpr ⟨by simpa [hplace] using hco',ha q (hmem q hq)⟩,
        List.mem_map.mpr ⟨q,hmem q hq,rfl⟩⟩
  rw [List.perm_iff_count]
  intro p
  rw [(boxPart_nodup _ _ _ _ _).count,hn.count]
  change (if p∈boxPart P place g (rotateCell a b r i j).1 (rotateCell a b r i j).2 then 1 else 0) = (if p∈l.map (place g) then 1 else 0)
  simp only [hm p]
theorem rotate_boxCover (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g a b:Nat) (r:QuarterTurn)
    (hplace:place g=rotateAt a b r) (ha:∀ p∈gadgetF,P (place g p).1 (place g p).2=true) :
    ∀ x y,2≤(boxPart P place g x y).length→∃ d∈localRoster gadgetF,(boxPart P place g x y).Perm (d.map (place g)) := by
  intro x y hl
  obtain ⟨p,hp,_,_,_⟩:=list_two_distinct _ (boxPart_nodup P place g x y) hl
  obtain ⟨hact,hpl⟩:=(boxPart_mem _ _ _ _ _ _).mp hp
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hpl
  have hh:=rotate_f_inner_bounds a b r q hq
  have hcor:= (corner_mem_iff _ _ _).mp ((activeCorners_mem _ _ _ _).mp hact).1
  rw [hplace] at hcor
  obtain ⟨i,j,hi,hj,he⟩:=rotateCell_surj a b r x y (by omega) (by omega)
  have hh':=(rotate_boxPart P place g a b r hplace ha i j hi hj)
  rw [he] at hh'
  have ht:2≤(activeCorners (gadgetPar gadgetF) i j).length:=by rw [hh'.length_eq,List.length_map] at hl; exact hl
  obtain ⟨d,hd,hper⟩:=localRoster_cover gadgetF fRoster_bounds i j ht
  exact ⟨d,hd,hh'.trans (hper.map (place g))⟩
theorem rotate_boxSound (P:Nat→Nat→Bool) (place:Nat→XY→XY) (g a b:Nat) (r:QuarterTurn)
    (hplace:place g=rotateAt a b r) (ha:∀ p∈gadgetF,P (place g p).1 (place g p).2=true) :
    ∀ d∈localRoster gadgetF,∃ x y,(boxPart P place g x y).Perm (d.map (place g)) := by
  intro d hd
  obtain ⟨q,hq,hh⟩:=List.mem_map.mp (List.mem_filter.mp hd).1
  have hq':= (cell_mem _ _ _).mp hq
  have he:=rotate_boxPart P place g a b r hplace ha q.1 q.2 hq'.1 hq'.2
  rw [hh] at he
  exact ⟨(rotateCell a b r q.1 q.2).1,(rotateCell a b r q.1 q.2).2,he⟩
#print axioms rotate_boxCover
#print axioms rotate_boxSound
end ParityKS

namespace ParityKS
def InducedWire (l:List XY) : Prop :=
    l.Nodup ∧ ∀ i j:Nat,∀ hi:i<l.length,∀ hj:j<l.length,
      i<j→(closeXY l[i] l[j] ↔ j=i+1)
theorem close_symm (p q:XY) (h:closeXY p q) : closeXY q p := by unfold closeXY at *; omega
theorem wire_nonconsecutive (l:List XY) (h:InducedWire l) (i j:Nat) (hi:i<l.length) (hj:j<l.length)
    (hc:closeXY l[i] l[j]) : i=j∨i+1=j∨j+1=i := by
  by_cases he:i=j
  · exact Or.inl he
  · by_cases hh:i<j
    · exact Or.inr (Or.inl ((h.2 i j hi hj hh).mp hc).symm)
    · exact Or.inr (Or.inr ((h.2 j i hj hi (by omega)).mp (close_symm _ _ hc)).symm)
theorem wire_no_third (l:List XY) (h:InducedWire l) (i:Nat) (hi:i+1<l.length)
    (r:XY) (hr:r∈l) (hc:closeXY l[i] r) (hc':closeXY l[i+1] r) :
    r=l[i]∨r=l[i+1] := by
  obtain ⟨j,hj,hj'⟩:=List.getElem_of_mem hr
  rw [←hj'] at hc hc' ⊢
  have h1:=wire_nonconsecutive l h i j (by omega) hj hc
  have h2:=wire_nonconsecutive l h (i+1) j hi hj hc'
  have he:j=i∨j=i+1:=by omega
  rcases he with e|e
  · subst j; exact Or.inl rfl
  · subst j; exact Or.inr rfl
#print axioms wire_no_third
end ParityKS


namespace ParityKS
theorem pair_geometry_from_rotations (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY)
    (wires:List (XY×XY))
    (hdisj:∀ g h,g<ports.length→h<ports.length→g≠h→∀ p∈placed place g,p∉placed place h)
    (hpair:∀ p q,P p.1 p.2=true→P q.1 q.2=true→p≠q→closeXY p q→
       ((p,q)∈wires∨(q,p)∈wires)∨∃ g<ports.length,p∈placed place g∧q∈placed place g)
    (hw:∀ a∈wires,P a.1.1 a.1.2=true ∧ P a.2.1 a.2.2=true ∧ a.1≠a.2 ∧ closeXY a.1 a.2 ∧
       (∀ r,P r.1 r.2=true→closeXY a.1 r→closeXY a.2 r→r=a.1∨r=a.2) ∧
       (∀ g<ports.length,¬(a.1∈placed place g∧a.2∈placed place g)))
    (hr:∀ g<ports.length,∃ a b r,place g=rotateAt a b r)
    (ha:∀ g<ports.length,∀ p∈gadgetF,P (place g p).1 (place g p).2=true) :
    PairGeometry P ports place wires := by
  refine ⟨hdisj,hpair,hw,?_,?_⟩
  · intro g hg
    obtain ⟨a,b,r,he⟩:=hr g hg
    exact rotate_boxCover P place g a b r he (ha g hg)
  · intro g hg
    obtain ⟨a,b,r,he⟩:=hr g hg
    exact rotate_boxSound P place g a b r he (ha g hg)
theorem factor_geometry_from_pairs (P:Nat→Nat→Bool) (R:XY→Ref) (roots:List XY)
    (v:Nat) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (h:PairGeometry P ports place wires)
    (hn:roots.Nodup)
    (har:∀ p∈roots,P p.1 p.2=true ∧ R p=⟨p,false⟩)
    (hrc:∀ i j,P i j=true→(R (i,j)).root∈roots)
    (hpath:RefValid P R (assembledRoster ports place wires))
    (hlen:roots.length=v+6*ports.length)
    (hpc:∀ g:Nat,∀ hg:g<ports.length,ports[g].length=4)
    (hpb:∀ g:Nat,∀ hg:g<ports.length,∀ i∈ports[g],i<v)
    (ha:∀ g<ports.length,∀ p∈gadgetF,P (place g p).1 (place g p).2=true)
    (href:∀ g:Nat,∀ hg:g<ports.length,∀ p∈gadgetF,
       let j:=(gadgetIndices v g ports[g])[gadgetF.idxOf p]?.getD 0
       R (place g p)=⟨roots[j]?.getD (0,0),false⟩)
    (hw:∀ a∈wires,(R a.1).root=(R a.2).root ∧ (R a.1).neg= !(R a.2).neg) :
    FactorGeometry P R roots (assembledRoster ports place wires) v ports place wires := by
  refine ⟨⟨hn,har,hrc,hpath,pair_geometry_cover P ports place wires h,pair_geometry_sound P ports place wires h⟩,
     hlen,hpc,hpb,ha,href,?_,assembled_mem ports place wires⟩
  intro a ha'
  have hh:=h.wireSeparate a ha'
  exact ⟨hh.1,hh.2.1,hw a ha'⟩
#print axioms factor_geometry_from_pairs
end ParityKS


namespace ParityKS
structure Rect where
  loX:Nat
  hiX:Nat
  loY:Nat
  hiY:Nat
def Rect.valid (r:Rect) : Prop := r.loX≤r.hiX ∧ r.loY≤r.hiY
def Rect.contains (r:Rect) (p:XY) : Prop := r.loX≤p.1 ∧ p.1≤r.hiX ∧ r.loY≤p.2 ∧ p.2≤r.hiY
def Rect.separated (r s:Rect) : Prop :=
    r.hiX<s.loX∨s.hiX<r.loX∨r.hiY<s.loY∨s.hiY<r.loY
def Rect.disjoint (r s:Rect) : Prop := ∀ p, r.contains p→¬s.contains p
theorem rect_disjoint_sep (r s:Rect) (hr:r.valid) (hs:s.valid) (h:r.disjoint s) :
    r.separated s := by
  apply Classical.byContradiction
  intro hn
  let p:XY:=(max r.loX s.loX,max r.loY s.loY)
  have h1:r.contains p:=by unfold Rect.contains Rect.valid Rect.separated at *; dsimp [p]; omega
  have h2:s.contains p:=by unfold Rect.contains Rect.valid Rect.separated at *; dsimp [p]; omega
  exact h p h1 h2
def Rect.nearScaled (r:Rect) (scale margin:Nat) (p:XY) : Prop :=
    scale*r.loX≤p.1+margin ∧ p.1≤scale*r.hiX+margin ∧
    scale*r.loY≤p.2+margin ∧ p.2≤scale*r.hiY+margin
theorem scaled_rect_sep (r s:Rect) (p q:XY) (h:r.separated s)
    (hp:r.nearScaled 100 10 p) (hq:s.nearScaled 100 10 q) : ¬closeXY p q := by
  unfold Rect.separated Rect.nearScaled closeXY at *
  omega
theorem scaled_disjoint_safe (r s:Rect) (hr:r.valid) (hs:s.valid) (h:r.disjoint s) (p q:XY)
    (hp:r.nearScaled 100 10 p) (hq:s.nearScaled 100 10 q) : ¬closeXY p q :=
  scaled_rect_sep r s p q (rect_disjoint_sep r s hr hs h) hp hq
#print axioms scaled_disjoint_safe
end ParityKS

namespace ParityKS
theorem append_induced_wire (l r:List XY) (hl:InducedWire l) (hr:InducedWire r)
    (hd:∀ p∈l,∀ q∈r,p≠q)
    (hc:∀ i j:Nat,∀ hi:i<l.length,∀ hj:j<r.length,
       closeXY l[i] r[j] ↔ i+1=l.length∧j=0) :
    InducedWire (l++r) := by
  refine ⟨List.nodup_append.mpr ⟨hl.1,hr.1,hd⟩,?_⟩
  intro i j hi hj hij
  by_cases hjl:j<l.length
  · have hil:i<l.length:=by omega
    rw [List.getElem_append_left hil,List.getElem_append_left hjl]
    exact hl.2 i j hil hjl hij
  · by_cases hil:i<l.length
    · have hj':j-l.length<r.length:=by simp at hj; omega
      rw [List.getElem_append_left hil,List.getElem_append_right (by omega)]
      rw [hc i (j-l.length) hil hj']
      omega
    · have hi':i-l.length<r.length:=by simp at hi; omega
      have hj':j-l.length<r.length:=by simp at hj; omega
      rw [List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
      rw [hr.2 (i-l.length) (j-l.length) hi' hj' (by omega)]
      omega
#print axioms append_induced_wire
end ParityKS


namespace ParityKS
instance closeXYDecidable (p q:XY) : Decidable (closeXY p q) := by unfold closeXY; infer_instance
def checkInduced (l:List XY) : Bool :=
    decide l.Nodup &&
    (List.range l.length).all fun i=>(List.range l.length).all fun j=>
      if i<j then decide (closeXY (l[i]?.getD (0,0)) (l[j]?.getD (0,0))) == decide (j=i+1) else true
theorem checkInduced_sound (l:List XY) (h:checkInduced l=true) : InducedWire l := by
  unfold checkInduced at h
  have h1:=Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true h1.1,?_⟩
  intro i j hi hj hij
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp h1.2 i (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
  simp only [hij,ite_true,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at hh
  by_cases hp:closeXY l[i] l[j] <;> by_cases hq:j=i+1 <;> simp_all
def straightPatch : List XY := [(0,1),(1,1),(2,1),(3,1),(4,1),(5,1),(6,1)]
def detourPatch : List XY := [(0,1),(1,1),(2,2),(1,3),(2,4),(3,4),(4,3),(4,2),(5,1),(6,1)]
def turnPatch : List XY := [(0,0),(1,0),(2,0),(3,1),(3,2),(3,3)]
theorem straightPatch_induced : InducedWire straightPatch := checkInduced_sound _ (by decide)
theorem detourPatch_induced : InducedWire detourPatch := checkInduced_sound _ (by decide)
theorem turnPatch_induced : InducedWire turnPatch := checkInduced_sound _ (by decide)
theorem patch_parity_diff : (straightPatch.length-1)%2≠(detourPatch.length-1)%2 := by decide
theorem patch_endpoint : straightPatch.head?=detourPatch.head? ∧ straightPatch.getLast?=detourPatch.getLast? := by decide
#print axioms straightPatch_induced
#print axioms detourPatch_induced
#print axioms turnPatch_induced
end ParityKS

namespace ParityKS
def translateXY (x y:Nat) (p:XY) : XY := (x+p.1,y+p.2)
theorem translate_close (x y:Nat) (p q:XY) : closeXY (translateXY x y p) (translateXY x y q) ↔ closeXY p q := by
  simp [translateXY,closeXY] <;> omega
theorem translate_inj (x y:Nat) (p q:XY) (h:translateXY x y p=translateXY x y q) : p=q := by
  obtain ⟨a,b⟩:=p
  obtain ⟨c,d⟩:=q
  simp [translateXY,Prod.mk.injEq] at h ⊢
  omega
theorem translated_wire (x y:Nat) (l:List XY) (h:InducedWire l) :
    InducedWire (l.map (translateXY x y)) := by
  refine ⟨?_,?_⟩
  · change List.Pairwise (fun a b=>a≠b) _
    rw [List.pairwise_map]
    exact h.1.imp (fun hn he=>hn (translate_inj _ _ _ _ he))
  · intro i j hi hj hh
    simp only [List.length_map] at hi hj
    rw [List.getElem_map,List.getElem_map,translate_close]
    exact h.2 i j hi hj hh
def HorizontalPatch (l:List XY) (w:Nat) : Prop :=
    InducedWire l ∧
    l.head?=some (0,1) ∧ l.getLast?=some (w,1) ∧
    (∀ p∈l,p.1≤w ∧ (p.1=0→p=(0,1)) ∧ (p.1=w→p=(w,1)))
theorem straightPatch_interface : HorizontalPatch straightPatch 6 := by
  refine ⟨straightPatch_induced,rfl,rfl,?_⟩
  intro p hp
  simp [straightPatch] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem detourPatch_interface : HorizontalPatch detourPatch 6 := by
  refine ⟨detourPatch_induced,rfl,rfl,?_⟩
  intro p hp
  simp [detourPatch] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
#print axioms detourPatch_interface
end ParityKS


namespace ParityKS
def eastRun (x y n:Nat) : List XY := (List.range n).map fun t=>(x+t,y)
theorem east_run_induced (x y n:Nat) : InducedWire (eastRun x y n) := by
  constructor
  · change List.Pairwise (fun a b=>a≠b) _
    unfold eastRun
    rw [List.pairwise_map]
    exact List.nodup_range.imp (fun h he=>h (by have hh:=congrArg Prod.fst he; omega))
  · intro i j hi hj hij
    unfold eastRun at hi hj ⊢
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    unfold closeXY
    simp <;> omega
def northRun (x y n:Nat) : List XY := (List.range n).map fun t=>(x,y+t)
theorem north_run_induced (x y n:Nat) : InducedWire (northRun x y n) := by
  constructor
  · change List.Pairwise (fun a b=>a≠b) _
    unfold northRun
    rw [List.pairwise_map]
    exact List.nodup_range.imp (fun h he=>h (by have hh:=congrArg Prod.snd he; omega))
  · intro i j hi hj hij
    unfold northRun at hi hj ⊢
    rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range]
    unfold closeXY
    simp <;> omega
theorem close_rotateAt (a b:Nat) (r:QuarterTurn) (p q:XY)
    (hp:p.1≤6∧p.2≤6) (hq:q.1≤6∧q.2≤6) :
    closeXY (rotateAt a b r p) (rotateAt a b r q) ↔ closeXY p q := by
  cases r <;> simp [rotateAt,closeXY] <;> omega
#print axioms east_run_induced
#print axioms north_run_induced
#print axioms close_rotateAt
end ParityKS

namespace ParityKS
theorem patch_head_value (l:List XY) (w:Nat) (h:HorizontalPatch l w) (hn:0<l.length) :
    l[0]=(0,1) := by
  have hh:=h.2.1
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hn,Option.some.injEq] at hh
  exact hh
theorem patch_last_value (l:List XY) (w:Nat) (h:HorizontalPatch l w) (hn:0<l.length) :
    l[l.length-1]'(by omega)=(w,1) := by
  have hh:=h.2.2.1
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hh
  exact hh
theorem patch_left_extension (l:List XY) (w x y n:Nat) (h:HorizontalPatch l w) :
    InducedWire (eastRun x (y+1) n ++ l.map (translateXY (x+n) y)) := by
  apply append_induced_wire _ _ (east_run_induced _ _ _) (translated_wire _ _ _ h.1)
  · intro p hp q hq he
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hq
    have hi':i<n:=List.mem_range.mp hi
    have hh:=congrArg Prod.fst he
    simp [translateXY] at hh
    omega
  · intro i j hi hj
    have hi':i<n:=by simpa [eastRun] using hi
    have hj':j<l.length:=by simpa using hj
    have hpos:0<l.length:=by omega
    have hp:=h.2.2.2 l[j] (List.getElem_mem hj')
    simp only [eastRun,List.getElem_map,List.getElem_range,translateXY,List.length_map,List.length_range]
    constructor
    · intro hc
      unfold closeXY at hc
      simp at hc
      have he:l[j].1=0:=by omega
      have hpoint:=hp.2.1 he
      have hzero:=patch_head_value l w h hpos
      have hj0:j=0:=(List.Nodup.getElem_inj h.1.1).mp (hpoint.trans hzero.symm)
      exact ⟨by omega,hj0⟩
    · rintro ⟨hi0,rfl⟩
      rw [patch_head_value l w h hpos]
      unfold closeXY
      simp <;> omega
#print axioms patch_left_extension
end ParityKS

namespace ParityKS
theorem patch_right_extension (l:List XY) (w x y n:Nat) (h:HorizontalPatch l w) :
    InducedWire (l.map (translateXY x y) ++ eastRun (x+w+1) (y+1) n) := by
  apply append_induced_wire _ _ (translated_wire _ _ _ h.1) (east_run_induced _ _ _)
  · intro p hp q hq he
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hp
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hq
    have hbound: u.1≤w:=(h.2.2.2 u hu).1
    have hh:=congrArg Prod.fst he
    simp [translateXY] at hh
    omega
  · intro i j hi hj
    have hi':i<l.length:=by simpa using hi
    have hj':j<n:=by simpa [eastRun] using hj
    have hpos:0<l.length:=by omega
    have hp:=h.2.2.2 l[i] (List.getElem_mem hi')
    simp only [eastRun,List.getElem_map,List.getElem_range,translateXY,List.length_map]
    constructor
    · intro hc
      unfold closeXY at hc
      simp at hc
      have he:l[i].1=w:=by omega
      have hpoint:=hp.2.2 he
      have hlast:=patch_last_value l w h hpos
      have hi0:i=l.length-1:=(List.Nodup.getElem_inj h.1.1).mp (hpoint.trans hlast.symm)
      exact ⟨by omega,by omega⟩
    · rintro ⟨hi0,rfl⟩
      have he:i=l.length-1:=by omega
      subst i
      rw [patch_last_value l w h hpos]
      simp [closeXY] <;> omega
#print axioms patch_right_extension
end ParityKS


namespace ParityKS
theorem adjacentPairs_append_one (l:List XY) (p:XY) (q:XY) (hl:l.getLast?=some q) :
    adjacentPairs (l++[p])=adjacentPairs l++[[q,p]] := by
  induction l with
  | nil=>simp at hl
  | cons a l ih=>
    cases l with
    | nil=>simp [List.getLast?] at hl; subst q; rfl
    | cons b r=>
      have hh:(b::r).getLast?=some q:=by simpa using hl
      have he:=ih hh
      change [a,b]::adjacentPairs ((b::r)++[p])=([a,b]::adjacentPairs (b::r))++[[q,p]]
      rw [he]
      rfl
structure RootForest (P:Nat→Nat→Bool) (roots:List XY) (wires:List (XY×XY))
    (root parent:XY→XY) (depth:XY→Nat) : Prop where
  rootMem : ∀ p,P p.1 p.2=true→root p∈roots
  rootActive : ∀ p∈roots,P p.1 p.2=true∧root p=p∧depth p=0
  zero : ∀ p,P p.1 p.2=true→depth p=0→root p=p
  step : ∀ p,P p.1 p.2=true→0<depth p→
     P (parent p).1 (parent p).2=true ∧ depth (parent p)+1=depth p∧
     root (parent p)=root p∧ (parent p,p)∈wires
  edgeParity : ∀ a∈wires,root a.1=root a.2∧(depth a.1)%2≠(depth a.2)%2
def forestRef (root:XY→XY) (depth:XY→Nat) (p:XY) : Ref :=
    ⟨root p,decide (depth p%2≠0)⟩
theorem forest_path (P:Nat→Nat→Bool) (roots:List XY) (wires:List (XY×XY))
    (root parent:XY→XY) (depth:XY→Nat) (h:RootForest P roots wires root parent depth)
    (ports:List (List Nat)) (place:Nat→XY→XY) (p:XY) (hp:P p.1 p.2=true) (n:Nat) (hn:depth p=n) :
    ∃ l:List XY,l.length=n+1 ∧ l.head?=some (root p) ∧ l.getLast?=some p ∧
       ∀ c∈adjacentPairs l,c∈assembledRoster ports place wires := by
  induction n generalizing p with
  | zero=>
    have hz:=h.zero p hp hn
    exact ⟨[p],rfl,by simp [hz],rfl,by simp [adjacentPairs]⟩
  | succ n ih=>
    have hd:=h.step p hp (by omega)
    obtain ⟨l,hlen,hhead,hlast,hedge⟩:=ih (parent p) hd.1 (by omega)
    have hparent:(parent p,p)∈wires:=hd.2.2.2
    refine ⟨l++[p],by simp [hlen],?_,?_,?_⟩
    · have hl:l≠[]:=by intro he; simp [he] at hlen
      rw [List.head?_append,show l.head?=some (root (parent p)) from hhead]
      simp [hd.2.2.1]
    · simp
    · rw [adjacentPairs_append_one l p (parent p) hlast]
      intro c hc
      rcases List.mem_append.mp hc with he|he
      · exact hedge c he
      · simp at he
        rw [he]
        exact (assembled_mem _ _ _ _).mpr (Or.inl ⟨(parent p,p),hparent,rfl⟩)
theorem forest_ref_valid (P:Nat→Nat→Bool) (roots:List XY) (wires:List (XY×XY))
    (root parent:XY→XY) (depth:XY→Nat) (h:RootForest P roots wires root parent depth)
    (ports:List (List Nat)) (place:Nat→XY→XY) :
    RefValid P (forestRef root depth) (assembledRoster ports place wires) := by
  intro i j hp
  let p:XY:=(i,j)
  obtain ⟨l,hlen,hhead,hlast,hedge⟩:=forest_path P roots wires root parent depth h ports place p hp (depth p) rfl
  have hk:depth p<l.length:=by omega
  have h0:0<l.length:=by omega
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem h0,Option.some.injEq] at hhead
  rw [List.getLast?_eq_getElem?,show l.length-1=depth p by omega,List.getElem?_eq_getElem hk,Option.some.injEq] at hlast
  exact ⟨l,depth p,hk,hhead,hlast,rfl,hedge⟩
theorem forest_wire_references (P:Nat→Nat→Bool) (roots:List XY) (wires:List (XY×XY))
    (root parent:XY→XY) (depth:XY→Nat) (h:RootForest P roots wires root parent depth) :
    ∀ a∈wires,(forestRef root depth a.1).root=(forestRef root depth a.2).root ∧
      (forestRef root depth a.1).neg= !(forestRef root depth a.2).neg := by
  intro a ha
  have hh:=h.edgeParity a ha
  refine ⟨hh.1,?_⟩
  unfold forestRef
  by_cases h1:depth a.1%2=0 <;> by_cases h2:depth a.2%2=0 <;> simp_all <;> omega
#print axioms forest_ref_valid
#print axioms forest_wire_references
end ParityKS


namespace ParityKS
def iClose (p q:IXY) : Prop :=
  p.1≤q.1+1 ∧ q.1≤p.1+1 ∧ p.2≤q.2+1 ∧ q.2≤p.2+1
def asIXY (p:XY) : IXY := (p.1,p.2)
inductive RayDir where | north | west | east | south
deriving DecidableEq
def rayPoint (d:RayDir) (s:Nat) : IXY :=
  match d with
  | .north=>(3-(s:Int),3)
  | .west=>(3,3-(s:Int))
  | .east=>(3,3+(s:Int))
  | .south=>(3+(s:Int),3)
def rayPort (d:RayDir) : XY :=
  match d with
  | .north=>(1,3)
  | .west=>(3,1)
  | .east=>(3,5)
  | .south=>(5,3)
theorem F_ray_seam (d:RayDir) (s:Nat) (hs:3≤s) (p:XY) (hp:p∈gadgetF) :
    iClose (asIXY p) (rayPoint d s) ↔ s=3∧p=rayPort d := by
  simp [gadgetF] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases d <;> simp [iClose,asIXY,rayPoint,rayPort] <;> omega
theorem EQ_ray_seam (d:RayDir) (s:Nat) (hs:3≤s) (p:XY) (hp:p∈gadgetEQ3) :
    iClose (asIXY p) (rayPoint d s) ↔ s=3∧p=rayPort d := by
  simp [gadgetEQ3] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;>
    cases d <;> simp [iClose,asIXY,rayPoint,rayPort] <;> omega
theorem ray_separate (d e:RayDir) (s t:Nat) (hs:3≤s) (ht:3≤t) (hne:d≠e) :
    ¬iClose (rayPoint d s) (rayPoint e t) := by
  cases d <;> cases e <;> simp_all [iClose,rayPoint] <;> omega
theorem iClose_translation (a b:Int) (p q:IXY) :
    iClose (a+p.1,b+p.2) (a+q.1,b+q.2) ↔ iClose p q := by simp [iClose] <;> omega
#print axioms F_ray_seam
#print axioms EQ_ray_seam
#print axioms ray_separate
end ParityKS

namespace ParityKS
theorem iClose_symm (p q:IXY) : iClose p q ↔ iClose q p := by unfold iClose; omega
theorem same_ray_close (d:RayDir) (s t:Nat) :
    iClose (rayPoint d s) (rayPoint d t) ↔ s≤t+1∧t≤s+1 := by
  cases d <;> simp [iClose,rayPoint] <;> omega
def eqLinks : List (XY×XY) := [((1,3),(2,2)),((1,3),(2,4)),((3,1),(2,2)),((3,5),(2,4))]
theorem EQ_pair_exact (p q:XY) (hp:p∈gadgetEQ3) (hq:q∈gadgetEQ3) (hn:p≠q) :
    iClose (asIXY p) (asIXY q) ↔ (p,q)∈eqLinks∨(q,p)∈eqLinks := by
  simp [gadgetEQ3] at hp hq
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;>
    simp_all [iClose,asIXY,eqLinks]
theorem EQ_link_no_third (p q:XY) (h:(p,q)∈eqLinks) (r:XY) (hr:r∈gadgetEQ3)
    (h1:iClose (asIXY p) (asIXY r)) (h2:iClose (asIXY q) (asIXY r)) :
    r=p∨r=q := by
  simp [eqLinks] at h
  simp [gadgetEQ3] at hr
  rcases h with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;>
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp_all [asIXY,iClose]
def starPoint (ps:List XY) (directions:List RayDir) (len:RayDir→Nat) (p:IXY) : Prop :=
    (∃ q∈ps, p=asIXY q)∨∃ d∈directions,∃ s,3≤s∧s≤len d∧p=rayPoint d s
theorem star_seam_no_third (ps:List XY) (dirs:List RayDir) (len:RayDir→Nat)
    (seam:∀ d s,3≤s→∀ p∈ps,iClose (asIXY p) (rayPoint d s)↔s=3∧p=rayPort d)
    (d:RayDir) (r:IXY) (hr:starPoint ps dirs len r)
    (h1:iClose (asIXY (rayPort d)) r) (h2:iClose (rayPoint d 3) r) (hp:rayPort d∈ps) :
    r=asIXY (rayPort d)∨r=rayPoint d 3 := by
  rcases hr with ⟨q,hq,rfl⟩|⟨e,he,s,hs,hs',rfl⟩
  · have hh:=(seam d 3 (by omega) q hq).mp ((iClose_symm _ _).mp h2)
    exact Or.inl (congrArg asIXY hh.2)
  · have hh:=(seam e s hs (rayPort d) hp).mp h1
    by_cases hde:d=e
    · subst e; rw [hh.1]; exact Or.inr rfl
    · exact False.elim (ray_separate d e 3 s (by omega) hs hde h2)
theorem star_ray_no_third (ps:List XY) (dirs:List RayDir) (len:RayDir→Nat)
    (seam:∀ d s,3≤s→∀ p∈ps,iClose (asIXY p) (rayPoint d s)↔s=3∧p=rayPort d)
    (d:RayDir) (s:Nat) (hs:3≤s) (r:IXY) (hr:starPoint ps dirs len r)
    (h1:iClose (rayPoint d s) r) (h2:iClose (rayPoint d (s+1)) r) :
    r=rayPoint d s∨r=rayPoint d (s+1) := by
  rcases hr with ⟨q,hq,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
  · have hh:=(seam d (s+1) (by omega) q hq).mp ((iClose_symm _ _).mp h2)
    omega
  · by_cases hde:d=e
    · subst e
      have a:=(same_ray_close d s t).mp h1
      have b:=(same_ray_close d (s+1) t).mp h2
      have hh:t=s∨t=s+1:=by omega
      rcases hh with he|he <;> simp [he]
    · exact False.elim (ray_separate d e s t hs ht hde h1)
#print axioms EQ_pair_exact
#print axioms EQ_link_no_third
#print axioms star_seam_no_third
#print axioms star_ray_no_third
end ParityKS


namespace ParityKS
def starLink (dirs:List RayDir) (len:RayDir→Nat) (p q:IXY) : Prop :=
    (∃ d∈dirs,3≤len d∧p=asIXY (rayPort d)∧q=rayPoint d 3)∨
    (∃ d∈dirs,∃ s,3≤s∧s+1≤len d∧p=rayPoint d s∧q=rayPoint d (s+1))
theorem star_pairs (ps:List XY) (dirs:List RayDir) (len:RayDir→Nat)
    (seam:∀ d s,3≤s→∀ p∈ps,iClose (asIXY p) (rayPoint d s)↔s=3∧p=rayPort d)
    (p q:IXY) (hp:starPoint ps dirs len p) (hq:starPoint ps dirs len q) (hne:p≠q) (hc:iClose p q) :
    (∃ a∈ps,∃ b∈ps,p=asIXY a∧q=asIXY b)∨starLink dirs len p q∨starLink dirs len q p := by
  rcases hp with ⟨a,ha,rfl⟩|⟨d,hd,s,hs,hs',rfl⟩
  · rcases hq with ⟨b,hb,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
    · exact Or.inl ⟨a,ha,b,hb,rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩:=(seam e t ht a ha).mp hc
      exact Or.inr (Or.inl (Or.inl ⟨e,he,ht',rfl,rfl⟩))
  · rcases hq with ⟨b,hb,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
    · obtain ⟨rfl,rfl⟩:=(seam d s hs b hb).mp ((iClose_symm _ _).mp hc)
      exact Or.inr (Or.inr (Or.inl ⟨d,hd,hs',rfl,rfl⟩))
    · by_cases hde:d=e
      · subst e
        have hh:=(same_ray_close d s t).mp hc
        have hneq:s≠t:=fun h=>hne (by rw [h])
        have heq:s+1=t∨t+1=s:=by omega
        rcases heq with heq|heq
        · exact Or.inr (Or.inl (Or.inr ⟨d,hd,s,hs,by omega,rfl,by rw [heq]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨d,hd,t,ht,by omega,rfl,by rw [heq]⟩))
      · exact False.elim (ray_separate d e s t hs ht hde hc)
theorem star_link_no_third (ps:List XY) (dirs:List RayDir) (len:RayDir→Nat)
    (seam:∀ d s,3≤s→∀ p∈ps,iClose (asIXY p) (rayPoint d s)↔s=3∧p=rayPort d)
    (hport:∀ d∈dirs,rayPort d∈ps)
    (p q r:IXY) (hp:starLink dirs len p q) (hr:starPoint ps dirs len r) (h1:iClose p r) (h2:iClose q r) :
    r=p∨r=q := by
  rcases hp with ⟨d,hd,hl,rfl,rfl⟩|⟨d,hd,s,hs,hl,rfl,rfl⟩
  · exact star_seam_no_third ps dirs len seam d r hr h1 h2 (hport d hd)
  · exact star_ray_no_third ps dirs len seam d s hs r hr h1 h2
theorem EQ_starInternal_no_third (dirs:List RayDir) (len:RayDir→Nat)
    (p q:XY) (hp:(p,q)∈eqLinks) (r:IXY) (hr:starPoint gadgetEQ3 dirs len r)
    (h1:iClose (asIXY p) r) (h2:iClose (asIXY q) r) :
    r=asIXY p∨r=asIXY q := by
  rcases hr with ⟨u,hu,rfl⟩|⟨d,hd,s,hs,hl,rfl⟩
  · rcases EQ_link_no_third p q hp u hu h1 h2 with h|h <;> simp [h]
  · have hmem:p∈gadgetEQ3∧q∈gadgetEQ3:=by
      simp [eqLinks] at hp; rcases hp with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> decide
    have a:=(EQ_ray_seam d s hs p hmem.1).mp h1
    have b:=(EQ_ray_seam d s hs q hmem.2).mp h2
    have he:p=q:=a.2.trans b.2.symm
    have hn:p≠q:=by
      simp [eqLinks] at hp
      rcases hp with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> decide
    exact False.elim (hn he)
#print axioms star_pairs
#print axioms star_link_no_third
#print axioms EQ_starInternal_no_third
end ParityKS

namespace ParityKS
def iNear (L:Int) (p q:IXY) : Prop :=
    p.1≤q.1+L∧q.1≤p.1+L∧p.2≤q.2+L∧q.2≤p.2+L
theorem incident_ray_close_bound (d e:RayDir) (s t:Nat) (p q:IXY) (hd:d≠e)
    (hp:iNear 10 p (rayPoint d s)) (hq:iNear 10 q (rayPoint e t)) (hc:iClose p q) :
    s≤21∧t≤21 ∧ iNear 31 p (3,3) ∧ iNear 31 q (3,3) := by
  cases d <;> cases e <;> simp_all [iNear,rayPoint,iClose] <;> omega
theorem ray_same_far (d:RayDir) (s t:Nat) (p q:IXY)
    (hp:iNear 10 p (rayPoint d s)) (hq:iNear 10 q (rayPoint d t)) (hc:iClose p q) :
    s≤t+21∧t≤s+21 := by
  cases d <;> simp_all [iNear,rayPoint,iClose] <;> omega
theorem local_neighborhood_disjoint (a b:IXY) (p q:IXY)
    (h:a.1+100≤b.1∨b.1+100≤a.1∨a.2+100≤b.2∨b.2+100≤a.2)
    (hp:iNear 31 p a) (hq:iNear 31 q b) : ¬iClose p q := by
  unfold iNear iClose at *
  omega
#print axioms incident_ray_close_bound
#print axioms ray_same_far
#print axioms local_neighborhood_disjoint
end ParityKS

namespace ParityKS
theorem rect_not_disjoint (r s:Rect) (hr:r.valid) (hs:s.valid)
    (p q:XY) (hp:r.nearScaled 100 10 p) (hq:s.nearScaled 100 10 q) (hc:closeXY p q) :
    ∃ z,r.contains z∧s.contains z := by
  apply Classical.byContradiction
  intro hn
  have hd:r.disjoint s:=by
    intro z hz hsz
    exact hn ⟨z,hz,hsz⟩
  exact scaled_disjoint_safe r s hr hs hd p q hp hq hc
theorem rect_helly3 (r s t:Rect)
    (hrs:∃ p,r.contains p∧s.contains p)
    (hrt:∃ p,r.contains p∧t.contains p)
    (hst:∃ p,s.contains p∧t.contains p) :
    ∃ p,r.contains p∧s.contains p∧t.contains p := by
  obtain ⟨p,pr,ps⟩:=hrs
  obtain ⟨q,qr,qt⟩:=hrt
  obtain ⟨z,zs,zt⟩:=hst
  let a:XY:=(max r.loX (max s.loX t.loX),max r.loY (max s.loY t.loY))
  refine ⟨a,?_,?_,?_⟩ <;> unfold Rect.contains at * <;> dsimp [a] <;> omega
theorem close_triple_owner (r s t:Rect) (hr:r.valid) (hs:s.valid) (ht:t.valid)
    (p q u:XY) (hp:r.nearScaled 100 10 p) (hq:s.nearScaled 100 10 q) (hu:t.nearScaled 100 10 u)
    (h1:closeXY p q) (h2:closeXY p u) (h3:closeXY q u) :
    ∃ z,r.contains z∧s.contains z∧t.contains z :=
  rect_helly3 r s t
    (rect_not_disjoint r s hr hs p q hp hq h1)
    (rect_not_disjoint r t hr ht p u hp hu h2)
    (rect_not_disjoint s t hs ht q u hq hu h3)
#print axioms close_triple_owner
end ParityKS


namespace ParityKS
def checkPairCover (active:List XY) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) : Bool :=
    active.all fun p=>active.all fun q=>
      if p≠q ∧ closeXY p q then
        (decide ((p,q)∈wires) || decide ((q,p)∈wires)) ||
          (List.range ports.length).any fun g=>decide (p∈placed place g ∧ q∈placed place g)
      else true
def checkWireSeparate (active:List XY) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) : Bool :=
    wires.all fun a=>
      decide (a.1∈active∧a.2∈active∧a.1≠a.2∧closeXY a.1 a.2) &&
      active.all (fun r=>if closeXY a.1 r ∧ closeXY a.2 r then decide (r=a.1∨r=a.2) else true) &&
      (List.range ports.length).all fun g=>decide (¬(a.1∈placed place g∧a.2∈placed place g))
def checkBoxDisjoint (ports:List (List Nat)) (place:Nat→XY→XY) : Bool :=
    (List.range ports.length).all fun g=>(List.range ports.length).all fun h=>
      if g≠h then (placed place g).all fun p=>decide (p∉placed place h) else true
#print axioms checkPairCover
end ParityKS

namespace ParityKS
theorem checkPairCover_sound (active:List XY) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (hc:checkPairCover active ports place wires=true) :
    ∀ p q,gadgetPar active p.1 p.2=true→gadgetPar active q.1 q.2=true→p≠q→closeXY p q→
       ((p,q)∈wires∨(q,p)∈wires)∨∃ g<ports.length,p∈placed place g∧q∈placed place g := by
  intro p q hp hq hn hclose
  have hp':p∈active:=by simpa [gadgetPar] using hp
  have hq':q∈active:=by simpa [gadgetPar] using hq
  have hh:=List.all_eq_true.mp (List.all_eq_true.mp hc p hp') q hq'
  simp [hn,hclose,List.any_eq_true,List.mem_range] at hh
  exact hh
theorem checkWireSeparate_sound (active:List XY) (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY))
    (hc:checkWireSeparate active ports place wires=true) :
    ∀ a∈wires,gadgetPar active a.1.1 a.1.2=true ∧ gadgetPar active a.2.1 a.2.2=true ∧ a.1≠a.2 ∧ closeXY a.1 a.2 ∧
       (∀ r,gadgetPar active r.1 r.2=true→closeXY a.1 r→closeXY a.2 r→r=a.1∨r=a.2) ∧
       (∀ g<ports.length,¬(a.1∈placed place g∧a.2∈placed place g)) := by
  intro a ha
  have hh:=List.all_eq_true.mp hc a ha
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at hh
  refine ⟨by simpa [gadgetPar] using hh.1.1.1,by simpa [gadgetPar] using hh.1.1.2.1,hh.1.1.2.2.1,hh.1.1.2.2.2,?_,?_⟩
  · intro r hr h1 h2
    have hr':r∈active:=by simpa [gadgetPar] using hr
    have he:=List.all_eq_true.mp hh.1.2 r hr'
    simpa [h1,h2] using he
  · intro g hg
    exact of_decide_eq_true (List.all_eq_true.mp hh.2 g (List.mem_range.mpr hg))
theorem checkBoxDisjoint_sound (ports:List (List Nat)) (place:Nat→XY→XY)
    (hc:checkBoxDisjoint ports place=true) :
    ∀ g h,g<ports.length→h<ports.length→g≠h→∀ p∈placed place g,p∉placed place h := by
  intro g h hg hh he p hp
  have hs:=List.all_eq_true.mp (List.all_eq_true.mp hc g (List.mem_range.mpr hg)) h (List.mem_range.mpr hh)
  change (if g≠h then (placed place g).all (fun p=>decide (p∉placed place h)) else true)=true at hs
  simp [he] at hs
  exact hs p.1 p.2 hp
#print axioms checkPairCover_sound
#print axioms checkWireSeparate_sound
#print axioms checkBoxDisjoint_sound
end ParityKS

namespace ParityKS
def extendPatchLeft (l:List XY) (n:Nat) : List XY :=
  eastRun 0 1 n ++ l.map (translateXY n 0)
theorem extendPatchLeft_interface (l:List XY) (w n:Nat) (h:HorizontalPatch l w) :
    HorizontalPatch (extendPatchLeft l n) (n+w) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa [extendPatchLeft] using patch_left_extension l w 0 0 n h
  · rw [extendPatchLeft,List.head?_append,List.head?_map,h.2.1]
    cases n with
    | zero=>rfl
    | succ n=>simp [eastRun,List.range_succ_eq_map,translateXY]
  · rw [extendPatchLeft,List.getLast?_append,List.getLast?_map,h.2.2.1]
    simp [translateXY]
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
      have hi':i<n:=List.mem_range.mp hi
      simp
      omega
    · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hp
      obtain ⟨hb,h0,h1⟩:=h.2.2.2 q hq
      simp only [translateXY,Nat.zero_add]
      refine ⟨by omega,?_,?_⟩
      · intro he
        have hh:=h0 (by omega)
        simp [hh] at he ⊢
        omega
      · intro he
        have hh:=h1 (by omega)
        simp [hh]
def extendPatchRight (l:List XY) (w n:Nat) : List XY :=
  l ++ eastRun (w+1) 1 n
theorem extendPatchRight_interface (l:List XY) (w n:Nat) (h:HorizontalPatch l w) :
    HorizontalPatch (extendPatchRight l w n) (w+n) := by
  have hfun:translateXY 0 0 = id:=by funext p; cases p; simp [translateXY]
  have he:l.map (translateXY 0 0)=l:=by rw [hfun,List.map_id]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [extendPatchRight,he] using patch_right_extension l w 0 0 n h
  · rw [extendPatchRight,List.head?_append,h.2.1]
    rfl
  · rw [extendPatchRight,List.getLast?_append]
    cases n with
    | zero=>simpa [eastRun] using h.2.2.1
    | succ n=>simp [eastRun,List.getLast?_range, Nat.add_assoc]; omega
  · intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · obtain ⟨hb,h0,h1⟩:=h.2.2.2 p hp
      refine ⟨by omega,h0,?_⟩
      intro hh
      have hn:n=0:=by omega
      exact (h1 (by omega)).trans (by simp [hn])
    · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
      have hi':i<n:=List.mem_range.mp hi
      simp
      omega
#print axioms extendPatchLeft_interface
#print axioms extendPatchRight_interface
end ParityKS

namespace ParityKS
def cornerWire (x y n m:Nat) : List XY :=
  eastRun x y n ++ northRun (x+n) (y+1) m
theorem cornerWire_induced (x y n m:Nat) : InducedWire (cornerWire x y n m) := by
  apply append_induced_wire _ _ (east_run_induced _ _ _) (north_run_induced _ _ _)
  · intro p hp q hq he
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hp
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hq
    have hi':i<n:=List.mem_range.mp hi
    have hh:=congrArg Prod.fst he
    simp at hh
    omega
  · intro i j hi hj
    have hi':i<n:=by simpa [eastRun] using hi
    have hj':j<m:=by simpa [northRun] using hj
    simp [eastRun,northRun,closeXY]
    omega
#print axioms cornerWire_induced
end ParityKS

namespace ParityKS
def parityWire (n m:Nat) (odd:Bool) : List XY :=
  extendPatchRight (extendPatchLeft (if odd then detourPatch else straightPatch) n) (n+6) m
theorem parityWire_interface (n m:Nat) (odd:Bool) :
    HorizontalPatch (parityWire n m odd) (n+6+m) := by
  apply extendPatchRight_interface
  apply extendPatchLeft_interface
  cases odd
  · exact straightPatch_interface
  · exact detourPatch_interface
theorem parityWire_length (n m:Nat) (odd:Bool) :
    (parityWire n m odd).length=n+m+(if odd then 10 else 7) := by
  cases odd <;> simp [parityWire,extendPatchLeft,extendPatchRight,eastRun,detourPatch,straightPatch] <;> omega
theorem parityWire_toggle (n m:Nat) :
    ((parityWire n m false).length-1)%2≠((parityWire n m true).length-1)%2 := by
  rw [parityWire_length,parityWire_length]
  simp
  omega
theorem arbitrary_horizontal_parity (L:Nat) (h:6≤L) (b:Nat) (hb:b<2) :
    ∃ l,HorizontalPatch l L ∧ (l.length-1)%2=b := by
  have hL:L-6+6+0=L:=by omega
  have hf:=parityWire_interface (L-6) 0 false
  have ht:=parityWire_interface (L-6) 0 true
  rw [hL] at hf ht
  have hd:=parityWire_toggle (L-6) 0
  by_cases he:((parityWire (L-6) 0 false).length-1)%2=b
  · exact ⟨_,hf,he⟩
  · exact ⟨_,ht,by omega⟩
#print axioms arbitrary_horizontal_parity
end ParityKS

namespace ParityKS
def pathEdges (l:List XY) : List (XY×XY) := l.zip l.tail
theorem pathEdges_mem (l:List XY) (a:XY×XY) :
    a∈pathEdges l ↔ ∃ i:Nat,∃ hi:i+1<l.length,(l[i],l[i+1])=a := by
  unfold pathEdges
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,h⟩
    have hi':i+1<l.length:=by simp at hi; omega
    exact ⟨i,hi',by simpa [List.getElem_zip,List.getElem_tail] using h⟩
  · rintro ⟨i,hi,h⟩
    have hi':i<(l.zip l.tail).length:=by simp; omega
    exact ⟨i,hi',by simpa [List.getElem_zip,List.getElem_tail] using h⟩
theorem pathEdges_close (l:List XY) (h:InducedWire l) (p q:XY)
    (hp:p∈l) (hq:q∈l) (hn:p≠q) (hc:closeXY p q) :
    (p,q)∈pathEdges l∨(q,p)∈pathEdges l := by
  obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hp
  obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hq
  rcases wire_nonconsecutive l h i j hi hj hc with h0|h1|h2
  · exact False.elim (hn (by subst j; rfl))
  · subst j
    exact Or.inl ((pathEdges_mem _ _).mpr ⟨i,hj,rfl⟩)
  · subst i
    exact Or.inr ((pathEdges_mem _ _).mpr ⟨j,hi,rfl⟩)
theorem pathEdges_noThird (l:List XY) (h:InducedWire l) (a:XY×XY) (ha:a∈pathEdges l)
    (p:XY) (hp:p∈l) (h1:closeXY a.1 p) (h2:closeXY a.2 p) : p=a.1∨p=a.2 := by
  obtain ⟨i,hi,rfl⟩:=(pathEdges_mem _ _).mp ha
  exact wire_no_third l h i hi p hp h1 h2
theorem pathEdges_valid (l:List XY) (h:InducedWire l) (a:XY×XY) (ha:a∈pathEdges l) :
    a.1≠a.2∧closeXY a.1 a.2 := by
  obtain ⟨i,hi,rfl⟩:=(pathEdges_mem _ _).mp ha
  refine ⟨?_, (h.2 i (i+1) (by omega) hi (by omega)).mpr rfl⟩
  intro he
  have hidx: i=i+1:=(List.Nodup.getElem_inj h.1).mp he
  omega
#print axioms pathEdges_close
#print axioms pathEdges_noThird
#print axioms pathEdges_valid
end ParityKS

namespace ParityKS
theorem singleton_intersection_bounds (r s:Rect) (z:XY)
    (hz:r.contains z∧s.contains z)
    (hu:∀ a,r.contains a→s.contains a→a=z) :
    max r.loX s.loX=z.1 ∧ max r.loY s.loY=z.2 ∧
    min r.hiX s.hiX=z.1 ∧ min r.hiY s.hiY=z.2 := by
  let lo:XY:=(max r.loX s.loX,max r.loY s.loY)
  let hi:XY:=(min r.hiX s.hiX,min r.hiY s.hiY)
  have hl:r.contains lo∧s.contains lo:=by
    unfold Rect.contains at *
    dsimp [lo]
    omega
  have hh:r.contains hi∧s.contains hi:=by
    unfold Rect.contains at *
    dsimp [hi]
    omega
  have a:=hu lo hl.1 hl.2
  have b:=hu hi hh.1 hh.2
  exact ⟨congrArg Prod.fst a,congrArg Prod.snd a,congrArg Prod.fst b,congrArg Prod.snd b⟩
def nearXY (L:Nat) (p q:XY) : Prop :=
  p.1≤q.1+L∧q.1≤p.1+L∧p.2≤q.2+L∧q.2≤p.2+L
theorem singleton_owner_close (r s:Rect) (z p q:XY)
    (hz:r.contains z∧s.contains z) (hu:∀ a,r.contains a→s.contains a→a=z)
    (hp:r.nearScaled 100 10 p) (hq:s.nearScaled 100 10 q) (hc:closeXY p q) :
    nearXY 11 p (100*z.1,100*z.2)∧nearXY 11 q (100*z.1,100*z.2) := by
  have h:=singleton_intersection_bounds r s z hz hu
  unfold Rect.nearScaled closeXY nearXY at *
  simp only at *
  omega
theorem nearXY_trans (p q r:XY) (a b:Nat) (hp:nearXY a p q) (hq:nearXY b q r) :
    nearXY (a+b) p r := by unfold nearXY at *; omega
theorem closeXY_near (p q:XY) (h:closeXY p q) : nearXY 1 p q := h
theorem three_owner_close (r s:Rect) (z p q t:XY)
    (hz:r.contains z∧s.contains z) (hu:∀ a,r.contains a→s.contains a→a=z)
    (hp:r.nearScaled 100 10 p) (hq:s.nearScaled 100 10 q) (hc:closeXY p q)
    (ht:closeXY t p) :
    nearXY 12 t (100*z.1,100*z.2) :=
  nearXY_trans t p _ 1 11 (closeXY_near _ _ ht) (singleton_owner_close r s z p q hz hu hp hq hc).1
#print axioms singleton_owner_close
#print axioms three_owner_close
end ParityKS

namespace ParityKS
def IntendedPair (ports:List (List Nat)) (place:Nat→XY→XY) (wires:List (XY×XY)) (p q:XY) : Prop :=
  ((p,q)∈wires∨(q,p)∈wires)∨∃ g<ports.length,p∈placed place g∧q∈placed place g
structure OwnerCharts (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY)
    (wires:List (XY×XY)) (owner:XY→Nat) (rect:Nat→Rect) : Prop where
  valid : ∀ p,P p.1 p.2=true→(rect (owner p)).valid
  near : ∀ p,P p.1 p.2=true→(rect (owner p)).nearScaled 100 10 p
  intersect : ∀ a b,a≠b→∀ p q,(rect a).contains p→(rect b).contains p→
      (rect a).contains q→(rect b).contains q→p=q
  samePair : ∀ p q,P p.1 p.2=true→P q.1 q.2=true→p≠q→closeXY p q→owner p=owner q→IntendedPair ports place wires p q
  junctionPair : ∀ z p q,P p.1 p.2=true→P q.1 q.2=true→p≠q→closeXY p q→
      owner p≠owner q→(rect (owner p)).contains z→(rect (owner q)).contains z→
      nearXY 11 p (100*z.1,100*z.2)→nearXY 11 q (100*z.1,100*z.2)→IntendedPair ports place wires p q
  sameTriple : ∀ a∈wires,∀ t,P t.1 t.2=true→closeXY a.1 t→closeXY a.2 t→
      owner a.1=owner a.2→owner a.1=owner t→t=a.1∨t=a.2
  junctionTriple : ∀ z a,a∈wires→∀ t,P t.1 t.2=true→closeXY a.1 t→closeXY a.2 t→
      nearXY 12 a.1 (100*z.1,100*z.2)→nearXY 12 a.2 (100*z.1,100*z.2)→nearXY 12 t (100*z.1,100*z.2)→
      ((rect (owner a.1)).contains z∧(rect (owner a.2)).contains z∧owner a.1≠owner a.2)∨
      ((rect (owner a.1)).contains z∧(rect (owner t)).contains z∧owner a.1≠owner t)→
      t=a.1∨t=a.2
theorem owner_charts_pair (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY)
    (wires:List (XY×XY)) (owner:XY→Nat) (rect:Nat→Rect) (h:OwnerCharts P ports place wires owner rect) :
    ∀ p q,P p.1 p.2=true→P q.1 q.2=true→p≠q→closeXY p q→IntendedPair ports place wires p q := by
  intro p q hp hq hn hc
  by_cases he:owner p=owner q
  · exact h.samePair p q hp hq hn hc he
  · obtain ⟨z,hz,hz'⟩:=rect_not_disjoint _ _ (h.valid p hp) (h.valid q hq) p q (h.near p hp) (h.near q hq) hc
    have hu:∀ a,(rect (owner p)).contains a→(rect (owner q)).contains a→a=z:=by
      intro a ha hb
      exact h.intersect _ _ he a z ha hb hz hz'
    obtain ⟨h1,h2⟩:=singleton_owner_close _ _ z p q ⟨hz,hz'⟩ hu (h.near p hp) (h.near q hq) hc
    exact h.junctionPair z p q hp hq hn hc he hz hz' h1 h2
theorem nearXY_mono (a b:Nat) (p q:XY) (h:a≤b) (hp:nearXY a p q) : nearXY b p q := by
  unfold nearXY at *
  omega
theorem owner_charts_triple (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY)
    (wires:List (XY×XY)) (owner:XY→Nat) (rect:Nat→Rect) (h:OwnerCharts P ports place wires owner rect)
    (hw:∀ a∈wires,P a.1.1 a.1.2=true∧P a.2.1 a.2.2=true∧closeXY a.1 a.2) :
    ∀ a∈wires,∀ t,P t.1 t.2=true→closeXY a.1 t→closeXY a.2 t→t=a.1∨t=a.2 := by
  intro a ha t ht h1 h2
  obtain ⟨hp,hq,hc⟩:=hw a ha
  by_cases he:owner a.1=owner a.2
  · by_cases ht':owner a.1=owner t
    · exact h.sameTriple a ha t ht h1 h2 he ht'
    · obtain ⟨z,hz,hz'⟩:=rect_not_disjoint _ _ (h.valid a.1 hp) (h.valid t ht) a.1 t (h.near a.1 hp) (h.near t ht) h1
      have hu:∀ u,(rect (owner a.1)).contains u→(rect (owner t)).contains u→u=z:=by
        intro u hu hu'
        exact h.intersect _ _ ht' u z hu hu' hz hz'
      obtain ⟨h3,h4⟩:=singleton_owner_close _ _ z a.1 t ⟨hz,hz'⟩ hu (h.near a.1 hp) (h.near t ht) h1
      have h5:=nearXY_trans a.2 a.1 _ 1 11 (closeXY_near _ _ (close_symm _ _ hc)) h3
      exact h.junctionTriple z a ha t ht h1 h2 (nearXY_mono 11 12 _ _ (by omega) h3) h5 (nearXY_mono 11 12 _ _ (by omega) h4) (Or.inr ⟨hz,hz',ht'⟩)
  · obtain ⟨z,hz,hz'⟩:=rect_not_disjoint _ _ (h.valid a.1 hp) (h.valid a.2 hq) a.1 a.2 (h.near a.1 hp) (h.near a.2 hq) hc
    have hu:∀ u,(rect (owner a.1)).contains u→(rect (owner a.2)).contains u→u=z:=by
      intro u hu hu'
      exact h.intersect _ _ he u z hu hu' hz hz'
    obtain ⟨h3,h4⟩:=singleton_owner_close _ _ z a.1 a.2 ⟨hz,hz'⟩ hu (h.near a.1 hp) (h.near a.2 hq) hc
    have h5:=nearXY_trans t a.1 _ 1 11 (closeXY_near _ _ (close_symm _ _ h1)) h3
    exact h.junctionTriple z a ha t ht h1 h2 (nearXY_mono 11 12 _ _ (by omega) h3) (nearXY_mono 11 12 _ _ (by omega) h4) h5 (Or.inl ⟨hz,hz',he⟩)
#print axioms owner_charts_pair
#print axioms owner_charts_triple
end ParityKS

namespace ParityKS
theorem owner_charts_geometry (P:Nat→Nat→Bool) (ports:List (List Nat)) (place:Nat→XY→XY)
    (wires:List (XY×XY)) (owner:XY→Nat) (rect:Nat→Rect) (h:OwnerCharts P ports place wires owner rect)
    (hdisj:∀ g k,g<ports.length→k<ports.length→g≠k→∀ p∈placed place g,p∉placed place k)
    (hw:∀ a∈wires,P a.1.1 a.1.2=true∧P a.2.1 a.2.2=true∧a.1≠a.2∧closeXY a.1 a.2∧
        (∀ g<ports.length,¬(a.1∈placed place g∧a.2∈placed place g)))
    (hr:∀ g<ports.length,∃ a b r,place g=rotateAt a b r)
    (ha:∀ g<ports.length,∀ p∈gadgetF,P (place g p).1 (place g p).2=true) :
    PairGeometry P ports place wires := by
  apply pair_geometry_from_rotations P ports place wires hdisj (owner_charts_pair _ _ _ _ _ _ h)
  · intro a hae
    obtain ⟨h1,h2,h3,h4,h5⟩:=hw a hae
    exact ⟨h1,h2,h3,h4,owner_charts_triple _ _ _ _ _ _ h
     (fun b hb=>⟨(hw b hb).1,(hw b hb).2.1,(hw b hb).2.2.2.1⟩) a hae,h5⟩
  · exact hr
  · exact ha
#print axioms owner_charts_geometry
end ParityKS

namespace ParityKS
inductive UnitOwner where
  | node (x y:Nat)
  | east (x y:Nat)
  | north (x y:Nat)
deriving DecidableEq
def unitRect : UnitOwner→Rect
  | .node x y=>⟨x,x,y,y⟩
  | .east x y=>⟨x+0,x+1,y,y⟩
  | .north x y=>⟨x,x,y+0,y+1⟩
theorem unitRect_valid (a:UnitOwner) : (unitRect a).valid := by cases a <;> simp [unitRect,Rect.valid]
theorem unitRect_singleton (a b:UnitOwner) (hne:a≠b) (p q:XY)
    (hp:(unitRect a).contains p∧(unitRect b).contains p)
    (hq:(unitRect a).contains q∧(unitRect b).contains q) : p=q := by
  cases a <;> cases b <;> simp_all [unitRect,Rect.contains] <;> apply Prod.ext <;> omega
def unitEnds : UnitOwner→List XY
  | .node x y=>[(x,y)]
  | .east x y=>[(x,y),(x+1,y)]
  | .north x y=>[(x,y),(x,y+1)]
theorem unitRect_points (a:UnitOwner) (p:XY) : (unitRect a).contains p↔p∈unitEnds a := by
  rcases p with ⟨u,v⟩
  cases a <;> simp [unitRect,Rect.contains,unitEnds] <;> omega
theorem unitRect_intersection_endpoint (a b:UnitOwner) (p:XY)
    (hp:(unitRect a).contains p) (hq:(unitRect b).contains p) :
    p∈unitEnds a∧p∈unitEnds b :=
  ⟨(unitRect_points _ _).mp hp,(unitRect_points _ _).mp hq⟩
#print axioms unitRect_singleton
#print axioms unitRect_points
end ParityKS

namespace ParityKS
inductive TileType where | factor | equality | straight | bend | leaf | isolated
deriving DecidableEq
def tilePoints : TileType→List XY
  | .factor=>gadgetF
  | .equality=>gadgetEQ3
  | .straight=>[(1,3),(2,3),(3,3),(4,3),(5,3)]
  | .bend=>[(1,3),(2,3),(3,4),(3,5)]
  | .leaf=>[(1,3)]
  | .isolated=>[(3,3)]
def tileDirs : TileType→List RayDir
  | .factor=>[.north,.east,.south,.west]
  | .equality=>[.north,.west,.east]
  | .straight=>[.north,.south]
  | .bend=>[.north,.east]
  | .leaf=>[.north]
  | .isolated=>[]
def tileWires : TileType→List (XY×XY)
  | .factor=>[]
  | .equality=>eqLinks
  | .straight=>[((1,3),(2,3)),((2,3),(3,3)),((3,3),(4,3)),((4,3),(5,3))]
  | .bend=>[((1,3),(2,3)),((2,3),(3,4)),((3,4),(3,5))]
  | .leaf=>[]
  | .isolated=>[]
theorem tile_port (k:TileType) (d:RayDir) (hd:d∈tileDirs k) : rayPort d∈tilePoints k := by
  cases k <;> cases d <;> simp_all [tilePoints,tileDirs,rayPort,gadgetF,gadgetEQ3]
theorem tile_seam (k:TileType) (d:RayDir) (hd:d∈tileDirs k) (s:Nat) (hs:3≤s)
    (p:XY) (hp:p∈tilePoints k) :
    iClose (asIXY p) (rayPoint d s) ↔ s=3∧p=rayPort d := by
  cases k with
  | factor=>exact F_ray_seam d s hs p hp
  | equality=>exact EQ_ray_seam d s hs p hp
  | straight=>
    simp [tilePoints] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> cases d <;> simp_all [tileDirs,asIXY,rayPoint,rayPort,iClose] <;> omega
  | bend=>
    simp [tilePoints] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> cases d <;> simp_all [tileDirs,asIXY,rayPoint,rayPort,iClose] <;> omega
  | leaf=>
    simp [tilePoints] at hp
    subst p
    cases d <;> simp_all [tileDirs,asIXY,rayPoint,rayPort,iClose] <;> omega
  | isolated=>simp [tileDirs] at hd
theorem tile_internal_pair (k:TileType) (hk:k≠.factor) (p q:XY) (hp:p∈tilePoints k) (hq:q∈tilePoints k) (hn:p≠q) :
    iClose (asIXY p) (asIXY q) ↔ (p,q)∈tileWires k∨(q,p)∈tileWires k := by
  cases k with
  | factor=>contradiction
  | equality=>exact EQ_pair_exact p q hp hq hn
  | straight=>
    simp [tilePoints] at hp hq
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl|rfl <;> simp_all [tileWires,iClose,asIXY]
  | bend=>
    simp [tilePoints] at hp hq
    rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;> simp_all [tileWires,iClose,asIXY]
  | leaf=>simp [tilePoints] at hp hq; simp_all
  | isolated=>simp [tilePoints] at hp hq; simp_all
theorem tile_wire_valid (k:TileType) (a:XY×XY) (ha:a∈tileWires k) :
    a.1∈tilePoints k∧a.2∈tilePoints k∧a.1≠a.2∧iClose (asIXY a.1) (asIXY a.2) := by
  cases k <;> simp [tileWires,eqLinks] at ha
  · rcases ha with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [tilePoints,gadgetEQ3,asIXY,iClose]
  · rcases ha with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [tilePoints,asIXY,iClose]
  · rcases ha with h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;> simp [tilePoints,asIXY,iClose]
#print axioms tile_seam
#print axioms tile_internal_pair
#print axioms tile_wire_valid
end ParityKS

namespace ParityKS
theorem tile_internal_noThird (k:TileType) (a:XY×XY) (ha:a∈tileWires k)
    (p:XY) (hp:p∈tilePoints k) (h1:iClose (asIXY a.1) (asIXY p)) (h2:iClose (asIXY a.2) (asIXY p)) :
    p=a.1∨p=a.2 := by
  cases k with
  | factor=>simp [tileWires] at ha
  | equality=>exact EQ_link_no_third a.1 a.2 ha p hp h1 h2
  | straight=>
    simp [tileWires] at ha
    simp [tilePoints] at hp
    rcases ha with h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;>
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> simp_all [asIXY,iClose]
  | bend=>
    simp [tileWires] at ha
    simp [tilePoints] at hp
    rcases ha with h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;>
      rcases hp with rfl|rfl|rfl|rfl <;> simp_all [asIXY,iClose]
  | leaf=>simp [tileWires] at ha
  | isolated=>simp [tileWires] at ha
theorem tile_star_pairs (k:TileType) (len:RayDir→Nat) (p q:IXY)
    (hp:starPoint (tilePoints k) (tileDirs k) len p) (hq:starPoint (tilePoints k) (tileDirs k) len q)
    (hne:p≠q) (hc:iClose p q) :
    (∃ a∈tilePoints k,∃ b∈tilePoints k,p=asIXY a∧q=asIXY b)∨
       starLink (tileDirs k) len p q∨starLink (tileDirs k) len q p := by
  rcases hp with ⟨a,ha,rfl⟩|⟨d,hd,s,hs,hs',rfl⟩
  · rcases hq with ⟨b,hb,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
    · exact Or.inl ⟨a,ha,b,hb,rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩:=(tile_seam k e he t ht a ha).mp hc
      exact Or.inr (Or.inl (Or.inl ⟨e,he,ht',rfl,rfl⟩))
  · rcases hq with ⟨b,hb,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
    · obtain ⟨rfl,rfl⟩:=(tile_seam k d hd s hs b hb).mp ((iClose_symm _ _).mp hc)
      exact Or.inr (Or.inr (Or.inl ⟨d,hd,hs',rfl,rfl⟩))
    · by_cases hde:d=e
      · subst e
        have hh:=(same_ray_close d s t).mp hc
        have hneq:s≠t:=fun h=>hne (by rw [h])
        have heq:s+1=t∨t+1=s:=by omega
        rcases heq with heq|heq
        · exact Or.inr (Or.inl (Or.inr ⟨d,hd,s,hs,by omega,rfl,by rw [heq]⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨d,hd,t,ht,by omega,rfl,by rw [heq]⟩))
      · exact False.elim (ray_separate d e s t hs ht hde hc)
theorem tile_star_internal_noThird (k:TileType) (len:RayDir→Nat) (a:XY×XY)
    (ha:a∈tileWires k) (p:IXY) (hp:starPoint (tilePoints k) (tileDirs k) len p)
    (h1:iClose (asIXY a.1) p) (h2:iClose (asIXY a.2) p) :
    p=asIXY a.1∨p=asIXY a.2 := by
  rcases hp with ⟨u,hu,rfl⟩|⟨d,hd,s,hs,hl,rfl⟩
  · rcases tile_internal_noThird k a ha u hu h1 h2 with h|h <;> simp [h]
  · obtain ⟨hm1,hm2,hn,_⟩:=tile_wire_valid k a ha
    have he1:=(tile_seam k d hd s hs a.1 hm1).mp h1
    have he2:=(tile_seam k d hd s hs a.2 hm2).mp h2
    exact False.elim (hn (he1.2.trans he2.2.symm))
theorem tile_star_link_noThird (k:TileType) (len:RayDir→Nat) (p q r:IXY)
    (hp:starLink (tileDirs k) len p q) (hr:starPoint (tilePoints k) (tileDirs k) len r)
    (h1:iClose p r) (h2:iClose q r) : r=p∨r=q := by
  rcases hp with ⟨d,hd,hl,rfl,rfl⟩|⟨d,hd,s,hs,hl,rfl,rfl⟩
  · rcases hr with ⟨u,hu,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
    · have hh:=(tile_seam k d hd 3 (by omega) u hu).mp ((iClose_symm _ _).mp h2)
      exact Or.inl (congrArg asIXY hh.2)
    · have hh:=(tile_seam k e he t ht (rayPort d) (tile_port k d hd)).mp h1
      by_cases hde:d=e
      · subst e; rw [hh.1]; exact Or.inr rfl
      · exact False.elim (ray_separate d e 3 t (by omega) ht hde h2)
  · rcases hr with ⟨u,hu,rfl⟩|⟨e,he,t,ht,ht',rfl⟩
    · have hh:=(tile_seam k d hd (s+1) (by omega) u hu).mp ((iClose_symm _ _).mp h2)
      omega
    · by_cases hde:d=e
      · subst e
        have a:=(same_ray_close d s t).mp h1
        have b:=(same_ray_close d (s+1) t).mp h2
        have hh:t=s∨t=s+1:=by omega
        rcases hh with he|he <;> simp [he]
      · exact False.elim (ray_separate d e s t hs ht hde h1)
#print axioms tile_star_pairs
#print axioms tile_star_internal_noThird
#print axioms tile_star_link_noThird
end ParityKS
end
