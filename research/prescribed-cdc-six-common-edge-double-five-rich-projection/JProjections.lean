import Std

namespace JProjections

abbrev P := Fin 16
abbrev D := Fin 4
abbrev St := Fin 12
abbrev S := Fin 7

def data : St → Nat × Nat
  | 0 => (1,2)
  | 1 => (2,16)
  | 2 => (3,18432)
  | 3 => (4,1)
  | 4 => (5,12)
  | 5 => (6,4352)
  | 6 => (7,8896)
  | 7 => (7,23039)
  | 8 => (7,31551)
  | 9 => (7,33984)
  | 10 => (7,42496)
  | 11 => (7,56639)

def L : D → D
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
def R : D → D
  | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
def T : D → D
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2

def a (q : P) : D := Fin.ofNat 4 q.val
def b (q : P) : D := Fin.ofNat 4 (q.val/4)
def plus (p q : D) : D := Fin.ofNat 4 (p.val ^^^ q.val)
def code (x y : D) : P := Fin.ofNat 16 (x.val + 4*y.val)
def joinpoint (x y : P) (t : Bool) : P :=
  let p := if t then T else id
  code (p (plus (L (a x)) (R (a y)))) (p (plus (L (b x)) (R (b y))))

def members (s : St) : List P :=
  (List.finRange 16).filter fun i => (data s).2.testBit i.val

def fold (x y : St) : List P :=
  (members x).flatMap fun a => (members y).flatMap fun b =>
    [joinpoint a b false,joinpoint a b true]

def covers (x y c : St) : Bool :=
  decide ((data c).1 = ((data x).1 ||| (data y).1)) &&
    (members c).all (fun z => (fold x y).contains z)

def cchoice (x y : St) : St := ((List.finRange 12).find? (covers x y)).getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem exact_lower_closure : ∀ x y : St, covers x y (cchoice x y) = true := by decide

inductive Tree where | leaf (i : Fin 3) | node (l r : Tree)
def support : Tree → Nat
  | .leaf i => 2 ^ i.val
  | .node l r => support l ||| support r
def eval : Tree → P → Prop
  | .leaf i => fun z => z.val = if i=0 then 1 else if i=1 then 4 else 0
  | .node l r => fun z => ∃ x y t, eval l x ∧ eval r y ∧ z = joinpoint x y t

theorem fold_mem {x y : St} {q : P} (h : q ∈ fold x y) :
    ∃ p r t, p ∈ members x ∧ r ∈ members y ∧ q = joinpoint p r t := by
  simp only [fold,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ⟨p,hp,r,hr,h|h⟩
  · exact ⟨p,r,false,hp,hr,h⟩
  · exact ⟨p,r,true,hp,hr,h⟩

theorem covered_subset (t : Tree) :
    ∃ x : St, (data x).1 = support t ∧ ∀ q ∈ members x, eval t q := by
  induction t with
  | leaf i =>
    have h : ∀ j : Fin 3, ∃ x : St, (data x).1 = support (.leaf j) ∧
      ∀ q : P, q ∈ members x → eval (.leaf j) q := by
      unfold support eval
      decide
    exact h i
  | node l r hl hr =>
    rcases hl with ⟨a,ha,hasa⟩
    rcases hr with ⟨b,hb,hasb⟩
    let c := cchoice a b
    have hh := exact_lower_closure a b
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hh
    rcases hh with ⟨hs,hf⟩
    refine ⟨c, ?_, ?_⟩
    · change (data (cchoice a b)).1 = support l ||| support r
      rw [ha,hb] at hs
      exact hs
    · intro q z
      have qf : q ∈ fold a b := by
        have t := (List.all_eq_true.mp hf) q z
        simpa using t
      obtain ⟨u,v,d,hu,hv,z⟩ := fold_mem qf
      exact ⟨u,v,d,hasa u hu,hasb v hv,z⟩

def form (x d : D) : Nat :=
  if d=1 then x.val/2 else if d=2 then x.val%2 else (x.val ^^^ (x.val/2))%2

def dirs (h : Bool) : List D := if h then [2,3] else [1]
def anchor (h p : Bool) : D := if p then (if h then 1 else 2) else 0
def gatePoint (hl hr al ar : Bool) (q : P) : Bool :=
  (dirs hl).any fun x => (dirs hr).any fun y =>
    [id,T].any fun p =>
      let d := p (R y)
      let e := p (L x)
      decide (d ≠ e ∧ form (a q) d = form (p (R (anchor hr ar))) d ∧
        form (b q) e = form (p (L (anchor hl al))) e)

def gate (x y : St) : Bool :=
  [false,true].all fun hl => [false,true].all fun hr =>
    [false,true].all fun al => [false,true].all fun ar =>
      (fold x y).any (gatePoint hl hr al ar)

def required (t : S) : Nat × Nat :=
  match t with
  | 0 => (6,5) | 1 => (5,6) | 2 => (6,7) | 3 => (7,6)
  | 4 => (5,7) | 5 => (7,5) | 6 => (7,7)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem support_roles_gate : ∀ (t : S) (x y : St),
    (data x).1 = (required t).1 → (data y).1 = (required t).2 → gate x y = true := by decide

theorem all_depth_gate (l r : Tree) (t : S)
    (hL : support l = (required t).1) (hR : support r = (required t).2)
    (hl hr al ar : Bool) : ∃ q : P, eval (.node l r) q ∧ gatePoint hl hr al ar q = true := by
  obtain ⟨x,hx,px⟩ := covered_subset l
  obtain ⟨y,hy,py⟩ := covered_subset r
  have hg := support_roles_gate t x y (hx.trans hL) (hy.trans hR)
  have hh : ∀ (v : Bool), v ∈ [false,true] := by decide
  unfold gate at hg
  have g1 := List.all_eq_true.mp hg hl (hh hl)
  have g2 := List.all_eq_true.mp g1 hr (hh hr)
  have g3 := List.all_eq_true.mp g2 al (hh al)
  have g4 := List.all_eq_true.mp g3 ar (hh ar)
  obtain ⟨q,hq,gq⟩ := List.any_eq_true.mp g4
  obtain ⟨u,v,d,hu,hv,eq⟩ := fold_mem hq
  exact ⟨q,⟨u,v,d,px u hu,py v hv,eq⟩,gq⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def unionFull (x y : St) : Prop := (data x).1 ||| (data y).1 = 7
instance (x y : St) : Decidable (unionFull x y) := by unfold unionFull; infer_instance

def singleton (s : Nat) : Prop := s=1 ∨ s=2 ∨ s=4
instance (s : Nat) : Decidable (singleton s) := by unfold singleton; infer_instance

theorem double_horizontal_any_support : ∀ x y : St, unionFull x y →
    ∀ a b : Bool, (fold x y).any (gatePoint true true a b) = true := by decide

theorem nonsingleton_any_support : ∀ x y : St, unionFull x y →
    ¬singleton (data x).1 → ¬singleton (data y).1 → gate x y = true := by decide

def verticalException (x y : Nat) : Prop :=
  (x=1 ∧ y=6) ∨ (x=6 ∧ y=1) ∨ (x=2 ∧ y=5) ∨ (x=5 ∧ y=2) ∨
  (x=3 ∧ y=4) ∨ (x=4 ∧ y=3)
instance (x y : Nat) : Decidable (verticalException x y) := by unfold verticalException; infer_instance

theorem vertical_outside_six : ∀ x y : St, unionFull x y →
    ¬verticalException (data x).1 (data y).1 →
    ∀ a b : Bool, (fold x y).any (gatePoint false false a b) = true := by decide

theorem double_horizontal_all_depth (l r : Tree)
    (h : support l ||| support r = 7) (al ar : Bool) :
    ∃ q : P, eval (.node l r) q ∧ gatePoint true true al ar q = true := by
  obtain ⟨x,hx,px⟩ := covered_subset l
  obtain ⟨y,hy,py⟩ := covered_subset r
  have hxy : unionFull x y := by simpa [unionFull,hx,hy] using h
  have hq := double_horizontal_any_support x y hxy al ar
  obtain ⟨q,hq,gq⟩ := List.any_eq_true.mp hq
  obtain ⟨u,v,d,hu,hv,eq⟩ := fold_mem hq
  exact ⟨q,⟨u,v,d,px u hu,py v hv,eq⟩,gq⟩

end JProjections

#print axioms JProjections.exact_lower_closure
#print axioms JProjections.covered_subset
#print axioms JProjections.support_roles_gate
#print axioms JProjections.all_depth_gate

#print axioms JProjections.double_horizontal_any_support
#print axioms JProjections.nonsingleton_any_support
#print axioms JProjections.vertical_outside_six
#print axioms JProjections.double_horizontal_all_depth
