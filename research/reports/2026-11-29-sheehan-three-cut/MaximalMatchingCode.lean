import Std.Tactic
namespace MaxMatchingCode

inductive Word : Nat → Type
  | leaf (b : Bool) : Word 0
  | node {n : Nat} (a b c d : Word n) : Word (n+1)

def wt : {n : Nat} → Word n → Nat
  | 0, .leaf b => b.toNat
  | _+1, .node a b c d => wt a + wt b + wt c + wt d

def add : {n : Nat} → Word n → Word n → Word n
  | 0, .leaf a, .leaf b => .leaf (a ^^ b)
  | _+1, .node a b c d, .node e f g h =>
      .node (add a e) (add b f) (add c g) (add d h)

def Code : {n : Nat} → Nat → Word n → Prop
  | _, 0, _ => True
  | 0, _+1, .leaf b => b = false
  | _+1, r+1, .node a b c d =>
      Code r a ∧ Code r b ∧ Code r c ∧ Code r d ∧
      Code (r+1) (add a b) ∧ Code (r+1) (add a c) ∧
      Code (r+1) (add a d) ∧ Code (r+1) (add b c) ∧
      Code (r+1) (add b d) ∧ Code (r+1) (add c d)

def NoFiber : {n : Nat} → Word n → Prop
  | 0, _ => True
  | _+1, .node a b c d =>
      NoFiber a ∧ NoFiber b ∧ NoFiber c ∧ NoFiber d ∧
      (a=b → a=c → a=d → wt a=0)

theorem add_comm {n} (a b : Word n) : add a b = add b a := by
  induction n with
  | zero => cases a; cases b; simp [add, Bool.xor_comm]
  | succ n ih => cases a; cases b; simp [add, ih]

theorem xor_weight {n} (a b : Word n) : wt (add a b) ≤ wt a + wt b := by
  induction n with
  | zero => cases a with | leaf a => cases b with | leaf b => cases a <;> cases b <;> decide
  | succ n ih =>
    cases a with
    | node a1 a2 a3 a4 =>
      cases b with
      | node b1 b2 b3 b4 =>
        have h1 := ih a1 b1
        have h2 := ih a2 b2
        have h3 := ih a3 b3
        have h4 := ih a4 b4
        simp only [add, wt]
        omega

theorem xor_zero_iff {n} (a b : Word n) : wt (add a b) = 0 ↔ a = b := by
  induction n with
  | zero =>
    cases a with | leaf a => cases b with | leaf b => cases a <;> cases b <;> simp [add, wt]
  | succ n ih =>
    cases a with
    | node a1 a2 a3 a4 =>
      cases b with
      | node b1 b2 b3 b4 =>
        simp only [add, wt, Nat.add_eq_zero_iff, Word.node.injEq]
        simp [ih, and_assoc]

theorem add_zero_left {n} (a b : Word n) (h : wt a =0) : add a b = b := by
  induction n with
  | zero =>
    cases a with | leaf a => cases b with | leaf b => cases a <;> cases b <;> simp_all [wt, add]
  | succ n ih =>
    cases a with
    | node a1 a2 a3 a4 =>
      cases b with
      | node b1 b2 b3 b4 =>
        simp only [wt, Nat.add_eq_zero_iff] at h
        obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
        simp [add, ih a1 b1 h1, ih a2 b2 h2, ih a3 b3 h3, ih a4 b4 h4]

theorem min_weight {n} (r : Nat) (w : Word n)
    (hc : Code r w) (hw : 0 < wt w) : 4^r ≤ wt w := by
  induction n generalizing r with
  | zero =>
    cases w with | leaf b =>
      cases r with
      | zero => simp; omega
      | succ r => simp [Code] at hc; subst b; simp [wt] at hw
  | succ n ih =>
    cases r with
    | zero => simp; omega
    | succ r =>
      cases w with
      | node a b c d =>
        obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := hc
        simp only [wt] at hw ⊢
        by_cases eab : a=b
        · by_cases eac : a=c
          · by_cases ead : a=d
            · subst b; subst c; subst d
              have hpos : 0 < wt a := by omega
              have hh := ih r a ha hpos
              rw [Nat.pow_succ]
              omega
            · have hn : 0 < wt (add a d) := by
                have hh : wt (add a d) ≠ 0 := fun hz => ead ((xor_zero_iff a d).mp hz)
                omega
              have hh := ih (r+1) (add a d) had hn
              have hd := xor_weight a d
              omega
          · have hn : 0 < wt (add a c) := by
              have hh : wt (add a c) ≠ 0 := fun hz => eac ((xor_zero_iff a c).mp hz)
              omega
            have hh := ih (r+1) (add a c) hac hn
            have hx := xor_weight a c
            omega
        · have hn : 0 < wt (add a b) := by
            have hh : wt (add a b) ≠ 0 := fun hz => eab ((xor_zero_iff a b).mp hz)
            omega
          have hh := ih (r+1) (add a b) hab hn
          have hx := xor_weight a b
          omega

theorem four_pattern {α : Type} (a b c d : α) :
    ((a≠b ∧ c≠d) ∨ (a≠c ∧ b≠d) ∨ (a≠d ∧ b≠c)) ∨
    ((a=b ∧ a=c) ∨ (a=b ∧ a=d) ∨ (a=c ∧ a=d) ∨ (b=c ∧ b=d)) := by
  classical
  by_cases hab : a=b
  · by_cases hac : a=c
    · exact Or.inr (Or.inl ⟨hab,hac⟩)
    · by_cases had : a=d
      · exact Or.inr (Or.inr (Or.inl ⟨hab,had⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨hac,fun h => had (hab.trans h)⟩))
  · by_cases hcd : c=d
    · by_cases hac : a=c
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hac,hac.trans hcd⟩)))
      · by_cases hbc : b=c
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hbc,hbc.trans hcd⟩)))
        · exact Or.inl (Or.inr (Or.inl ⟨hac,fun h => hbc (h.trans hcd.symm)⟩))
    · exact Or.inl (Or.inl ⟨hab,hcd⟩)

def lower : Nat → Nat
  | 0 => 1
  | r+1 => 4^(r+1) + 2 * lower r

theorem lower_le_two (r : Nat) : lower r ≤ 2*4^r := by
  induction r with
  | zero => decide
  | succ r ih => rw [lower, Nat.pow_succ]; omega

theorem nofiber_min {n} (r : Nat) (w : Word n)
    (hc : Code r w) (hf : NoFiber w) (hw : 0<wt w) :
    lower r ≤ wt w := by
  induction n generalizing r with
  | zero =>
    cases w with | leaf b =>
      cases r with
      | zero => simp [lower]; omega
      | succ r => simp [Code] at hc; subst b; simp [wt] at hw
  | succ n ih =>
    cases r with
    | zero => simp [lower]; omega
    | succ r =>
      cases w with
      | node a b c d =>
        obtain ⟨ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := hc
        obtain ⟨nfa,nfb,nfc,nfd,nfall⟩ := hf
        simp only [wt] at hw ⊢
        have pairBound (x y : Word n) (hxy : x≠y)
            (hco : Code (r+1) (add x y)) :
            4^(r+1) ≤ wt x + wt y := by
          have hn : wt (add x y) ≠ 0 := fun hz => hxy ((xor_zero_iff x y).mp hz)
          have hm := min_weight (r+1) (add x y) hco (by omega)
          have hle := xor_weight x y
          omega
        have threeBound (x y : Word n) (hx : Code r x)
            (nfx : NoFiber x) (nfy : NoFiber y)
            (hxy : x≠y) (hco : Code (r+1) (add x y))
            (hp : 0 < 3*wt x + wt y) :
            lower (r+1) ≤ 3*wt x + wt y := by
          by_cases hz : wt x=0
          · have hpos : 0<wt y := by omega
            rw [add_zero_left x y hz] at hco
            have h := ih (r+1) y hco nfy hpos
            omega
          · have hpos : 0<wt x := by omega
            have hs := ih r x hx nfx hpos
            have hp := pairBound x y hxy hco
            rw [lower]
            omega
        rcases four_pattern a b c d with hp | ht
        · have hmax := lower_le_two (r+1)
          rcases hp with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
          · have h1 := pairBound a b p hab
            have h2 := pairBound c d q hcd
            omega
          · have h1 := pairBound a c p hac
            have h2 := pairBound b d q hbd
            omega
          · have h1 := pairBound a d p had
            have h2 := pairBound b c q hbc
            omega
        · rcases ht with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
          · subst b; subst c
            by_cases e : a=d
            · have z := nfall rfl rfl e
              subst d
              omega
            · have h := threeBound a d ha nfa nfd e had (by omega)
              omega
          · subst b; subst d
            by_cases e : a=c
            · have z := nfall rfl e rfl
              subst c
              omega
            · have h := threeBound a c ha nfa nfc e hac (by omega)
              omega
          · subst c; subst d
            by_cases e : a=b
            · have z := nfall e rfl rfl
              subst b
              omega
            · have h := threeBound a b ha nfa nfb e hab (by omega)
              omega
          · subst c; subst d
            by_cases e : b=a
            · have z := nfall e.symm e.symm e.symm
              subst b
              omega
            · have hb' : Code (r+1) (add b a) := by rw [add_comm]; exact hab
              have h := threeBound b a hb nfb nfa e hb' (by omega)
              omega

theorem lower_two : lower 2 =28 := by decide
theorem twenty_eight {n} (w : Word n) (hc : Code 2 w)
    (hf : NoFiber w) (hw : 0<wt w) : 28 ≤ wt w := by
  have h := nofiber_min 2 w hc hf hw
  simpa [lower_two] using h

theorem xor_swap {n} (a b c d : Word n) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  induction n with
  | zero =>
    cases a with | leaf a => cases b with | leaf b => cases c with | leaf c =>
      cases d with | leaf d => cases a <;> cases b <;> cases c <;> cases d <;> rfl
  | succ n ih =>
    cases a; cases b; cases c; cases d; simp [add, ih]

theorem xor_cancel_left {n} (a b c : Word n) :
    add (add a b) (add a c) = add b c := by
  induction n with
  | zero =>
    cases a with | leaf a => cases b with | leaf b => cases c with | leaf c =>
      cases a <;> cases b <;> cases c <;> rfl
  | succ n ih =>
    cases a; cases b; cases c; simp [add, ih]

theorem xor_cancel_right {n} (a b : Word n) :
    add (add a b) b = a := by
  induction n with
  | zero =>
    cases a with | leaf a => cases b with | leaf b => cases a <;> cases b <;> rfl
  | succ n ih =>
    cases a; cases b; simp [add, ih]

theorem code_add {n} (r : Nat) (a b : Word n)
    (ha : Code r a) (hb : Code r b) : Code r (add a b) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => trivial
    | succ r =>
      cases a with | leaf a => cases b with | leaf b =>
        simp [Code] at ha hb
        subst a; subst b; rfl
  | succ n ih =>
    cases r with
    | zero => trivial
    | succ r =>
      cases a with
      | node a1 a2 a3 a4 =>
        cases b with
        | node b1 b2 b3 b4 =>
          obtain ⟨a1c,a2c,a3c,a4c,a12,a13,a14,a23,a24,a34⟩ := ha
          obtain ⟨b1c,b2c,b3c,b4c,b12,b13,b14,b23,b24,b34⟩ := hb
          simp only [add, Code]
          refine ⟨ih r _ _ a1c b1c, ih r _ _ a2c b2c,
            ih r _ _ a3c b3c, ih r _ _ a4c b4c, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [xor_swap]; exact ih (r+1) _ _ a12 b12
          · rw [xor_swap]; exact ih (r+1) _ _ a13 b13
          · rw [xor_swap]; exact ih (r+1) _ _ a14 b14
          · rw [xor_swap]; exact ih (r+1) _ _ a23 b23
          · rw [xor_swap]; exact ih (r+1) _ _ a24 b24
          · rw [xor_swap]; exact ih (r+1) _ _ a34 b34

theorem code_mono {n} (r : Nat) (a : Word n)
    (ha : Code (r+1) a) : Code r a := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => trivial
    | succ r => cases a; exact ha
  | succ n ih =>
    cases r with
    | zero => trivial
    | succ r =>
      cases a with
      | node a b c d =>
        obtain ⟨h1,h2,h3,h4,h12,h13,h14,h23,h24,h34⟩ := ha
        exact ⟨ih r a h1,ih r b h2,ih r c h3,ih r d h4,
          ih (r+1) _ h12,ih (r+1) _ h13,ih (r+1) _ h14,
          ih (r+1) _ h23,ih (r+1) _ h24,ih (r+1) _ h34⟩

-- EZero tests all maximal-matching total parities recursively.
def EZero : {n : Nat} → Word n → Prop
  | 0, .leaf b => b=false
  | _+1, .node a b c d => EZero (add a b) ∧ EZero (add a c) ∧ EZero (add a d)

-- MZero additionally tests every active-coordinate marginal, conditioned
-- on every maximal-matching choice for all coordinates.
def MZero : {n : Nat} → Word n → Prop
  | 0, .leaf b => b=false
  | _+1, .node a b c d => EZero b ∧ EZero c ∧ EZero d ∧
      MZero (add a b) ∧ MZero (add a c) ∧ MZero (add a d)

theorem code_zero {n} (w : Word n) : Code 0 w := by
  cases w <;> trivial

theorem ezero_code {n} (w : Word n) (h : EZero w) : Code 1 w := by
  induction n with
  | zero => cases w; exact h
  | succ n ih =>
    cases w with
    | node a b c d =>
      obtain ⟨hab,hac,had⟩ := h
      have ab := ih _ hab
      have ac := ih _ hac
      have ad := ih _ had
      refine ⟨code_zero a,code_zero b,code_zero c,code_zero d,ab,ac,ad,?_,?_,?_⟩
      · have h := code_add 1 _ _ ab ac
        rwa [xor_cancel_left] at h
      · have h := code_add 1 _ _ ab ad
        rwa [xor_cancel_left] at h
      · have h := code_add 1 _ _ ac ad
        rwa [xor_cancel_left] at h

theorem mzero_code {n} (w : Word n) (h : MZero w) : Code 2 w := by
  induction n with
  | zero => cases w; exact h
  | succ n ih =>
    cases w with
    | node a b c d =>
      obtain ⟨hb,hc,hd,hab,hac,had⟩ := h
      have b1 := ezero_code b hb
      have c1 := ezero_code c hc
      have d1 := ezero_code d hd
      have ab := ih _ hab
      have ac := ih _ hac
      have ad := ih _ had
      have a1 := code_add 1 _ b (code_mono 1 _ ab) b1
      rw [xor_cancel_right] at a1
      refine ⟨a1,b1,c1,d1,ab,ac,ad,?_,?_,?_⟩
      · have h := code_add 2 _ _ ab ac
        rwa [xor_cancel_left] at h
      · have h := code_add 2 _ _ ab ad
        rwa [xor_cancel_left] at h
      · have h := code_add 2 _ _ ac ad
        rwa [xor_cancel_left] at h

theorem no_witness_lower_bound {n} (w : Word n) (hf : NoFiber w)
    (hm : MZero w) (hw : 0<wt w) : 28 ≤ wt w :=
  twenty_eight w (mzero_code w hm) hf hw

#print axioms code_add
#print axioms code_mono
#print axioms ezero_code
#print axioms mzero_code
#print axioms no_witness_lower_bound

def row (a b c d : Bool) : Word 1 :=
  .node (.leaf a) (.leaf b) (.leaf c) (.leaf d)
def crossA : Word 2 :=
  .node (row false true true true) (row true false false false)
    (row true false false false) (row true false false false)
def crossB : Word 2 :=
  .node (row true false false false) (row false true true true)
    (row false true true true) (row false true true true)
def sharp : Word 3 := .node crossA crossA crossA crossB
theorem sharp_weight : wt sharp = 28 := by decide
theorem sharp_accept : MZero sharp ∧ NoFiber sharp := by
  simp [sharp, crossA, crossB, row, MZero, EZero, add, NoFiber, wt]

#print axioms sharp_weight
#print axioms sharp_accept

#print axioms four_pattern
#print axioms lower_le_two
#print axioms nofiber_min
#print axioms twenty_eight

#print axioms xor_weight
#print axioms xor_zero_iff
#print axioms add_zero_left
#print axioms min_weight
end MaxMatchingCode

namespace FeasibleDependency
abbrev Edge := Nat × Nat
def triangles : List (List Nat) := [[0,2,7],[1,6,11],[3,8,13],[4,9,12],[5,10,14]]
def records : List (List Nat × List Nat) := [
 ([0,1,2,2,2],[3,5,11,13]),
 ([3,0,2,2,2],[2,4,12,14]),
 ([3,3,2,2,2],[1,3,5,12,14]),
 ([3,2,2,2,2],[0,2,4,11,13]),
 ([1,1,2,2,2],[2,4,6,11,13]),
 ([2,0,1,1,1],[7,9,12,14]),
 ([2,0,1,2,2],[4,7,12,14]),
 ([2,3,1,0,2],[0,5,7,13]),
 ([2,3,1,3,2],[0,4,6,8,13]),
 ([2,3,1,1,0],[0,6,8,12]),
 ([2,3,1,1,3],[0,5,7,9,12]),
 ([2,1,0,2,2],[4,6,11,14]),
 ([2,1,3,2,2],[3,5,7,11,14]),
 ([2,1,1,1,1],[6,8,10,12,14]),
 ([2,2,1,1,1],[0,7,9,11,13]),
 ([2,2,1,2,2],[0,4,7,11,13])]
def blue (s : List Nat) : List Edge :=
  (triangles.zip s).flatMap (fun (t,i) =>
    if i=0 then [] else
      let j := i-1
      [(t[(j+1)%3]!,t[(j+2)%3]!)])
def red (r : List Nat) : List Edge :=
  ((List.range 15).filter (fun i => !(r.contains i))).map (fun i => (i,(i+1)%15))
def degree (E : List Edge) (v : Nat) : Nat :=
  (E.filter (fun (a,b) => a==v || b==v)).length
def good (sr : List Nat × List Nat) : Bool :=
  (List.range 15).all (fun v => degree (red sr.2 ++ blue sr.1) v == 2)
def grow (E : List Edge) (m : Nat) : Nat :=
  E.foldl (fun s e =>
    let s := if m.testBit e.1 then s ||| (1 <<< e.2) else s
    if m.testBit e.2 then s ||| (1 <<< e.1) else s) m
def connected (sr : List Nat × List Nat) : Bool :=
  (List.range 15).foldl (fun m _ => grow (red sr.2 ++ blue sr.1) m) 1 == (1 <<< 15) - 1
def matchings : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => [1,2,3].flatMap (fun i => (matchings k).map (i :: ·))
def compat (s m : List Nat) : Bool :=
  (s.zip m).all (fun (x,y) => x==0 || x==y)
def totals (m : List Nat) : Nat :=
  (records.filter (fun sr => compat sr.1 m)).length
def marg (m : List Nat) (i : Nat) : Nat :=
  (records.filter (fun sr => compat sr.1 m && sr.1[i]! != 0)).length
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem relation_exact :
    records.length=16 ∧ records.all good=true ∧
    (records.filter connected).length=6 ∧
    (matchings 5).all (fun m => totals m % 2 == 0)=true ∧
    (matchings 5).any (fun m => (List.range 5).any (fun i => marg m i % 2 == 1))=true := by decide
#print axioms relation_exact
end FeasibleDependency
