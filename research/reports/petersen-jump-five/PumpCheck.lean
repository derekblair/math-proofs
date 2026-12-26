import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Lean.Elab.Tactic.Omega

namespace PetersenFivePump

def B := 12

def insideNbr (l mask : Nat) (a : Array Nat) (u : Nat) : List Nat :=
  let j := u/2
  let c := a[j]!
  let e := 2*l
  if u%2=0 then
    (if j=0 then (if mask.testBit 0 then [e+6] else [])
      else if a[j-1]!.testBit 0 then [2*(j-1)] else []) ++
    (if c.testBit 0 then [if j+1<l then 2*(j+1) else e] else []) ++
    (if c.testBit 2 then [u+1] else [])
  else
    (if j<5 then (if mask.testBit (j+1) then [e+7+j] else [])
      else if a[j-5]!.testBit 1 then [2*(j-5)+1] else []) ++
    (if c.testBit 1 then [if j+5<l then 2*(j+5)+1 else e+1+j+5-l] else []) ++
    (if c.testBit 2 then [u-1] else [])

def exitNbr (l mask : Nat) (a : Array Nat) (i : Nat) : List Nat :=
  if i=0 then (if a[l-1]!.testBit 0 then [2*(l-1)] else [])
  else if i<6 then
    let j:=l+i-6
    if a[j]!.testBit 1 then [2*j+1] else []
  else if i=6 then (if mask.testBit 0 then [0] else [])
  else if i<12 then (if mask.testBit (i-6) then [2*(i-7)+1] else [])
  else []

def follow (l mask : Nat) (a:Array Nat) : Nat → Nat → Nat → Nat → Option (Nat×Nat)
  | 0, _, _, _ => none
  | fuel+1, prev, u, seen =>
    if seen.testBit u then none
    else
      let seen := seen + 2^u
      if 2*l≤u then some (u-2*l,seen)
      else
        match (insideNbr l mask a u).filter (· != prev) with
        | [v] => follow l mask a fuel u v seen
        | _ => none

def trace (l mask : Nat) (a : Array Nat) : Nat → Nat → Nat → Array Nat → Option (Array Nat)
  | 0, _, seen, p =>
    if (List.range (2*l)).all (fun u => seen.testBit u) then some p else none
  | fuel+1, j, seen, p =>
    if seen.testBit (2*l+j) then trace l mask a fuel (j+1) seen p
    else match exitNbr l mask a j with
    | [] => trace l mask a fuel (j+1) seen p
    | [u] =>
      match follow l mask a (2*l+1) (2*l+j) u (seen+2^(2*l+j)) with
      | some (v,z) => trace l mask a fuel (j+1) z ((p.set! j v).set! v j)
      | none => none
    | _ => none

def literal (l mask : Nat) (data : List Nat) : Option (Array Nat) :=
  let a := data.toArray
  if data.length≠l then none
  else if !(data.all (fun b => decide (b<8))) then none
  else if !((List.range (2*l)).all (fun u => decide ((insideNbr l mask a u).length=2))) then none
  else trace l mask a 12 0 0 (Array.replicate 12 B)

def oldWord (spokes : Nat) : Nat → Nat → Nat → Option (List Nat)
  | 0, _, _ => some []
  | l+1, col, mask =>
    let a:=mask%2; let x:=mask/2%2; let s:=spokes/2^col%2
    let b:=2-a-s; let y:=2-x-s
    if b>1 ∨ y>1 then none
    else (oldWord spokes l (col+1) (mask/4*2+b+32*y)).map ((b+2*y+4*s)::·)

def perfect : Nat → List Nat → Array Nat → List (Array Nat)
  | _, [], E => [E]
  | 0, _::_, _ => []
  | f+1, a::xs, E =>
    xs.flatMap (fun b => perfect f (xs.erase b) ((E.set! a b).set! b a))

def sameSupport (p q : Array Nat) : Bool :=
  (List.range 12).all (fun i => decide (p[i]!<B ↔ q[i]!<B))

def joins (M E : Array Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | f+1, v, left =>
    let x := E[v]!
    if x=13 then decide (left=0)
    else if x≥B then false
    else
      let y:=M[x]!
      if y≥B then false else joins M E f y (left-2)


def route (M E : Array Nat) : Nat → Nat → List Nat
  | 0, v => [v]
  | f+1, v =>
    let x := E[v]!
    if x=13 then [v,x] else v::x::route M E f M[x]!

def edgeTest (M E : Array Nat) (x y : Nat) : Bool :=
  decide ((x<14 ∧ E[x]! = y) ∨ (x<12 ∧ y<12 ∧ M[x]! = y))

def steps (M E : Array Nat) : List Nat → Bool
  | [] => true
  | [_] => true
  | a::b::xs => edgeTest M E a b && steps M E (b::xs)

abbrev supported (M : Array Nat) (x : Nat) : Prop :=
  (x<12 ∧ M[x]!<12) ∨ x=12 ∨x=13

def explicitRoute (M E : Array Nat) : Bool :=
  let p := route M E 8 12
  decide (p.head?=some 12 ∧ p.getLast?=some 13) &&
  steps M E p &&
  (List.range 14).all (fun x => !(decide (supported M x)) || p.contains x)

theorem steps_sound (M E : Array Nat) :
    ∀ p, steps M E p = true →
      p.IsChain (fun a b => (a<14 ∧ E[a]! = b) ∨ (a<12 ∧ b<12 ∧ M[a]! = b))
  | [], _ => by simp
  | [_], _ => by simp
  | a::b::xs, h => by
    have h2 : edgeTest M E a b = true ∧ steps M E (b::xs) = true := by
      simpa only [steps, Bool.and_eq_true] using h
    exact List.IsChain.cons_cons (of_decide_eq_true h2.1) (steps_sound M E (b::xs) h2.2)

theorem route_sound (M E : Array Nat) (h : explicitRoute M E = true) :
    ∃ p : List Nat,
      p.head?=some 12 ∧ p.getLast?=some 13 ∧
      p.IsChain (fun a b => (a<14 ∧ E[a]! = b) ∨ (a<12 ∧ b<12 ∧ M[a]! = b)) ∧
      ∀ x, supported M x → x∈p := by
  let p := route M E 8 12
  change (decide (p.head? = some 12 ∧ p.getLast? = some 13) &&
    steps M E p && (List.range 14).all
    (fun x => !decide (supported M x) || p.contains x)) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨p,h.1.1.1,h.1.1.2,steps_sound M E p h.1.2,?_⟩
  intro x hx
  have hbound : x<14 := by
    unfold supported at hx
    omega
  have hi := (List.all_eq_true.mp h.2) x (List.mem_range.mpr hbound)
  simpa [hx] using hi

#print axioms route_sound

def lifted (old : Array Nat) (new : List (Array Nat)) : Bool :=
  if new.contains old then true else
    let xs := (List.range 12).filter (fun i => decide (old[i]!<B))
    let es := perfect 7 (xs++[12,13]) (Array.replicate 14 14)
    es.all (fun E =>
      !(joins old E 8 12 xs.length) ||
        new.any (fun z => sameSupport old z && explicitRoute z E))

def test (mask : Nat) (codes : List (List Nat)) : Bool :=
  let v := codes.map (literal 35 mask)
  (v.all Option.isSome) &&
    (List.range 32).all (fun s =>
       match (oldWord s 5 0 mask).bind (literal 5 mask) with
       | none => true
       | some p => lifted p (v.filterMap id))

end PetersenFivePump


namespace PetersenFiveMatching

variable {A : Type*} [DecidableEq A]

def pairings : Nat → List A → List (List (A×A))
  | _, [] => [[]]
  | 0, _::_ => []
  | n+1, a::xs =>
      xs.flatMap (fun b => (pairings n (xs.erase b)).map ((a,b)::·))

/-- Enumeration of exterior matchings is complete for every fixed-point-free
involution on the finite list of available labels. -/
theorem pairings_complete (f : A → A) (fuel : Nat) (ss : List A)
    (hs : ss.Nodup) (hl : ss.length ≤ 2*fuel)
    (hm : ∀ x∈ss, f x∈ss) (hi : ∀ x∈ss, f (f x)=x)
    (hf : ∀ x∈ss, f x≠x) :
    ∃ p∈pairings fuel ss,
      (∀ e∈p, e.1∈ss ∧ e.2∈ss ∧ f e.1=e.2 ∧ f e.2=e.1) ∧
      (∀ x∈ss, (x,f x)∈p ∨ (f x,x)∈p) := by
  induction fuel generalizing ss with
  | zero =>
    have hnil : ss=[] := List.length_eq_zero_iff.1 (by omega)
    subst ss
    exact ⟨[],by simp [pairings]⟩
  | succ fuel ih =>
    cases ss with
    | nil => exact ⟨[],by simp [pairings]⟩
    | cons a xs =>
      obtain ⟨hx,hn⟩ := List.nodup_cons.1 hs
      let b:=f a
      have na : b≠a := hf a (by simp)
      have fb : f b=a := hi a (by simp)
      have bm : b ∈ xs := by
        rcases List.mem_cons.1 (hm a (by simp)) with h|h
        · exact (na h).elim
        · exact h
      let ys:=xs.erase b
      have hyinv : ∀ x∈ys, f (f x)=x := by
        intro x h
        exact hi x (List.mem_cons_of_mem a (List.mem_of_mem_erase h))
      have hyfix : ∀ x∈ys, f x≠x := by
        intro x h
        exact hf x (List.mem_cons_of_mem a (List.mem_of_mem_erase h))
      have hyclosed : ∀ x∈ys, f x∈ys := by
        intro x h
        obtain ⟨nb,hmx⟩ := hn.mem_erase_iff.1 h
        have hix := hi x (List.mem_cons_of_mem a hmx)
        have nea : f x≠a := by
          intro h
          rw [h] at hix
          exact nb hix.symm
        have neb : f x≠b := by
          intro h
          rw [h,fb] at hix
          exact hx (hix.symm ▸ hmx)
        have inx : f x∈xs := by
          rcases List.mem_cons.1 (hm x (List.mem_cons_of_mem a hmx)) with h|h
          · exact (nea h).elim
          · exact h
        exact hn.mem_erase_iff.2 ⟨neb,inx⟩
      have hylen : ys.length≤2*fuel := by
        dsimp [ys]
        rw [List.length_erase_of_mem bm]
        simp only [List.length_cons] at hl
        omega
      obtain ⟨p,hp,good,coverage⟩ := ih ys (hn.erase b) hylen hyclosed hyinv hyfix
      refine ⟨(a,b)::p, ?_, ?_, ?_⟩
      · simp only [pairings, List.mem_flatMap, List.mem_map]
        exact ⟨b,bm,p,hp,rfl⟩
      · intro e he
        rcases List.mem_cons.1 he with rfl|he
        · exact ⟨by simp,List.mem_cons_of_mem _ bm,rfl,fb⟩
        · obtain ⟨ea,eb,eg,eh⟩ := good e he
          exact ⟨List.mem_cons_of_mem _ (List.mem_of_mem_erase ea),
            List.mem_cons_of_mem _ (List.mem_of_mem_erase eb),eg,eh⟩
      · intro x h
        rcases List.mem_cons.1 h with rfl|h
        · exact Or.inl (by simp [b])
        · by_cases eq : x=b
          · subst x
            exact Or.inr (by simp [fb])
          · have xm : x∈ys := hn.mem_erase_iff.2 ⟨eq,h⟩
            rcases coverage x xm with h|h
            · exact Or.inl (List.mem_cons_of_mem _ h)
            · exact Or.inr (List.mem_cons_of_mem _ h)

#print axioms pairings_complete
end PetersenFiveMatching

namespace PetersenFiveMatching

def place (a b : Nat) (E : Array Nat) : Array Nat := (E.set! a b).set! b a

def fill (E : Array Nat) : List (Nat×Nat) → Array Nat
  | [] => E
  | (a,b)::p => fill (place a b E) p

theorem place_size (a b : Nat) (E : Array Nat) :
    (place a b E).size = E.size := by simp [place]

private theorem lookup {a b i : Nat} {E : Array Nat} (ha:a<E.size) (hi:i<E.size) :
    (E.set! a b)[i]! = if a=i then b else E[i]! := by
  rw [Array.set!, Array.setIfInBounds, dif_pos ha]
  simp [getElem!_pos, hi, Array.getElem_set]

theorem lookup_place {a b i : Nat} {E : Array Nat}
    (ha:a<E.size) (hb:b<E.size) (hi:i<E.size) :
    (place a b E)[i]! = if b=i then a else if a=i then b else E[i]! := by
  unfold place
  rw [lookup (by simpa) (by simpa), lookup ha hi]

theorem fill_value (f : Nat → Nat) (i : Nat) (pairs : List (Nat×Nat))
    (E : Array Nat) (hi:i<E.size)
    (good : ∀ e∈pairs, e.1<E.size ∧ e.2<E.size ∧ f e.1=e.2 ∧ f e.2=e.1)
    (known : E[i]! = f i ∨ (i,f i)∈pairs ∨ (f i,i)∈pairs) :
    (fill E pairs)[i]! = f i := by
  induction pairs generalizing E with
  | nil => simpa [fill] using known
  | cons e rest ih =>
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,fa,fb⟩ := good (a,b) (by simp)
    have hsize := place_size a b E
    have hh : i < (place a b E).size := by simpa [hsize]
    have gd : ∀ e∈rest, e.1<(place a b E).size ∧ e.2<(place a b E).size ∧ f e.1=e.2 ∧ f e.2=e.1 := by
      intro e he
      simpa [hsize] using good e (List.mem_cons_of_mem _ he)
    have hv : (place a b E)[i]! = f i ∨ (i,f i)∈rest ∨ (f i,i)∈rest := by
      by_cases bi : b=i
      · left
        rw [lookup_place ha hb hi, if_pos bi, ← bi, fb]
      by_cases ai : a=i
      · left
        rw [lookup_place ha hb hi, if_neg bi, if_pos ai, ← ai, fa]
      rcases known with k|k|k
      · exact Or.inl (by simpa [lookup_place ha hb hi,bi,ai] using k)
      · rcases List.mem_cons.1 k with h|h
        · exact (ai (congrArg Prod.fst h).symm).elim
        · exact Or.inr (Or.inl h)
      · rcases List.mem_cons.1 k with h|h
        · exact (bi (congrArg Prod.snd h).symm).elim
        · exact Or.inr (Or.inr h)
    exact ih (place a b E) hh gd hv

theorem array_representation (fuel : Nat) (s : List Nat) (E : Array Nat) :
    PetersenFivePump.perfect fuel s E = (pairings fuel s).map (fill E) := by
  induction fuel generalizing s E with
  | zero => cases s <;> rfl
  | succ n ih =>
    cases s with
    | nil => rfl
    | cons a ss =>
      simp only [PetersenFivePump.perfect, pairings, List.map_flatMap]
      apply congrArg (fun q => ss.flatMap q)
      funext b
      rw [ih]
      simp only [List.map_map, Function.comp_def, fill, place]

theorem every_exterior_array (f : Nat → Nat) (fuel : Nat) (s : List Nat)
    (E : Array Nat) (hs:s.Nodup) (hlen:s.length≤2*fuel)
    (small : ∀ i∈s, i<E.size)
    (maps : ∀ i∈s, f i∈s) (inv : ∀ i∈s, f (f i)=i)
    (fixed : ∀ i∈s, f i≠i) :
    ∃ A∈PetersenFivePump.perfect fuel s E, ∀ i∈s, A[i]! = f i := by
  obtain ⟨p,hp,g,c⟩ := pairings_complete f fuel s hs hlen maps inv fixed
  refine ⟨fill E p, ?_,?_⟩
  · rw [array_representation]
    exact List.mem_map.2 ⟨p,hp,rfl⟩
  · intro i hi
    apply fill_value f i p E (small i hi) (fun e z => ?_) (Or.inr (c i hi))
    obtain ⟨a,b,c,d⟩ := g e z
    exact ⟨small _ a,small _ b,c,d⟩

#print axioms array_representation
#print axioms every_exterior_array
end PetersenFiveMatching
