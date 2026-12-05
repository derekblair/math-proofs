-- Checked together with the base and arithmetic models by verify-lean.sh.

namespace PetersenFiveCut

variable {V : Type*}

def boundaryEdges (inside : V → Bool) : List V → List (V×V)
  | [] => []
  | [_] => []
  | u::v::rest =>
    if inside u=inside v then boundaryEdges inside (v::rest)
    else (u,v)::boundaryEdges inside (v::rest)

def alternate (inside : V → Bool) : Bool → Bool → List (V×V) → Prop
  | initial, final, [] => initial=final
  | initial, final, (u,v)::rest =>
    inside u=initial ∧ inside v= !initial ∧ alternate inside (!initial) final rest

theorem boundary_alternates (inside : V → Bool) (initial : V) (rest : List V) :
    alternate inside (inside initial)
      (inside ((initial::rest).getLast (List.cons_ne_nil _ _)))
      (boundaryEdges inside (initial::rest)) := by
  induction rest generalizing initial with
  | nil => simp [boundaryEdges,alternate]
  | cons v tail ih =>
    by_cases same : inside initial=inside v
    · simpa [boundaryEdges,same] using (same.symm ▸ ih v :
        alternate inside (inside initial) (inside ((v::tail).getLast (List.cons_ne_nil _ _)))
          (boundaryEdges inside (v::tail)))
    · have toggle : inside v= !(inside initial) := by
        cases h : inside v <;> cases k : inside initial <;> simp_all
      have sub := ih v
      rw [toggle] at sub
      simpa [boundaryEdges,same,alternate,toggle] using sub

theorem boundary_edges_are_actual (inside : V → Bool) (R : V→V→Prop) (walk : List V)
    (chain : walk.IsChain R) :
    ∀ e∈boundaryEdges inside walk, R e.1 e.2 ∧ inside e.1≠inside e.2 := by
  induction walk with
  | nil => simp [boundaryEdges]
  | cons x tail ih =>
    cases tail with
    | nil => simp [boundaryEdges]
    | cons y ys =>
      obtain ⟨adj,move⟩ := List.isChain_cons_cons.mp chain
      intro e he
      by_cases s : inside x=inside y
      · exact ih move e (by simpa [boundaryEdges,s] using he)
      · simp only [boundaryEdges,ite_eq_right s,List.mem_cons] at he
        rcases he with rfl|he
        · exact ⟨adj,s⟩
        · exact ih move e he

theorem boundary_uses_endpoints (inside : V → Bool) (walk : List V) :
    ∀ e∈boundaryEdges inside walk, e.1∈walk ∧ e.2∈walk := by
  induction walk with
  | nil => simp [boundaryEdges]
  | cons x tail ih =>
    cases tail with
    | nil => simp [boundaryEdges]
    | cons y ys =>
      intro e he
      by_cases s : inside x=inside y
      · obtain ⟨a,b⟩ := ih e (by simpa [boundaryEdges,s] using he)
        exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩
      · simp only [boundaryEdges,ite_eq_right s,List.mem_cons] at he
        rcases he with rfl|he
        · simp
        · obtain ⟨a,b⟩ := ih e he
          exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩

/-- The choice of port label need only distinguish unordered cut edges.
A simple path cannot cross the same boundary port more than once. -/
theorem boundary_labels_unique {I : Type*} (inside : V → Bool) (R : V→V→Prop)
    (label : V×V→I) (walk : List V) (nd : walk.Nodup) (chain : walk.IsChain R)
    (port : ∀ u v w x, R u v → R w x → inside u≠inside v → inside w≠inside x → label (u,v)=label (w,x) →
      (u=w ∧ v=x) ∨ (u=x ∧ v=w)) :
    ((boundaryEdges inside walk).map label).Nodup := by
  induction walk with
  | nil => simp [boundaryEdges]
  | cons u us ih =>
    cases us with
    | nil => simp [boundaryEdges]
    | cons v vs =>
      obtain ⟨hu,hn⟩ := List.nodup_cons.mp nd
      obtain ⟨adj,move⟩ := List.isChain_cons_cons.mp chain
      unfold boundaryEdges
      split
      · exact ih hn move
      · next ne =>
        simp only [List.map_cons]
        refine List.nodup_cons.mpr ⟨?_,ih hn move⟩
        intro hm
        obtain ⟨⟨w,x⟩,he,eq⟩ := List.mem_map.mp hm
        obtain ⟨cj,hc⟩ := boundary_edges_are_actual inside R (v::vs) move (w,x) he
        obtain ⟨hw,hx⟩ := boundary_uses_endpoints inside (v::vs) (w,x) he
        rcases port u v w x adj cj ne hc eq.symm with ⟨rfl,_⟩|⟨rfl,_⟩
        · exact hu hw
        · exact hu hx

#print axioms boundary_alternates
#print axioms boundary_labels_unique
end PetersenFiveCut


namespace PetersenFiveCut

variable {V : Type*}

def runs (inside : V → Bool) (xs : List V) : List (List V) :=
  xs.splitBy (fun a b => inside a == inside b)

private theorem color_chain (inside : V → Bool) (xs : List V)
    (chain : xs.IsChain (fun a b => inside a=inside b)) :
    ∀ u∈xs, ∀ v∈xs, inside u=inside v := by
  have first : ∀ a rest, (a::rest).IsChain (fun a b => inside a=inside b) →
      ∀ u∈a::rest, inside a=inside u := by
    intro a rest
    induction rest generalizing a with
    | nil => intro _ u h; simpa using congrArg inside (List.mem_singleton.mp h).symm
    | cons b bs ih =>
      intro h u hu
      obtain ⟨ab,rest⟩ := List.isChain_cons_cons.mp h
      rcases List.mem_cons.mp hu with rfl|hu
      · rfl
      · exact ab.trans (ih b rest u hu)
  cases xs with
  | nil => simp
  | cons a rest =>
    intro u hu v hv
    exact (first a rest chain u hu).symm.trans (first a rest chain v hv)

theorem consecutive_runs (inside : V → Bool) (R : V→V→Prop) (xs : List V)
    (chain : xs.IsChain R) (nd : xs.Nodup) :
    let blocks := runs inside xs
    blocks.flatten = xs ∧ []∉blocks ∧
      blocks.Pairwise List.Disjoint ∧
      (∀ g∈blocks, g.IsChain R ∧ g.Nodup ∧ ∀ u∈g, ∀ v∈g, inside u=inside v) ∧
      blocks.IsChain (fun l₁ l₂ => ∀ᵉ (u ∈ l₁.getLast?) (v ∈ l₂.head?), R u v) ∧
      blocks.IsChain (fun l₁ l₂ => ∃ ha hb, inside (l₁.getLast ha) ≠ inside (l₂.head hb)) := by
  let B := runs inside xs
  have hflat : B.flatten=xs := List.flatten_splitBy _ _
  have nn : []∉B := List.nil_notMem_splitBy _ _
  have nD := List.nodup_flatten.mp (hflat.symm ▸ nd)
  obtain ⟨segments,join⟩ := (List.isChain_flatten nn).mp (hflat.symm ▸ chain)
  refine ⟨hflat,nn,nD.2,?_,join,?_⟩
  · intro g hg
    have c := List.isChain_of_mem_splitBy hg
    exact ⟨segments g hg,nD.1 g hg,color_chain inside g (c.imp (by simp))⟩
  · have g := List.isChain_getLast_head_splitBy (fun a b => inside a == inside b) xs
    refine g.imp ?_
    intro a b h
    obtain ⟨ha,hb,hc⟩ := h
    exact ⟨ha,hb,by simpa using hc⟩

#print axioms consecutive_runs
end PetersenFiveCut


namespace PetersenFiveBase

def inPort (l i : Nat) : Nat :=
  if i=0 then 2*(l-1)
  else if i<6 then 2*(l+i-6)+1
  else if i=6 then 0
  else 2*(i-7)+1

def outPort (n l i : Nat) : Nat :=
  if i=0 then 2*l
  else if i<6 then 2*(l+i-1)+1
  else if i=6 then 2*(n-1)
  else 2*(n+i-12)+1

private theorem strip_step_arithmetic {n l d j k : Nat} (dl : d≤5) (space : l+5≤n)
    (inside : j<l) (outside : l≤k) (exBound : k<n) :
    ((j+d)%n=k ∨ (k+d)%n=j) ↔ (j+d=k ∨ k+d=n+j) := by
  have left : j+d<n := by omega
  rw [Nat.mod_eq_of_lt left]
  by_cases w : k+d<n
  · rw [Nat.mod_eq_of_lt w]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : n≤k+d),Nat.mod_eq_of_lt (by omega : k+d-n<n)]
    omega

private theorem classify_step {n l x y : Nat} (hl : 5≤l) (space : l+5≤n)
    (hx : x<2*l) (hy : 2*l≤y) (hyn : y<2*n)
    (adj : allowed n x y) :
    ∃ i<12, inPort l i = x ∧ outPort n l i = y := by
  unfold allowed at adj
  rcases adj with ⟨sp,lay⟩ | ⟨lay,jump⟩
  · omega
  · by_cases outer : x%2=0
    · simp only [outer,ite_true] at jump
      have conditions := (strip_step_arithmetic (n:=n) (l:=l) (d:=1)
        (j:=x/2) (k:=y/2) (by omega) space (by omega) (by omega) (by omega)).mp jump
      rcases conditions with r|r
      · refine ⟨0,by decide,?_⟩
        simp [inPort,outPort]
        omega
      · refine ⟨6,by decide,?_⟩
        simp [inPort,outPort]
        omega
    · simp only [outer,ite_false] at jump
      have conditions := (strip_step_arithmetic (n:=n) (l:=l) (d:=5)
        (j:=x/2) (k:=y/2) (by omega) space (by omega) (by omega) (by omega)).mp jump
      rcases conditions with r|r
      · let i := y/2-l+1
        have h0 : i≠0 := by dsimp [i]; omega
        have h6 : i<6 := by dsimp [i]; omega
        refine ⟨i,by omega,?_⟩
        simp only [inPort,outPort,ite_eq_right h0,ite_eq_left h6]
        dsimp [i]
        omega
      · let i := x/2+7
        have h0 : i≠0 := by dsimp [i]; omega
        have h6 : ¬i<6 := by dsimp [i]; omega
        have hn : i≠6 := by dsimp [i]; omega
        refine ⟨i,by dsimp [i]; omega,?_⟩
        simp only [inPort,outPort,ite_eq_right h0,ite_eq_right h6,ite_eq_right hn]
        dsimp [i]
        omega

theorem ports_are_crossing_edges {n l i : Nat} (hl : 5≤l) (space:l+5≤n) (hi:i<12) :
    inPort l i < 2*l ∧ 2*l≤outPort n l i ∧ outPort n l i<2*n ∧
    allowed n (inPort l i) (outPort n l i) := by
  unfold inPort outPort
  by_cases k0 : i=0
  · simp only [ite_eq_left k0]
    refine ⟨by omega,by omega,by omega,?_⟩
    refine Or.inr ⟨by omega,?_⟩
    change (((2*(l-1))/2+(if (2*(l-1))%2=0 then 1 else 5))%n=(2*l)/2 ∨ _)
    rw [ite_eq_left (show (2*(l-1))%2=0 by omega)]
    left
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp only [ite_eq_right k0]
    by_cases k6 : i<6
    · simp only [ite_eq_left k6]
      refine ⟨by omega,by omega,by omega,?_⟩
      refine Or.inr ⟨by omega,?_⟩
      dsimp only
      rw [ite_eq_right (show ¬(2*(l+i-6)+1)%2=0 by omega)]
      left
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [ite_eq_right k6]
      by_cases e6 : i=6
      · simp only [ite_eq_left e6]
        refine ⟨by omega,by omega,by omega,?_⟩
        refine Or.inr ⟨by omega,?_⟩
        dsimp only
        right
        change ((2*(n-1))/2+1)%n=0
        have h : (2*(n-1))/2+1=n := by omega
        rw [h,Nat.mod_self]
      · simp only [ite_eq_right e6]
        refine ⟨by omega,by omega,by omega,?_⟩
        refine Or.inr ⟨by omega,?_⟩
        dsimp only
        rw [ite_eq_right (show ¬(2*(i-7)+1)%2=0 by omega)]
        right
        have h : (2*(n+i-12)+1)/2+5=n+(i-7) := by omega
        rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
        omega

theorem outPort_contract {n i : Nat} (hn : 71≤n) (hi : i<12) :
    outPort n 35 i - 60 = outPort (n-30) 5 i := by
  by_cases a : i=0
  · simp [outPort,a]
  by_cases b : i<6
  · simp [outPort,a,b]
    omega
  by_cases c : i=6
  · simp [outPort,a,b,c]
    omega
  · simp [outPort,a,b,c]
    omega

#print axioms classify_step
#print axioms ports_are_crossing_edges
#print axioms outPort_contract
end PetersenFiveBase


namespace PetersenFiveBase

theorem outside_port_injective {n l i j : Nat} (hl:5≤l) (space : l+10≤n)
    (hi:i<12) (hj:j<12) (e : outPort n l i=outPort n l j) : i=j := by
  by_cases i0 : i=0 <;> by_cases j0 : j=0 <;>
    by_cases ia : i<6 <;> by_cases ja : j<6 <;>
    by_cases i6 : i=6 <;> by_cases j6 : j=6 <;>
    simp [outPort,i0,j0,ia,ja,i6,j6] at e <;> omega

theorem actual_cut_port {n l u v : Nat} (hl:5≤l) (space:l+10≤n)
    (hi:u<2*l) (ho:2*l≤v) (hv:v<2*n) :
    allowed n u v ↔ ∃! i, i<12 ∧ inPort l i=u ∧ outPort n l i=v := by
  constructor
  · intro adj
    obtain ⟨i,ib,ix,iy⟩ := classify_step hl (by omega) hi ho hv adj
    refine ⟨i,⟨ib,ix,iy⟩,?_⟩
    intro j hj
    exact outside_port_injective hl space hj.1 ib (hj.2.2.trans iy.symm)
  · rintro ⟨i,⟨ib,ix,iy⟩,_⟩
    have h := (ports_are_crossing_edges (n:=n) (l:=l) hl (by omega) ib).2.2.2
    simpa [ix,iy] using h

theorem exterior_allowed {n u v : Nat} (hn:71≤n) (hu:70≤u) (hv:70≤v)
    (uh:u<2*n) (vh:v<2*n) : allowed n u v ↔ allowed (n-30) (u-60) (v-60) := by
  have du : (u-60)/2=u/2-30 := by omega
  have dv : (v-60)/2=v/2-30 := by omega
  have lu : (u-60)%2=u%2 := by omega
  have lv : (v-60)%2=v%2 := by omega
  unfold allowed
  simp only [du,dv,lu,lv]
  let p := if u%2=0 then 1 else 5
  change _ ∨ (u%2=v%2 ∧ ((u/2+p)%n=v/2 ∨ (v/2+p)%n=u/2)) ↔
    _ ∨ (u%2=v%2 ∧ ((u/2-30+p)%(n-30)=v/2-30 ∨ (v/2-30+p)%(n-30)=u/2-30))
  have pb : p≤5 := by dsimp [p]; split <;> omega
  rw [PetersenFiveGeometry.exterior_step hn (by omega : 35≤u/2) (by omega : 35≤v/2)
      (by omega : u/2<n) (by omega : v/2<n) pb]
  rw [PetersenFiveGeometry.exterior_step hn (by omega : 35≤v/2) (by omega : 35≤u/2)
      (by omega : v/2<n) (by omega : u/2<n) pb]
  have spoke : u/2=v/2 ↔ u/2-30=v/2-30 := by omega
  rw [spoke]

#print axioms outside_port_injective
#print axioms actual_cut_port
#print axioms exterior_allowed
end PetersenFiveBase


namespace PetersenFiveBase

private theorem key_distinct_and_parity {n q a b : Nat} (h : (q,a,b)∈wanted n) :
    (q≠0 ∨ a≠b) ∧ (n%2=0 → (q+b+a)%2=1) := by
  unfold wanted at h
  obtain ⟨x,_,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨v,_,eq⟩ := List.mem_filterMap.mp hit
  obtain ⟨aa,bb⟩ := v
  change (if (x=0 ∧ aa=bb) ∨ (n%2=0 ∧ (x+bb+aa)%2=0)
      then none else some (x,aa,bb)) = some (q,a,b) at eq
  split at eq
  · contradiction
  · rename_i good
    have e := Option.some.inj eq
    have eqx : x=q := congrArg Prod.fst e
    have eqa : aa=a := congrArg (fun p => p.2.1) e
    have eqb : bb=b := congrArg (fun p => p.2.2) e
    subst x; subst aa; subst bb
    constructor
    · by_cases q0 : q=0
      · exact Or.inr (fun same => good (Or.inl ⟨q0,same⟩))
      · exact Or.inl q0
    · intro even
      by_contra n1
      exact good (Or.inr ⟨even,by omega⟩)

def LiftStrip : Prop :=
  ∀ (n : Nat) (hn : 71 ≤ n) (s t : Fin (2*n)) (hs : 70 ≤ s.1) (ht : 70 ≤ t.1),
    (∃ p : (graph (n-30) (by omega)).Walk
        ⟨s.1-60,by have := s.2; omega⟩ ⟨t.1-60,by have := t.2; omega⟩, p.IsHamiltonian) →
    ∃ p : (graph n (by omega)).Walk s t, p.IsHamiltonian

/-- The full fixed-jump statement reduces to the single graph-level splice
for endpoint-free strips; no assumptions on an unknown period or large-order
base are needed. -/
theorem all_orders_of_splice (table : List (Nat × List Witness)) (cert : verifyWindow table=true)
    (splice : LiftStrip) (n : Nat) (hn : 12 ≤ n)
    (s t : Fin (2*n)) (ne : s≠t) (good : admissible n s.1 t.1) :
    ∃ p : (graph n hn).Walk s t, p.IsHamiltonian := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤70
    · exact checked_base_window_arbitrary_endpoints table cert hn small s t ne good
    · have big : 71≤n := by omega
      apply all_endpoints_of_normalized hn _ s t ne good
      intro q a b ha hb key
      obtain ⟨near,a1,b1⟩ := orbitBound key
      obtain ⟨distinct,color⟩ := key_distinct_and_parity key
      have room := PetersenFiveGeometry.untouched_interval big near
      let S : Fin (2*n) := ⟨70+a,by omega⟩
      let T : Fin (2*n) := ⟨2*(q+35)+b,by omega⟩
      have Sd : 70≤S.1 := by dsimp [S]; omega
      have Td : 70≤T.1 := by dsimp [T]; omega
      let sm : Fin (2*(n-30)) := ⟨S.1-60,by have := S.2; omega⟩
      let tm : Fin (2*(n-30)) := ⟨T.1-60,by have := T.2; omega⟩
      have sn : sm≠tm := by
        intro eq
        have v := congrArg Fin.val eq
        dsimp [sm,tm,S,T] at v
        rcases distinct with dj|layers <;> omega
      have col : admissible (n-30) sm.1 tm.1 := by
        intro even
        have c := color (show n%2=0 by omega)
        dsimp [sm,tm,S,T]
        have firstCol : (70+a-60)/2=5 := by omega
        have firstLayer : (70+a-60)%2=a := by omega
        have lastCol : (2*(q+35)+b-60)/2=q+5 := by omega
        have lastLayer : (2*(q+35)+b-60)%2=b := by omega
        rw [firstCol,firstLayer,lastCol,lastLayer]
        omega
      have lower := ih (n-30) (by omega) (by omega) sm tm sn col
      obtain ⟨p,hp⟩ := splice n big S T Sd Td lower
      have backFirst : spinHom hn (n-35) S=⟨a,ha⟩ := Fin.ext (by
        change 2*((((70+a)/2)+(n-35))%n)+(70+a)%2=a
        rw [show (70+a)/2+(n-35)=n by omega,Nat.mod_self]
        omega)
      have backLast : spinHom hn (n-35) T=⟨2*q+b,hb⟩ := Fin.ext (by
        change 2*((((2*(q+35)+b)/2)+(n-35))%n)+(2*(q+35)+b)%2=2*q+b
        rw [show (2*(q+35)+b)/2+(n-35)=q+n by omega,Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : q<n)]
        omega)
      have moved : ∃ p : (graph n hn).Walk (spinHom hn (n-35) S) (spinHom hn (n-35) T),
          p.IsHamiltonian :=
        ⟨p.map (spinHom hn (n-35)),preserves_hamilton _ (spinHom_inj hn (by omega)) hp⟩
      rw [backFirst,backLast] at moved
      exact moved

#print axioms all_orders_of_splice
end PetersenFiveBase

namespace PetersenFiveCut

variable {V : Type*}

/-- Every interior run of a path whose two endpoints lie outside has a
contiguous two-sided frame, retaining both actual crossing edges. -/
theorem framed_interior_run (inside : V→Bool) (R : V→V→Prop)
    (xs : List V) (s t : V) (hs : xs.head?=some s) (ht : xs.getLast?=some t)
    (so:inside s=false) (outsideT:inside t=false) (chain:xs.IsChain R) (nd:xs.Nodup)
    (g : List V) (hg:g∈runs inside xs) (gi : ∀ x∈g, inside x=true) :
    ∃ u v, inside u=false ∧ inside v=false ∧ (u::g++[v]) <:+: xs := by
  let B := runs inside xs
  obtain ⟨flat,nn,_,_,_,alt⟩ := consecutive_runs inside R xs chain nd
  change B.flatten=xs at flat
  change []∉B at nn
  have gn : g≠[] := fun z => nn (z ▸ hg)
  obtain ⟨pref,suff,slots⟩ := List.mem_iff_append.mp hg
  change B=pref++g::suff at slots
  have explicit : xs=pref.flatten++g++suff.flatten := by
    rw [←flat,slots]
    simp [List.flatten_append,List.append_assoc]
  have pre : pref≠[] := by
    intro zero
    have begin' : g.head?=some s := by
      rw [explicit,zero,List.flatten_nil,List.nil_append,List.head?_append_of_ne_nil _ gn] at hs
      exact hs
    have yes := gi s (List.mem_of_mem_head? (by rw [begin']; simp))
    rw [so] at yes
    contradiction
  have post : suff≠[] := by
    intro zero
    have end' : g.getLast?=some t := by
      rw [explicit,zero,List.flatten_nil,List.append_nil,List.getLast?_append_of_ne_nil _ gn] at ht
      exact ht
    have yes := gi t (List.mem_of_getLast? end')
    rw [outsideT] at yes
    contradiction
  let L := pref.getLast pre
  let T := suff.head post
  have pr : pref=pref.dropLast++[L] := (List.dropLast_append_getLast pre).symm
  have sr : suff=T::suff.tail := (List.cons_head_tail post).symm
  have hl : L∈B := by rw [slots]; exact List.mem_append_left _ (List.getLast_mem _)
  have hr : T∈B := by rw [slots]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.head_mem _))
  have ln : L≠[] := fun z => nn (z ▸ hl)
  have tn : T≠[] := fun z => nn (z ▸ hr)
  let u := L.getLast ln
  let v := T.head tn
  have shape : B=pref.dropLast++L::g::T::suff.tail := by
    rw [slots,pr,sr]
    simp [List.append_assoc]
  have adjacent : (L::g::T::suff.tail).IsChain
      (fun l r => ∃ ha hb, inside (l.getLast ha)≠inside (r.head hb)) := by
    have h : B.IsChain (fun l r => ∃ ha hb, inside (l.getLast ha)≠inside (r.head hb)) := alt
    rw [shape] at h
    exact h.right_of_append
  obtain ⟨⟨lp,gp,gap1⟩,rest⟩ := List.isChain_cons_cons.mp adjacent
  obtain ⟨⟨gl,tp,gap2⟩,_⟩ := List.isChain_cons_cons.mp rest
  have so' : inside u=false := by
    have e := gi (g.head gp) (List.head_mem gp)
    change inside u≠inside (g.head gp) at gap1
    rw [e] at gap1
    cases h : inside u with
    | false => rfl
    | true => exact (gap1 h).elim
  have to' : inside v=false := by
    have e := gi (g.getLast gl) (List.getLast_mem gl)
    change inside (g.getLast gl)≠inside v at gap2
    rw [e] at gap2
    cases h : inside v with
    | false => rfl
    | true => exact (gap2 h.symm).elim
  refine ⟨u,v,so',to',?_⟩
  refine ⟨pref.dropLast.flatten++L.dropLast,T.tail++suff.tail.flatten,?_⟩
  have lsplit : L=L.dropLast++[u] := (List.dropLast_append_getLast ln).symm
  have tsplit : T=v::T.tail := (List.cons_head_tail tn).symm
  rw [←flat,shape]
  simp only [List.flatten_append,List.flatten_cons]
  rewrite [lsplit,tsplit]
  simp [List.append_assoc]

#print axioms framed_interior_run
end PetersenFiveCut
