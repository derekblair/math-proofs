-- Checked with the actual graph and literal strip models by verify-lean.sh.

namespace PetersenFiveCut

variable {V : Type*} {G : SimpleGraph V} {s t : V}

def followsEdge (p : G.Walk s t) (u v : V) : Prop :=
  ∃ i<p.length, (p.getVert i=u ∧ p.getVert (i+1)=v) ∨
    (p.getVert i=v ∧ p.getVert (i+1)=u)

theorem followsEdge_symm (p : G.Walk s t) {u v : V} : followsEdge p u v ↔ followsEdge p v u := by
  unfold followsEdge
  simp only [or_comm]

theorem followsEdge_adj {p : G.Walk s t} {u v : V} (h : followsEdge p u v) : G.Adj u v := by
  obtain ⟨i,hi,e|e⟩ := h
  · simpa only [e.1,e.2] using p.adj_getVert_succ hi
  · simpa only [e.1,e.2] using (p.adj_getVert_succ hi).symm

theorem internal_path_has_two_neighbors [DecidableEq V] (p : G.Walk s t)
    (hp : p.IsHamiltonian) (u : V) (hs:u≠s) (ht:u≠t) :
    ∃ a b, a≠b ∧ ∀ v, followsEdge p u v ↔ v=a ∨ v=b := by
  obtain ⟨j,eq,hj⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hp.mem_support u)
  have j0:j≠0 := by
    intro h; subst j
    exact hs (by simpa using eq.symm)
  have jL:j≠p.length := by
    intro h; subst j
    exact ht (by simpa using eq.symm)
  let a := p.getVert (j-1)
  let b := p.getVert (j+1)
  have adjBefore : j-1+1=j := by omega
  have different : a≠b := by
    intro eq
    have h := hp.isPath.getVert_injOn (show j-1≤p.length from by omega)
      (show j+1≤p.length from by omega) eq
    omega
  refine ⟨a,b,different,?_⟩
  intro v
  constructor
  · rintro ⟨i,hi,e|e⟩
    · have ij := hp.isPath.getVert_injOn (show i≤p.length from by omega) hj (e.1.trans eq.symm)
      subst i
      exact Or.inr e.2.symm
    · have ij := hp.isPath.getVert_injOn (show i+1≤p.length from by omega) hj (e.2.trans eq.symm)
      have ib : i=j-1 := by omega
      exact Or.inl (by simpa [a,ib] using e.1.symm)
  · rintro (rfl|rfl)
    · exact ⟨j-1,by omega,Or.inr ⟨rfl,by rw [adjBefore]; exact eq⟩⟩
    · exact ⟨j,by omega,Or.inl ⟨eq,rfl⟩⟩

theorem first_path_neighbor [DecidableEq V] (p : G.Walk s t) (hp : p.IsPath)
    (hst:s≠t) :
    ∀ v, followsEdge p s v ↔ v=p.getVert 1 := by
  have len : 0<p.length := by
    by_contra! h
    have h' : p.length=0 := by omega
    exact hst (by simpa [h'] using p.getVert_length)
  intro v
  constructor
  · rintro ⟨i,hi,e|e⟩
    · have ij := hp.getVert_injOn (show i≤p.length from by omega)
        (show 0≤p.length from by omega) (by simpa using e.1)
      simpa [ij] using e.2.symm
    · have ij := hp.getVert_injOn (show i+1≤p.length from by omega)
        (show 0≤p.length from by omega) (by simpa using e.2)
      omega
  · rintro rfl
    exact ⟨0,len,Or.inl ⟨by simp,rfl⟩⟩

#print axioms internal_path_has_two_neighbors
#print axioms first_path_neighbor
end PetersenFiveCut


namespace PetersenFiveBase

def hop (u : Nat) : Nat := if u%2=0 then 1 else 5
def prevVertex (n u : Nat) : Nat := 2*((u/2+n-hop u)%n)+u%2
def nextVertex (n u : Nat) : Nat := 2*((u/2+hop u)%n)+u%2
def spokeVertex (u : Nat) : Nat := if u%2=0 then u+1 else u-1

private theorem inverse_hop {n j k h : Nat} (hj:j<n) (hk:k<n) (hn:h<n)
    (step:(k+h)%n=j) : (j+n-h)%n=k := by
  by_cases before : k+h<n
  · rw [Nat.mod_eq_of_lt before] at step
    rw [show j+n-h=k+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ k+h), Nat.mod_eq_of_lt (by omega : k+h-n<n)] at step
    rw [show j+n-h=k by omega,Nat.mod_eq_of_lt hk]

theorem only_three_neighbors {n u v : Nat} (hn : 12 ≤ n) (hu:u<2*n) (hv:v<2*n)
    (e : allowed n u v) : v=prevVertex n u ∨ v=nextVertex n u ∨ v=spokeVertex u := by
  unfold allowed at e
  rcases e with ⟨columns,colors⟩|⟨colors,d⟩
  · right; right
    unfold spokeVertex
    split <;> omega
  · change ((u/2+hop u)%n=v/2 ∨ (v/2+hop u)%n=u/2) at d
    rcases d with f|b
    · right; left
      unfold nextVertex
      rw [f]
      omega
    · left
      have hop_lt : hop u<n := by unfold hop; split <;> omega
      have bh := inverse_hop (by omega : u/2<n) (by omega : v/2<n) hop_lt b
      unfold prevVertex
      rw [bh]
      omega

theorem neighbor_code_bounds {n u : Nat} (hn : 12 ≤ n) (hu:u<2*n) :
    prevVertex n u<2*n ∧ nextVertex n u<2*n ∧ spokeVertex u<2*n := by
  have p := Nat.mod_lt (u/2+n-hop u) (by omega : 0<n)
  have q := Nat.mod_lt (u/2+hop u) (by omega : 0<n)
  refine ⟨by unfold prevVertex; omega,by unfold nextVertex; omega,?_⟩
  unfold spokeVertex
  split <;> omega

theorem neighbor_codes_distinct {n u : Nat} (hn : 12 ≤ n) (hu:u<2*n) :
    prevVertex n u≠nextVertex n u ∧ prevVertex n u≠spokeVertex u ∧
      nextVertex n u≠spokeVertex u := by
  have hopPos : 0<hop u := by unfold hop; split <;> omega
  have hopCap : hop u≤5 := by unfold hop; split <;> omega
  have hn2 : 2*hop u<n := by omega
  have a : ((u/2+n-hop u)%n+hop u)%n=u/2 := pred_ok (by omega) (by omega)
  constructor
  · intro eq
    unfold prevVertex nextVertex at eq
    have p : (u/2+n-hop u)%n=(u/2+hop u)%n := by omega
    rw [p,Nat.mod_add_mod] at a
    exact ring_no_loop (by omega : u/2<n) (by omega : 0<hop u+hop u)
      (by omega : hop u+hop u<n) (by simpa [Nat.add_assoc] using a)
  · constructor <;> intro eq <;> simp only [prevVertex,nextVertex,spokeVertex] at eq <;>
      split at eq <;> omega

#print axioms only_three_neighbors
#print axioms neighbor_codes_distinct
end PetersenFiveBase


namespace PetersenFiveBase

open scoped BigOperators

private theorem two_of_three (P : Nat→Prop) [DecidablePred P] {a b c i j : Nat}
    (ab:a≠b) (ac:a≠c) (bc:b≠c) (ij:i≠j)
    (within : ∀ x, P x → x=a ∨ x=b ∨ x=c)
    (exactly : ∀ x, P x ↔ x=i ∨ x=j) :
    (if P a then 1 else 0)+(if P b then 1 else 0)+(if P c then 1 else 0)=2 := by
  let T : Finset Nat := {a,b,c}
  have filterEq : T.filter P = {i,j} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
    change (x∈T ∧ P x) ↔ x=i ∨ x=j
    constructor
    · exact fun e => (exactly x).1 e.2
    · intro h
      have yes := (exactly x).2 h
      exact ⟨by simpa [T] using within x yes,yes⟩
  have count : (∑ x ∈ T, if P x then (1:Nat) else 0)=2 := by
    rw [Finset.sum_boole,filterEq]
    simp [ij]
  have aFree : a ∉ ({b,c} : Finset Nat) := by simp [ab,ac]
  have bFree : b ∉ ({c} : Finset Nat) := by simp [bc]
  change (∑ x ∈ insert a (insert b {c}), if P x then (1:Nat) else 0)=2 at count
  rw [Finset.sum_insert aFree,Finset.sum_insert bFree,Finset.sum_singleton] at count
  simpa only [Nat.add_assoc] using count

def chosenBy {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)
    (u v : Nat) : Prop :=
  ∃ (a:u<2*n) (b:v<2*n), PetersenFiveCut.followsEdge p ⟨u,a⟩ ⟨v,b⟩

noncomputable def chosenBit {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)
    (u v : Nat) : Nat := by
  classical
  exact if chosenBy p u v then 1 else 0

theorem chosenBit_le_one {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)
    (u v : Nat) : chosenBit p u v≤1 := by
  unfold chosenBit
  split <;> omega

theorem chosenBit_symm {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)
    (u v : Nat) : chosenBit p u v=chosenBit p v u := by
  have e : chosenBy p u v ↔ chosenBy p v u := by
    constructor
    · rintro ⟨a,b,h⟩
      exact ⟨b,a,PetersenFiveCut.followsEdge_symm p |>.mp h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨b,a,PetersenFiveCut.followsEdge_symm p |>.mp h⟩
  by_cases h : chosenBy p u v
  · simp [chosenBit,h,e.mp h]
  · have h' : ¬chosenBy p v u := fun k => h (e.mpr k)
    simp [chosenBit,h,h']

theorem chosen_degrees_ordinary {n : Nat} (hn:12≤n) {s t:Fin (2*n)}
    (p : (graph n hn).Walk s t) (h : p.IsHamiltonian)
    (u : Nat) (hu:u<2*n) (hs:u≠s.1) (ht:u≠t.1) :
    chosenBit p u (prevVertex n u)+chosenBit p u (nextVertex n u)+chosenBit p u (spokeVertex u)=2 := by
  classical
  let uu : Fin (2*n) := ⟨u,hu⟩
  obtain ⟨a,b,ab,exactEdges⟩ :=
    PetersenFiveCut.internal_path_has_two_neighbors p h uu (fun eq => hs (congrArg Fin.val eq))
      (fun eq => ht (congrArg Fin.val eq))
  have neq : a.1≠b.1 := fun eq => ab (Fin.ext eq)
  obtain ⟨r1,r2,r3⟩ := neighbor_codes_distinct hn hu
  have choices : ∀ x, chosenBy p u x → x=prevVertex n u ∨ x=nextVertex n u ∨ x=spokeVertex u := by
    intro x hv
    obtain ⟨uh,xh,e⟩ := hv
    exact only_three_neighbors hn hu xh (PetersenFiveCut.followsEdge_adj e)
  have allEdges : ∀ x, chosenBy p u x ↔ x=a.1 ∨ x=b.1 := by
    intro x
    constructor
    · rintro ⟨uh,xh,sel⟩
      have he := (exactEdges ⟨x,xh⟩).1 sel
      rcases he with v|v
      · exact Or.inl (congrArg Fin.val v)
      · exact Or.inr (congrArg Fin.val v)
    · intro eq
      rcases eq with rfl|rfl
      · exact ⟨hu,a.2,(exactEdges a).2 (Or.inl rfl)⟩
      · exact ⟨hu,b.2,(exactEdges b).2 (Or.inr rfl)⟩
  exact two_of_three (chosenBy p u) r1 r2 r3 neq choices allEdges

#print axioms chosen_degrees_ordinary
end PetersenFiveBase


namespace PetersenFivePump

def spokeKey : List Nat → Nat
  | [] => 0
  | d::ds => d/4%2 + 2*spokeKey ds

def stepCode (mask d : Nat) : Nat := mask/4*2+d%2+32*(d/2%2)

def degreesAllow (mask : Nat) : List Nat → Prop
  | [] => True
  | d::ds =>
    d<8 ∧ mask%2+d%2+d/4%2=2 ∧ mask/2%2+d/2%2+d/4%2=2 ∧
    degreesAllow (stepCode mask d) ds

def oldByTail (spokes : Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some []
  | l+1, mask =>
    let a:=mask%2
    let x:=mask/2%2
    let s:=spokes%2
    let b:=2-a-s
    let y:=2-x-s
    if b>1 ∨ y>1 then none
    else (oldByTail (spokes/2) l (mask/4*2+b+32*y)).map ((b+2*y+4*s)::·)

private theorem old_eq_tail (spokes len col mask : Nat) :
    oldWord spokes len col mask = oldByTail (spokes/2^col) len mask := by
  induction len generalizing col mask with
  | zero => rfl
  | succ l ih =>
    simp only [oldWord,oldByTail]
    have shift : spokes/2^(col+1)=(spokes/2^col)/2 := by
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ]
    simp [ih,shift]

theorem key_bounded (data : List Nat) : spokeKey data<2^data.length := by
  induction data with
  | nil => decide
  | cons d ds ih =>
    simp only [spokeKey,List.length_cons,Nat.pow_succ]
    omega

private theorem oldByTail_complete (data : List Nat) (mask : Nat)
    (hDegrees : degreesAllow mask data) :
    oldByTail (spokeKey data) data.length mask = some data := by
  induction data generalizing mask with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨db,level1,level2,next⟩ := hDegrees
    have sb : spokeKey (d::ds)%2=d/4%2 := by simp only [spokeKey]; omega
    have sn : spokeKey (d::ds)/2=spokeKey ds := by simp only [spokeKey]; omega
    have b : 2-mask%2-d/4%2=d%2 := by omega
    have y : 2-mask/2%2-d/4%2=d/2%2 := by omega
    have first : d=2*(d/2)+d%2 := by omega
    have mid : (d/2)/2=d/4 := by rw [Nat.div_div_eq_div_mul]
    have second : d/2=2*(d/4)+d/2%2 := by
      rw [←mid]
      omega
    have upper : d/4<2 := by omega
    have whole : d%2 + 2*(d/2%2) + 4*(d/4%2)=d := by
      rw [Nat.mod_eq_of_lt upper]
      omega
    have h := ih (stepCode mask d) next
    simp only [List.length_cons,oldByTail,sb,sn,b,y,whole]
    have limits : ¬(d%2>1 ∨ d/2%2>1) := by omega
    simpa only [limits,ite_false,stepCode,Option.map_some] using
      congrArg (fun x => x.map (d::·)) h

/-- The computed small-strip enumeration contains every word satisfying the
two local degree equations along the moving boundary. -/
theorem oldWord_complete_from_degrees (mask : Nat) (data : List Nat)
    (hDegrees : degreesAllow mask data) :
    oldWord (spokeKey data) data.length 0 mask = some data := by
  rw [old_eq_tail]
  simpa using oldByTail_complete data mask hDegrees

#print axioms key_bounded
#print axioms oldWord_complete_from_degrees
end PetersenFivePump


namespace PetersenFivePump

theorem stepCode_out (m d : Nat) : stepCode m d % 2 = d % 2 := by
  unfold stepCode
  omega

theorem stepCode_queue (m d k : Nat) (hk : 1≤k) (hk' : k≤4) :
    stepCode m d / 2^k % 2 = m / 2^(k+1) % 2 := by
  have choices : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases choices with rfl|rfl|rfl|rfl
  all_goals simp only [stepCode,Nat.reduceAdd,Nat.reducePow]
  all_goals omega

#print axioms stepCode_queue
end PetersenFivePump


namespace PetersenFivePump

/-- Static degree equations for a five-column strip. No inner edge stays
inside such a strip, so the incoming inner bits all come from the original
left mask. The incoming outer bit is local to the preceding column. -/
def staticDegrees (original : Nat) : Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | offset, incoming, d::ds =>
    d<8 ∧ incoming+d%2+d/4%2=2 ∧ original/2^(offset+1)%2+d/2%2+d/4%2=2 ∧
    staticDegrees original (offset+1) (d%2) ds

private theorem moving_mask_valid (original : Nat) (data : List Nat) :
    ∀ offset current incoming,
      offset+data.length≤5 →
      current%2=incoming →
      (∀ k, 1≤k → k≤5-offset → current/2^k%2=original/2^(offset+k)%2) →
      staticDegrees original offset incoming data →
      degreesAllow current data := by
  induction data with
  | nil => intro offset current incoming len one stay h; trivial
  | cons d ds ih =>
    intro offset current incoming len one stay h
    obtain ⟨bit,hOuter,hInner,tail⟩ := h
    change d<8 ∧ current%2+d%2+d/4%2=2 ∧
      current/2%2+d/2%2+d/4%2=2 ∧ degreesAllow (stepCode current d) ds
    have j : 1≤5-offset := by simp at len; omega
    have innerEq := stay 1 (by decide) j
    simp only [Nat.reducePow] at innerEq
    refine ⟨bit,one.symm ▸ hOuter,innerEq.symm ▸ hInner,?_⟩
    have span : offset+1+ds.length≤5 := by simp at len; omega
    apply ih (offset+1) (stepCode current d) (d%2) span (stepCode_out current d) _ tail
    intro k physical remain
    have hk : k≤4 := by omega
    have originalBound : k+1≤5-offset := by omega
    rw [stepCode_queue current d k physical hk,stay (k+1) (by omega) originalBound]
    rw [show offset+(k+1)=offset+1+k by omega]

theorem oldWord_complete_from_static_degrees (m : Nat) (data : List Nat) (length : data.length=5)
    (h : staticDegrees m 0 (m%2) data) :
    ∃ s<32, oldWord s 5 0 m = some data := by
  have dyn : degreesAllow m data :=
    moving_mask_valid m data 0 m (m%2) (by omega) rfl (by simp) h
  refine ⟨spokeKey data,?_,?_⟩
  · have b := key_bounded data
    simpa [length] using b
  · simpa [length] using oldWord_complete_from_degrees m data dyn

#print axioms oldWord_complete_from_static_degrees
end PetersenFivePump


namespace PetersenFiveBase

variable {n : Nat} {hn:12≤n} {s t : Fin (2*n)}
variable (p : (graph n hn).Walk s t)

noncomputable def shortA (j : Nat) : Nat :=
  chosenBit p (2*j) (nextVertex n (2*j))
noncomputable def shortB (j : Nat) : Nat :=
  chosenBit p (2*j+1) (nextVertex n (2*j+1))
noncomputable def shortS (j : Nat) : Nat := chosenBit p (2*j) (2*j+1)
noncomputable def shortIL (j : Nat) : Nat :=
  chosenBit p (2*j+1) (prevVertex n (2*j+1))
noncomputable def shortOL : Nat := chosenBit p 0 (prevVertex n 0)
noncomputable def shortCode (j : Nat) : Nat := shortA p j + 2*shortB p j + 4*shortS p j
noncomputable def shortInitial : Nat :=
  shortOL p+2*shortIL p 0+4*shortIL p 1+8*shortIL p 2+16*shortIL p 3+32*shortIL p 4
noncomputable def shortAll : List Nat := [shortCode p 0,shortCode p 1,shortCode p 2,shortCode p 3,shortCode p 4]

private theorem short_digit (j : Nat) :
    shortCode p j<8 ∧ (shortCode p j)%2=shortA p j ∧
      (shortCode p j)/2%2=shortB p j ∧ (shortCode p j)/4%2=shortS p j := by
  have ha : shortA p j≤1 := chosenBit_le_one p _ _
  have hb : shortB p j≤1 := chosenBit_le_one p _ _
  have hs : shortS p j≤1 := chosenBit_le_one p _ _
  unfold shortCode
  omega

private theorem short_initial_exact :
    shortInitial p<64 ∧ shortInitial p%2=shortOL p ∧
      ∀ j<5, shortInitial p/2^(j+1)%2=shortIL p j := by
  have a0 : shortOL p≤1 := chosenBit_le_one p _ _
  have i0 : shortIL p 0≤1 := chosenBit_le_one p _ _
  have i1 : shortIL p 1≤1 := chosenBit_le_one p _ _
  have i2 : shortIL p 2≤1 := chosenBit_le_one p _ _
  have i3 : shortIL p 3≤1 := chosenBit_le_one p _ _
  have i4 : shortIL p 4≤1 := chosenBit_le_one p _ _
  unfold shortInitial at *
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp only [Nat.reduceAdd,Nat.reducePow] <;> omega

private theorem short_phase (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1)
    (j : Nat) (hj:j<5) :
    let input := if j=0 then shortOL p else shortA p (j-1)
    let c := shortCode p j
    c<8 ∧ input+c%2+c/4%2=2 ∧ shortInitial p/2^(j+1)%2+c/2%2+c/4%2=2 := by
  have oDegree := chosen_degrees_ordinary hn p hp (2*j) (by omega) (by omega) (by omega)
  have di := chosen_degrees_ordinary hn p hp (2*j+1) (by omega) (by omega) (by omega)
  have so : spokeVertex (2*j)=2*j+1 := by simp [spokeVertex]
  have si : spokeVertex (2*j+1)=2*j := by
    unfold spokeVertex
    have h : ¬(2*j+1)%2=0 := by omega
    simp [h]
  rw [so] at oDegree
  rw [si,chosenBit_symm p (2*j+1) (2*j)] at di
  obtain ⟨digit,ba,bb,bs⟩ := short_digit p j
  have il := (short_initial_exact p).2.2 j hj
  dsimp only
  rw [ba,bb,bs,il]
  refine ⟨digit,?_,?_⟩
  · by_cases zero : j=0
    · subst j
      simpa [shortOL,shortA,shortS] using oDegree
    · have left : prevVertex n (2*j)=2*(j-1) := by
        unfold prevVertex hop
        have half : (2*j)/2=j := by omega
        have mod : (2*j)%2=0 := by omega
        rw [half,mod]
        have h1 : j+n-1=(j-1)+n := by omega
        simp [h1,Nat.mod_eq_of_lt (by omega : j-1<n)]
      have right : nextVertex n (2*(j-1))=2*j := by
        unfold nextVertex hop
        have half : (2*(j-1))/2=j-1 := by omega
        have mod : (2*(j-1))%2=0 := by omega
        rw [half,mod]
        simp [show j-1+1=j by omega,Nat.mod_eq_of_lt (by omega : j<n)]
      rw [ite_eq_right zero]
      have inEq : chosenBit p (2*j) (prevVertex n (2*j))=shortA p (j-1) := by
        unfold shortA
        rw [left,right,chosenBit_symm p (2*j) (2*(j-1))]
      rw [inEq] at oDegree
      exact oDegree
  · exact di

theorem actual_small_word_is_enumerated (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1) :
    shortInitial p<64 ∧ ∃ k<32, PetersenFivePump.oldWord k 5 0 (shortInitial p)=some (shortAll p) := by
  obtain ⟨maskBound,maskStart,_⟩ := short_initial_exact p
  have p0 := short_phase p hp hs ht 0 (by decide)
  have p1 := short_phase p hp hs ht 1 (by decide)
  have p2 := short_phase p hp hs ht 2 (by decide)
  have p3 := short_phase p hp hs ht 3 (by decide)
  have p4 := short_phase p hp hs ht 4 (by decide)
  simp only [ite_eq_left rfl] at p0
  dsimp at p1 p2 p3 p4
  have h0 : PetersenFivePump.staticDegrees (shortInitial p) 0 ((shortInitial p)%2) (shortAll p) := by
    rw [maskStart]
    unfold shortAll
    simp only [PetersenFivePump.staticDegrees]
    have h01 := (short_digit p 0).2.1
    have h11 := (short_digit p 1).2.1
    have h21 := (short_digit p 2).2.1
    have h31 := (short_digit p 3).2.1
    refine ⟨p0.1,p0.2.1,p0.2.2,p1.1,?_,p1.2.2,p2.1,?_,p2.2.2,p3.1,?_,p3.2.2,p4.1,?_,p4.2.2,trivial⟩
    · rw [h01]; exact p1.2.1
    · rw [h11]; exact p2.2.1
    · rw [h21]; exact p3.2.1
    · rw [h31]; exact p4.2.1
  exact ⟨maskBound,PetersenFivePump.oldWord_complete_from_static_degrees (shortInitial p) (shortAll p) rfl h0⟩

#print axioms actual_small_word_is_enumerated
end PetersenFiveBase


namespace PetersenFivePump

def forcedRoute (l mask : Nat) (bits : Array Nat) : Nat → List Nat → Prop
  | _, [] => False
  | _, [u] => 2*l≤u
  | prev, u::v::xs =>
    u<2*l ∧ (insideNbr l mask bits u).filter (· != prev)=[v] ∧
    forcedRoute l mask bits u (v::xs)

/-- Conversely, a literal component whose degrees force its next edge is
recognized by the traversal whenever its vertices are still unvisited. -/
theorem forced_follow_succeeds (l mask : Nat) (bits : Array Nat) :
    ∀ (xs : List Nat) prev u fuel seen dest,
      forcedRoute l mask bits prev (u::xs) →
      (u::xs).Nodup →
      (∀ v∈u::xs, seen.testBit v=false) →
      (u::xs).getLast?=some (2*l+dest) →
      (u::xs).length≤fuel →
      ∃ result, follow l mask bits fuel prev u seen = some (dest,result) := by
  intro xs
  induction xs with
  | nil =>
    intro prev u fuel seen dest route nd fresh last big
    have h := fresh u (by simp)
    have eq : u=2*l+dest := by simpa using last
    have ub : 2*l≤u := by omega
    cases fuel with
    | zero => simp at big
    | succ f =>
      refine ⟨seen+2^u,?_⟩
      simp [follow,h,ub,show u-2*l=dest by omega]
  | cons v rest ih =>
    intro prev u fuel seen dest route nd vacant same len
    obtain ⟨interior,step,continuation⟩ := route
    obtain ⟨notin,nd'⟩ := List.nodup_cons.mp nd
    have u0 := vacant u (by simp)
    have newVacant : ∀ x∈v::rest, (seen+2^u).testBit x=false := by
      intro x hx
      have ne : u≠x := fun e => notin (e.symm ▸ hx)
      have zero := vacant x (List.mem_cons_of_mem _ hx)
      rw [PetersenFivePump.add_clear_bit _ _ u0]
      simp [zero,Nat.testBit_two_pow,ne]
    cases fuel with
    | zero => simp at len
    | succ f =>
      have hlen : (v::rest).length≤f := by
        simp at len ⊢
        omega
      have last' : (v::rest).getLast?=some (2*l+dest) := by simpa using same
      obtain ⟨res,hr⟩ := ih u v f (seen+2^u) dest continuation nd' newVacant last' hlen
      refine ⟨res,?_⟩
      simpa [follow,u0,show ¬2*l≤u by omega,step] using hr

#print axioms forced_follow_succeeds
end PetersenFivePump
