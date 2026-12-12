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

namespace PetersenFiveBase

variable {n : Nat} {hn:12≤n} {s t : Fin (2*n)}
variable (p : (graph n hn).Walk s t)

private theorem exact_small_at {j : Nat} (hj:j<5) : (shortAll p).toArray[j]! = shortCode p j := by
  have hc : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem count_digit {x k b v : Nat} (eq : x/2^k%2=b) (bound : b≤1) :
    (if x.testBit k then [v] else []).length = b := by
  rw [Nat.testBit_eq_decide_div_mod_eq,eq]
  by_cases h : b=1
  · simp [h]
  · have zero : b=0 := by omega
    simp [zero]

theorem actual_short_word_degrees (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1)
    (u : Nat) (hu:u<10) :
    (PetersenFivePump.insideNbr 5 (shortInitial p) (shortAll p).toArray u).length=2 := by
  let j := u/2
  have hj : j<5 := by dsimp [j]; omega
  have e : (shortAll p).toArray[j]! = shortCode p j := exact_small_at p hj
  obtain ⟨_,b0,b1,b2⟩ := short_digit p j
  obtain ⟨_,l0,ls⟩ := short_initial_exact p
  have bl := ls j hj
  have outerBound : shortA p j≤1 := chosenBit_le_one p _ _
  have innerBound : shortB p j≤1 := chosenBit_le_one p _ _
  have spokeBound : shortS p j≤1 := chosenBit_le_one p _ _
  have leftOuter : shortOL p≤1 := chosenBit_le_one p _ _
  have prevOuter : shortA p (j-1)≤1 := chosenBit_le_one p _ _
  have leftInner : shortIL p j≤1 := chosenBit_le_one p _ _
  obtain ⟨_,outer,inner⟩ := short_phase p hp hs ht j hj
  rw [b0,b2] at outer
  rw [b1,b2,bl] at inner
  have hb0 : (shortCode p j)/2^0%2=shortA p j := by simpa using b0
  have hb1 : (shortCode p j)/2^1%2=shortB p j := by simpa using b1
  have hb2 : (shortCode p j)/2^2%2=shortS p j := by simpa using b2
  have lb0 : (shortInitial p)/2^0%2=shortOL p := by simpa using l0
  have literalJ : u/2=j := rfl
  by_cases lane : u%2=0
  · simp only [PetersenFivePump.insideNbr, e, ite_eq_left lane, List.length_append, literalJ]
    rw [count_digit hb0 outerBound,count_digit hb2 spokeBound]
    by_cases zero : j=0
    · rw [ite_eq_left zero,count_digit lb0 leftOuter]
      simpa [zero] using outer
    · have back : j-1<5 := by omega
      have oldWord := exact_small_at p back
      have here : (shortCode p (j-1))/2^0%2=shortA p (j-1):=by
        simpa using (short_digit p (j-1)).2.1
      rw [ite_eq_right zero,oldWord,count_digit here prevOuter]
      simpa [zero] using outer
  · simp only [PetersenFivePump.insideNbr,e,ite_eq_right lane,List.length_append,literalJ]
    rw [count_digit hb1 innerBound,count_digit hb2 spokeBound,ite_eq_left hj,
      count_digit bl leftInner]
    exact inner

theorem small_literal_reduces_to_trace (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1) :
    PetersenFivePump.literal 5 (shortInitial p) (shortAll p) =
    PetersenFivePump.trace 5 (shortInitial p) (shortAll p).toArray 12 0 0 (Array.replicate 12 12) := by
  have bounds : (shortAll p).all (fun b => decide (b<8))=true := by
    apply List.all_eq_true.mpr
    intro x hx
    have h : x=shortCode p 0 ∨ x=shortCode p 1 ∨ x=shortCode p 2 ∨
        x=shortCode p 3 ∨ x=shortCode p 4 := by simpa [shortAll] using hx
    rcases h with rfl|rfl|rfl|rfl|rfl <;> exact decide_eq_true_eq.mpr (short_digit p _).1
  have allDeg : (List.range 10).all
      (fun u => decide ((PetersenFivePump.insideNbr 5 (shortInitial p) (shortAll p).toArray u).length=2))=true := by
    apply List.all_eq_true.mpr
    intro u hu
    exact decide_eq_true_eq.mpr (actual_short_word_degrees p hp hs ht u (List.mem_range.mp hu))
  simp [PetersenFivePump.literal,show (shortAll p).length=5 by rfl,bounds,allDeg,PetersenFivePump.B]

#print axioms actual_short_word_degrees
#print axioms small_literal_reduces_to_trace
end PetersenFiveBase


namespace PetersenFiveBase

def pcode (u : Nat) : Nat :=
  if u%2=0 then if u/2=0 then 16 else 2*(u/2-1) else 17+u/2

def qcode (u : Nat) : Nat :=
  if u%2=0 then if u/2+1<5 then 2*(u/2+1) else 10 else 11+u/2

theorem short_decode_slots {n u : Nat} (hn : 15≤n) (hu:u<10) :
    decodeStrip n 5 (pcode u)=prevVertex n u ∧
    decodeStrip n 5 (qcode u)=nextVertex n u ∧
    decodeStrip n 5 (spokeVertex u)=spokeVertex u := by
  have uj : u/2<5 := by omega
  by_cases layer : u%2=0
  · simp [pcode,qcode,prevVertex,nextVertex,hop,layer]
    have s : spokeVertex u<10 := by
      simp [spokeVertex,layer]
      omega
    have sp : decodeStrip n 5 (spokeVertex u)=spokeVertex u := by
      simp [decodeStrip,s]
    refine ⟨?_,?_,sp⟩
    · by_cases first : u/2=0
      · have d : decodeStrip n 5 16=2*(n-1) := by simp [decodeStrip,outPort]
        rw [ite_eq_left (by omega : u≤1),d,first]
        simp [Nat.mod_eq_of_lt (by omega : n-1<n)]
      · rw [ite_eq_right (by omega : ¬u≤1)]
        have h : 2*(u/2-1)<2*5 := by omega
        rw [decodeStrip,ite_eq_left h,show u/2+n-1=(u/2-1)+n by omega,
          Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : u/2-1<n)]
    · rw [Nat.mod_eq_of_lt (by omega : u/2+1<n)]
      by_cases h:u/2+1<5
      · simp [h,decodeStrip,show 2*(u/2+1)<10 by omega]
      · simp [h,decodeStrip,outPort]
        omega
  · simp only [pcode,qcode,prevVertex,nextVertex,hop,ite_eq_right layer]
    have ul : u%2=1 := by omega
    have s : spokeVertex u<10 := by
      simp [spokeVertex,layer]
      omega
    refine ⟨?_,?_,by simp [decodeStrip,s]⟩
    · let i := 7+u/2
      have eq : 17+u/2 = 2*5+i := by dsimp [i]; omega
      have b0 : ¬(2*5+i)<2*5 := by omega
      have i0 : i≠0 := by dsimp [i]; omega
      have i5 : ¬i<6 := by dsimp [i]; omega
      have i6 : i≠6 := by dsimp [i]; omega
      rw [eq,decodeStrip,ite_eq_right b0,show 2*5+i-2*5=i by omega]
      simp only [outPort,ite_eq_right i0,ite_eq_right i5,ite_eq_right i6,ul]
      have j : u/2+n-5<n := by omega
      rw [Nat.mod_eq_of_lt j]
      dsimp [i]
      omega
    · let i := 1+u/2
      have eq : 11+u/2=2*5+i := by dsimp [i]; omega
      have b0 : ¬(2*5+i)<2*5 := by omega
      have i0 : i≠0 := by dsimp [i]; omega
      have i5 : i<6 := by dsimp [i]; omega
      rw [eq,decodeStrip,ite_eq_right b0,show 2*5+i-2*5=i by omega]
      simp only [outPort,ite_eq_right i0,ite_eq_left i5,ul]
      rw [Nat.mod_eq_of_lt (by omega : u/2+5<n)]
      dsimp [i]
      omega

#print axioms short_decode_slots
end PetersenFiveBase


namespace PetersenFiveBase

variable {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)

private theorem bit_at_eq {x k b : Nat} (rwBit : x/2^k%2=b) :
    x.testBit k = decide (b=1) := by rw [Nat.testBit_eq_decide_div_mod_eq,rwBit]

private theorem outer_pred_bit (j : Nat) (jh:j<5) (j0:j≠0) :
    chosenBit p (2*j) (prevVertex n (2*j)) = shortA p (j-1) := by
  have left : prevVertex n (2*j)=2*(j-1) := by
    unfold prevVertex hop
    have half : (2*j)/2=j := by omega
    have mod : (2*j)%2=0 := by omega
    rw [half,mod]
    have h : j+n-1=(j-1)+n := by omega
    simp [h,Nat.mod_eq_of_lt (by omega : j-1<n)]
  have right : nextVertex n (2*(j-1))=2*j := by
    unfold nextVertex hop
    have half : (2*(j-1))/2=j-1 := by omega
    have mod : (2*(j-1))%2=0 := by omega
    rw [half,mod]
    simp [show j-1+1=j by omega,Nat.mod_eq_of_lt (by omega : j<n)]
  unfold shortA
  rw [left,right,chosenBit_symm p (2*j) (2*(j-1))]

theorem actual_short_neighbors (u : Nat) (hu:u<10) :
    PetersenFivePump.insideNbr 5 (shortInitial p) (shortAll p).toArray u =
      ((if chosenBit p u (prevVertex n u)=1 then [pcode u] else []) ++
      (if chosenBit p u (nextVertex n u)=1 then [qcode u] else [])) ++
      (if chosenBit p u (spokeVertex u)=1 then [spokeVertex u] else []) := by
  have cases : ∃ j<5, u=2*j ∨ u=2*j+1 := ⟨u/2,by omega,by omega⟩
  obtain ⟨j,hj,cl|cl⟩ := cases <;> subst u
  all_goals
    have a := exact_small_at p hj
    obtain ⟨_,ba,bb,bs⟩ := short_digit p j
    have b0 : (shortCode p j).testBit 0=decide (shortA p j=1) :=
      bit_at_eq (by simpa using ba)
    have b1 : (shortCode p j).testBit 1=decide (shortB p j=1) :=
      bit_at_eq (by simpa using bb)
    have b2 : (shortCode p j).testBit 2=decide (shortS p j=1) :=
      bit_at_eq (by simpa using bs)
  · have hx : (2*j)/2=j := by omega
    have hl : (2*j)%2=0 := by omega
    have sp : spokeVertex (2*j)=2*j+1 := by simp [spokeVertex,hl]
    have m0 : (shortInitial p).testBit 0=decide (shortOL p=1) :=
      bit_at_eq (by simpa using (short_initial_exact p).2.1)
    have oa : chosenBit p (2*j) (nextVertex n (2*j))=shortA p j := rfl
    have os : chosenBit p (2*j) (2*j+1)=shortS p j := rfl
    simp only [PetersenFivePump.insideNbr,pcode,qcode,hx,hl,ite_true,a,b0,b2,sp,oa,os,decide_eq_true_eq]
    by_cases zero : j=0
    · subst j
      simp only [m0,shortOL,Nat.mul_zero,ite_true]
      by_cases h : chosenBit p 0 (prevVertex n 0)=1 <;> simp [h]
    · have hj' : j-1<5 := by omega
      have prev : ((shortAll p).toArray[j-1]!).testBit 0=decide (shortA p (j-1)=1) := by
        rw [exact_small_at p hj']
        exact bit_at_eq (by simpa using (short_digit p (j-1)).2.1)
      simp only [ite_eq_right zero,prev,outer_pred_bit p j hj zero,decide_eq_true_eq]
  · have hx : (2*j+1)/2=j := by omega
    have hl : ¬(2*j+1)%2=0 := by omega
    have sp : spokeVertex (2*j+1)=2*j := by simp [spokeVertex,hl]
    have mI : (shortInitial p).testBit (j+1)=decide (shortIL p j=1) :=
      bit_at_eq ((short_initial_exact p).2.2 _ hj)
    have ob : chosenBit p (2*j+1) (nextVertex n (2*j+1))=shortB p j := rfl
    have oi : chosenBit p (2*j+1) (prevVertex n (2*j+1))=shortIL p j := rfl
    have os : chosenBit p (2*j+1) (2*j)=shortS p j :=
      chosenBit_symm p _ _
    simp only [PetersenFivePump.insideNbr,pcode,qcode,hx,hl,ite_false,Bool.false_eq_true,a,b1,b2,
      sp,decide_eq_true_eq,mI,ite_eq_left hj,show ¬j+5<5 by omega,show 2*j+1-1=2*j by omega,
      ob,oi,os,show 2*5+7+j=17+j by omega,show 2*5+1+j+5-5=11+j by omega]

#print axioms actual_short_neighbors
end PetersenFiveBase

namespace PetersenFivePump
/-- Conversely, a literal component whose degrees force its next edge is
recognized by the traversal whenever its vertices are still unvisited. -/
theorem forced_follow_marks_exactly (l mask : Nat) (bits : Array Nat) :
    ∀ (xs : List Nat) prev u fuel seen dest,
      forcedRoute l mask bits prev (u::xs) →
      (u::xs).Nodup →
      (∀ v∈u::xs, seen.testBit v=false) →
      (u::xs).getLast?=some (2*l+dest) →
      (u::xs).length≤fuel →
      ∃ result, follow l mask bits fuel prev u seen = some (dest,result) ∧
        ∀ z, result.testBit z=(seen.testBit z || decide (z∈u::xs)) := by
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
      refine ⟨seen+2^u,?_,?_⟩
      · simp [follow,h,ub,show u-2*l=dest by omega]
      · intro z
        rw [add_clear_bit _ _ h,Nat.testBit_two_pow]
        by_cases hz : z=u
        · subst z; simp
        · simp [hz,Ne.symm hz]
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
      obtain ⟨res,hr,exactBits⟩ := ih u v f (seen+2^u) dest continuation nd' newVacant last' hlen
      refine ⟨res,?_,?_⟩
      · simpa [follow,u0,show ¬2*l≤u by omega,step] using hr
      · intro z
        rw [exactBits,add_clear_bit _ _ u0,Nat.testBit_two_pow]
        by_cases hz : z=u
        · subst z; simp
        · simp [List.mem_cons,hz,Ne.symm hz]


#print axioms forced_follow_marks_exactly
end PetersenFivePump


namespace PetersenFivePump

def allSeen (bits : Nat) (g : StripFragment) : Prop :=
  ∀ x∈g.vertices, bits.testBit x=true

def allNew (bits : Nat) (g : StripFragment) : Prop :=
  ∀ x∈g.vertices, bits.testBit x=false

structure TraceInventory (l mask : Nat) (a : Array Nat) (groups : List StripFragment) : Prop where
  geometry : ∀ g∈groups, g.enter<12 ∧ g.exit<12 ∧
    (2*l+g.enter)∈g.vertices ∧ (2*l+g.exit)∈g.vertices
  disjoint : ∀ g∈groups, ∀ h∈groups, g≠h → ∀ x∈g.vertices, x∉h.vertices
  full : ∀ x<2*l, ∃ g∈groups, x∈g.vertices
  active : ∀ g∈groups, ∀ j, j=g.enter ∨ j=g.exit → exitNbr l mask a j ≠ []
  moves : ∀ j<12, exitNbr l mask a j=[] ∨
    ∃ g∈groups, ∃ u route target,
      exitNbr l mask a j=[u] ∧
      g.vertices.Perm ((2*l+j)::u::route) ∧ g.vertices.Nodup ∧
      forcedRoute l mask a (2*l+j) (u::route) ∧
      (u::route).getLast?=some (2*l+target) ∧ (u::route).length≤2*l+1 ∧
      ((j=g.enter ∧ target=g.exit) ∨ (j=g.exit ∧ target=g.enter))

theorem inventory_trace_exact (l mask : Nat) (a : Array Nat) (groups : List StripFragment)
    (cert : TraceInventory l mask a groups)
    (fuel j seen : Nat) (p : Array Nat)
    (span : j+fuel=12)
    (whole : ∀ g∈groups, allSeen seen g ∨ allNew seen g)
    (past : ∀ g∈groups, g.enter<j ∨ g.exit<j → allSeen seen g)
    (size : p.size=12)
    (record : ∀ g∈groups, allSeen seen g → p[g.enter]! = g.exit ∧ p[g.exit]! = g.enter) :
    ∃ q, trace l mask a fuel j seen p = some q ∧
      (∀ g∈groups, q[g.enter]! = g.exit ∧ q[g.exit]! = g.enter) ∧
      (∀ i<12, (∀ g∈groups, g.enter≠i ∧ g.exit≠i) → q[i]! = p[i]!) := by
  induction fuel generalizing j seen p with
  | zero =>
    have done : (List.range (2*l)).all (fun u => seen.testBit u)=true := by
      apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨g,gm,xm⟩ := cert.full x (List.mem_range.mp hx)
      exact past g gm (Or.inl (by have := (cert.geometry g gm).1; omega)) x xm
    exact ⟨p,by simp [trace,done],fun g gm => record g gm (past g gm (Or.inl (by have := (cert.geometry g gm).1; omega))),by simp⟩
  | succ f ih =>
    have jl : j<12 := by omega
    have span' : j+1+f=12 := by omega
    have helper {g : StripFragment} (gm : g∈groups) (touch : g.enter=j ∨ g.exit=j) :
        2*l+j∈g.vertices := by
      obtain ⟨_,_,v,w⟩ := cert.geometry g gm
      rcases touch with h|h
      · simpa [h] using v
      · simpa [h] using w
    have touch {g : StripFragment} (h : g.enter<j+1 ∨ g.exit<j+1) :
        (g.enter<j ∨ g.exit<j) ∨ (g.enter=j ∨ g.exit=j) := by omega
    cases seenJ : seen.testBit (2*l+j) with
    | true =>
      have next : ∀ g∈groups, g.enter<j+1 ∨ g.exit<j+1 → allSeen seen g := by
        intro g gm hh
        rcases touch hh with old|atJ
        · exact past g gm old
        · rcases whole g gm with done|vacant
          · exact done
          · have bad := vacant _ (helper gm atJ)
            rw [seenJ] at bad
            contradiction
      obtain ⟨q,hq,hvals,hnone⟩ := ih (j+1) seen p span' whole next size record
      exact ⟨q,by simpa only [trace,seenJ,ite_true] using hq,hvals,hnone⟩
    | false =>
      rcases cert.moves j jl with empty | ⟨g,gm,u,route,target,entry,perm,nd,steps,last,len,opposite⟩
      · have next : ∀ g∈groups, g.enter<j+1 ∨ g.exit<j+1 → allSeen seen g := by
          intro g gm hh
          rcases touch hh with old|atJ
          · exact past g gm old
          · exact (cert.active g gm j (by simpa [eq_comm] using atJ) empty).elim
        obtain ⟨q,hq,hvals,hnone⟩ := ih (j+1) seen p span' whole next size record
        exact ⟨q,by simpa only [trace,seenJ,Bool.false_eq_true,ite_false,empty] using hq,hvals,hnone⟩
      · have vh : 2*l+j∈g.vertices := perm.mem_iff.mpr (by simp)
        have fresh : allNew seen g := by
          rcases whole g gm with used|new
          · have bad := used _ vh
            rw [seenJ] at bad
            contradiction
          · exact new
        have neverMem (x : Nat) (hx : x∈u::route) : x≠2*l+j := by
          have wholeN := perm.nodup_iff.mp nd
          intro eq
          exact (List.nodup_cons.mp wholeN).1 (eq ▸ hx)
        have nv : ∀ x∈u::route, (seen+2^(2*l+j)).testBit x=false := by
          intro x hx
          have hbit := fresh x (perm.mem_iff.mpr (List.mem_cons_of_mem _ hx))
          rw [add_clear_bit _ _ seenJ,Nat.testBit_two_pow]
          simp [hbit,Ne.symm (neverMem x hx)]
        have tailND := (List.nodup_cons.mp (perm.nodup_iff.mp nd)).2
        obtain ⟨bits,followed,readBits⟩ :=
          forced_follow_marks_exactly l mask a route (2*l+j) u (2*l+1) (seen+2^(2*l+j))
            target steps tailND nv last len
        have changeBits : ∀ x, bits.testBit x=(seen.testBit x || decide (x∈g.vertices)) := by
          intro x
          rw [readBits,add_clear_bit _ _ seenJ,Nat.testBit_two_pow]
          have iffM := perm.mem_iff (a:=x)
          by_cases atPort : x=2*l+j
          · subst x
            simp [vh]
          · have eq : (x∈g.vertices) = (x∈u::route) := propext (by simpa [atPort] using iffM)
            simp [eq,Ne.symm atPort]
        have now : allSeen bits g := by
          intro x hx
          simp [changeBits,hx]
        have advance : ∀ h∈groups, allSeen bits h ∨ allNew bits h := by
          intro h hm
          by_cases same : h=g
          · subst h; exact Or.inl now
          · rcases whole h hm with old|old
            · left
              intro x hx
              simp [changeBits,old x hx]
            · right
              intro x hx
              simp [changeBits,old x hx,cert.disjoint h hm g gm same x hx]
        have next : ∀ h∈groups, h.enter<j+1 ∨ h.exit<j+1 → allSeen bits h := by
          intro h hm hh
          rcases touch hh with old|atJ
          · intro x hx
            simp [changeBits,past h hm old x hx]
          · by_cases same : h=g
            · subst h; exact now
            · exact (cert.disjoint h hm g gm same _ (helper hm atJ) vh).elim
        have target_lt : target<12 := by
          have gg := cert.geometry g gm
          rcases opposite with ⟨_,h⟩|⟨_,h⟩ <;> rw [h] <;> tauto
        have memTarget : 2*l+target∈u::route := by
          have ne : u::route ≠ [] := List.cons_ne_nil _ _
          have e := Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans last)
          exact e ▸ List.getLast_mem ne
        have j_ne : j≠target := by
          intro bad
          exact neverMem _ memTarget (by omega)
        let up := PetersenFiveMatching.place j target p
        have uSize : up.size=12 := by simpa [up,PetersenFiveMatching.place_size] using size
        have readAt (i : Nat) (il:i<12) :
            up[i]! = if target=i then j else if j=i then target else p[i]! :=
          PetersenFiveMatching.lookup_place (by omega) (by omega) (by omega)
        have pairNew : up[g.enter]! = g.exit ∧ up[g.exit]! = g.enter := by
          have gj := readAt j jl
          have gt := readAt target target_lt
          simp [j_ne,Ne.symm j_ne] at gj gt
          rcases opposite with ⟨h,k⟩|⟨h,k⟩
          · simpa [←h,←k] using And.intro gj gt
          · simpa [←h,←k] using And.intro gt gj
        have entryAway (h : StripFragment) (hm : h∈groups) (hne:h≠g) (i : Nat)
            (hi : i=h.enter ∨ i=h.exit) : j≠i ∧ target≠i := by
          have hmem : 2*l+i∈h.vertices := by
            obtain ⟨_,_,a,b⟩ := cert.geometry h hm
            rcases hi with e|e <;> simpa [e] using (by first | exact a | exact b)
          have tgt : 2*l+target∈g.vertices :=
            perm.mem_iff.mpr (List.mem_cons_of_mem _ memTarget)
          exact ⟨fun e => cert.disjoint h hm g gm hne _ hmem (by simpa [e] using vh),
            fun e => cert.disjoint h hm g gm hne _ hmem (by simpa [e] using tgt)⟩
        have newRecord : ∀ h∈groups, allSeen bits h → up[h.enter]! = h.exit ∧ up[h.exit]! = h.enter := by
          intro h hm hs
          by_cases same : h=g
          · subst h; exact pairNew
          · obtain ⟨eL,lL⟩ := entryAway h hm same h.enter (Or.inl rfl)
            obtain ⟨eR,lR⟩ := entryAway h hm same h.exit (Or.inr rfl)
            rw [readAt _ (cert.geometry h hm).1,readAt _ (cert.geometry h hm).2.1,
              if_neg lL,if_neg eL,if_neg lR,if_neg eR]
            apply record h hm
            intro x hx
            simpa [changeBits,cert.disjoint h hm g gm same x hx] using hs x hx
        obtain ⟨q,hq,hvals,hnone⟩ := ih (j+1) bits up span' advance next uSize newRecord
        refine ⟨q,by simpa only [trace,seenJ,Bool.false_eq_true,ite_false,entry,followed,up,PetersenFiveMatching.place] using hq,hvals,?_⟩
        intro i il none
        rw [hnone i il none,readAt i il]
        obtain ⟨gL,gR⟩ := none g gm
        rcases opposite with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,gL,gR]

theorem start_inventory_trace (l mask : Nat) (a : Array Nat) (groups : List StripFragment)
    (cert : TraceInventory l mask a groups) :
    ∃ q, trace l mask a 12 0 0 (Array.replicate 12 B)=some q ∧
      (∀ g∈groups, q[g.enter]! = g.exit ∧ q[g.exit]! = g.enter) ∧
      (∀ i<12, (∀ g∈groups, g.enter≠i ∧ g.exit≠i) → q[i]! = B) := by
  obtain ⟨q,tr,paired,absent⟩ := inventory_trace_exact l mask a groups cert 12 0 0 (Array.replicate 12 B)
    (by decide) (fun g hg => Or.inr (by simp [allNew])) (by omega) (by simp)
    (by intro g hg yes; have bad := yes _ (cert.geometry g hg).2.2.1; simp at bad)
  exact ⟨q,tr,paired,fun i il no => (absent i il no).trans (by simp [getElem!_pos,il])⟩

#print axioms inventory_trace_exact
#print axioms start_inventory_trace
end PetersenFivePump


namespace PetersenFiveCut

theorem support_selected_chain {V : Type*} {G : SimpleGraph V} {s t : V}
    (p : G.Walk s t) : p.support.IsChain (followsEdge p) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have short : i<p.length := by rw [p.length_support] at hi; omega
  refine ⟨i,short,Or.inl ⟨?_,?_⟩⟩
  · exact p.getVert_eq_support_getElem (by omega)
  · exact p.getVert_eq_support_getElem (by omega)

#print axioms support_selected_chain
end PetersenFiveCut

namespace PetersenFiveBase

variable {n : Nat} {hn:12≤n} {s t : Fin (2*n)} (p : (graph n hn).Walk s t)

def shortInside (u : Nat) : Bool := decide (u<10)
def oldVertices : List Nat := p.support.map Fin.val

theorem old_path_edges : (oldVertices p).IsChain (chosenBy p) := by
  unfold oldVertices
  apply (List.isChain_map Fin.val).mpr
  have h := PetersenFiveCut.support_selected_chain p
  exact h.imp (fun a b e => ⟨a.2,b.2,e⟩)

theorem old_path_nodup (hp:p.IsHamiltonian) : (oldVertices p).Nodup := by
  exact hp.isPath.support_nodup.map Fin.val_injective

theorem old_inside_run_framed (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1)
    (run : List Nat) (hr : run∈PetersenFiveCut.runs shortInside (oldVertices p))
    (hi : ∀ u∈run, u<10) :
    ∃ a b, 10≤a ∧ 10≤b ∧ (a::run++[b]) <:+: oldVertices p ∧
      (a::run++[b]).IsChain (chosenBy p) ∧ (a::run++[b]).Nodup := by
  have he : (oldVertices p).head?=some s.1 := by
    rw [oldVertices,List.head?_map,List.head?_eq_some_head p.support_ne_nil,p.head_support]
    rfl
  have hl : (oldVertices p).getLast?=some t.1 := by
    rw [oldVertices,List.getLast?_map,List.getLast?_eq_some_getLast p.support_ne_nil,p.getLast_support]
    rfl
  obtain ⟨a,b,atA,atB,inc⟩ := PetersenFiveCut.framed_interior_run shortInside (chosenBy p)
    (oldVertices p) s.1 t.1 he hl (by simp [shortInside,show ¬s.1<10 by omega])
    (by simp [shortInside,show ¬t.1<10 by omega]) (old_path_edges p) (old_path_nodup p hp)
    run hr (by simpa [shortInside] using hi)
  have aOut : 10≤a := by simp [shortInside] at atA; omega
  have bOut : 10≤b := by simp [shortInside] at atB; omega
  exact ⟨a,b,aOut,bOut,inc,(old_path_edges p).infix inc,(old_path_nodup p hp).sublist inc.sublist⟩

#print axioms old_inside_run_framed
end PetersenFiveBase


namespace PetersenFiveBase

variable {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)

theorem chosenBit_eq_one {u v : Nat} : chosenBit p u v=1 ↔ chosenBy p u v := by
  unfold chosenBit
  split <;> simp_all

theorem short_slot_bounds {u : Nat} (hu:u<10) :
    pcode u<22 ∧ qcode u<22 ∧ spokeVertex u<22 := by
  refine ⟨?_,?_,?_⟩
  · unfold pcode
    split
    · split <;> omega
    · omega
  · unfold qcode
    split
    · split <;> omega
    · omega
  · unfold spokeVertex
    split <;> omega

theorem short_neighbor_exact (room:15≤n) {u x : Nat} (hu:u<10) (hx:x<22) :
    x∈PetersenFivePump.insideNbr 5 (shortInitial p) (shortAll p).toArray u ↔
      chosenBy p u (decodeStrip n 5 x) := by
  rw [actual_short_neighbors p u hu]
  simp only [List.mem_append]
  have slot (a b : Nat) : x∈(if chosenBit p u a=1 then [b] else []) ↔
      chosenBy p u a ∧ x=b := by
    by_cases yes : chosenBit p u a=1
    · have occurs := (chosenBit_eq_one p).mp yes
      simp [yes,occurs]
    · have no : ¬chosenBy p u a := fun h => yes ((chosenBit_eq_one p).mpr h)
      simp [yes,no]
  rw [slot (prevVertex n u) (pcode u),slot (nextVertex n u) (qcode u),slot (spokeVertex u) (spokeVertex u)]
  obtain ⟨a,b,c⟩ := short_decode_slots room hu
  obtain ⟨aBound,bBound,cBound⟩ := short_slot_bounds hu
  constructor
  · rintro ((⟨e,rfl⟩|⟨e,rfl⟩)|⟨e,rfl⟩)
    · simpa [a] using e
    · simpa [b] using e
    · simpa [c] using e
  · intro edge
    have oldEdge := edge
    obtain ⟨hu',vx,follow⟩ := oldEdge
    rcases only_three_neighbors hn hu' vx (PetersenFiveCut.followsEdge_adj follow) with d|d|d
    · have eq : x=pcode u := decoded_strip_injective (by decide) room (by simpa using hx)
        (by simpa using aBound) (d.trans a.symm)
      left; left; exact ⟨by simpa [d] using edge,eq⟩
    · have eq : x=qcode u := decoded_strip_injective (by decide) room (by simpa using hx)
        (by simpa using bBound) (d.trans b.symm)
      left; right; exact ⟨by simpa [d] using edge,eq⟩
    · have eq : x=spokeVertex u := decoded_strip_injective (by decide) room (by simpa using hx)
        (by simpa using cBound) (d.trans c.symm)
      right; exact ⟨by simpa [d] using edge,eq⟩

theorem inventory_recognizes_actual_word (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1)
    (groups : List PetersenFivePump.StripFragment)
    (cert : PetersenFivePump.TraceInventory 5 (shortInitial p) (shortAll p).toArray groups) :
    ∃ k<32, ∃ M,
      PetersenFivePump.oldWord k 5 0 (shortInitial p)=some (shortAll p) ∧
      PetersenFivePump.literal 5 (shortInitial p) (shortAll p)=some M := by
  obtain ⟨_,k,kb,old⟩ := actual_small_word_is_enumerated p hp hs ht
  obtain ⟨M,hm,_,_⟩ := PetersenFivePump.start_inventory_trace 5 (shortInitial p) _ groups cert
  rw [small_literal_reduces_to_trace p hp hs ht]
  exact ⟨k,kb,M,old,hm⟩

#print axioms short_neighbor_exact
#print axioms inventory_recognizes_actual_word
end PetersenFiveBase

namespace PetersenFivePump

private theorem filter_other (neighbors : List Nat) {a b : Nat} (count:neighbors.length=2)
    (ha:a∈neighbors) (hb:b∈neighbors) (diff:a≠b) :
    neighbors.filter (· != a)=[b] := by
  cases neighbors with
  | nil => simp at count
  | cons u us =>
    cases us with
    | nil => simp at count
    | cons v rest =>
      have nil : rest=[] := by simpa using count
      subst rest
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [Ne.symm diff]

def selectedTriples (l mask : Nat) (a : Array Nat) : Nat → List Nat → Prop
  | _, [] => False
  | _, [last] => 2*l≤last
  | prev, u::v::rest =>
    u<2*l ∧ prev∈insideNbr l mask a u ∧ v∈insideNbr l mask a u ∧
      (insideNbr l mask a u).length=2 ∧ selectedTriples l mask a u (v::rest)

theorem forced_from_two_neighbors (l mask : Nat) (a : Array Nat) :
    ∀ (seq : List Nat) prev, (prev::seq).Nodup → selectedTriples l mask a prev seq →
      forcedRoute l mask a prev seq := by
  intro seq
  induction seq with
  | nil => intro prev nd impossible; exact impossible.elim
  | cons u xs ih =>
    intro prev nd linked
    cases xs with
    | nil => exact linked
    | cons v rest =>
      obtain ⟨hu,one,two,len,tail⟩ := linked
      obtain ⟨before,remain⟩ := List.nodup_cons.mp nd
      have ne : prev≠v := fun e => before (by simp [e])
      exact ⟨hu,filter_other _ len one two ne,ih u remain tail⟩

#print axioms forced_from_two_neighbors
end PetersenFivePump

namespace PetersenFiveBase

variable {n : Nat} {hn:12≤n} {s t:Fin (2*n)} (p : (graph n hn).Walk s t)

private theorem chosen_flip {a b : Nat} (h : chosenBy p a b) : chosenBy p b a := by
  obtain ⟨hb,hc,he⟩ := h
  exact ⟨hc,hb,(PetersenFiveCut.followsEdge_symm p).mp he⟩

theorem old_frame_forces_trace (room:15≤n) (hp:p.IsHamiltonian) (hs:10≤s.1) (ht:10≤t.1)
    (last : Nat) (lh : 10≤last) (lb : last<22) :
    ∀ (interior : List Nat) (prev : Nat),
      (∀ u∈interior, u<10) → prev<22 →
      ((prev::interior++[last]).map (decodeStrip n 5)).IsChain (chosenBy p) →
      (prev::interior++[last]).Nodup →
      PetersenFivePump.forcedRoute 5 (shortInitial p) (shortAll p).toArray prev (interior++[last]) := by
  have make : ∀ (interior : List Nat) (prev : Nat),
      (∀ u∈interior, u<10) → prev<22 →
      ((prev::interior++[last]).map (decodeStrip n 5)).IsChain (chosenBy p) →
      (prev::interior++[last]).Nodup →
      PetersenFivePump.selectedTriples 5 (shortInitial p) (shortAll p).toArray prev (interior++[last]) := by
    intro interior
    induction interior with
    | nil => intro prev all bd chain nd; exact lh
    | cons u rest ih =>
      intro prev all pb chain nd
      have cu : u<10 := all u (by simp)
      have restAll : ∀ x∈rest, x<10 := fun x hx => all x (List.mem_cons_of_mem _ hx)
      have tripleLen := actual_short_word_degrees p hp hs ht u cu
      change ((prev::u::(rest++[last])).map (decodeStrip n 5)).IsChain (chosenBy p) at chain
      change (prev::u::(rest++[last])).Nodup at nd
      simp only [List.map_cons] at chain
      obtain ⟨e,cont⟩ := List.isChain_cons_cons.mp chain
      have next := ih u restAll (by omega) cont (List.nodup_cons.mp nd).2
      have pEq : decodeStrip n 5 u=u := by simp [decodeStrip,cu]
      have e' := chosen_flip p e
      rw [pEq] at e'
      have actualOne := (short_neighbor_exact p room cu pb).mpr e'
      have nb (x : Nat) (inList : x∈rest++[last]) : x<22 := by
        rcases List.mem_append.mp inList with l|h
        · have := restAll x l; omega
        · have eq := List.mem_singleton.mp h; omega
      have nonempty : rest++[last]≠[] := by simp
      generalize eq : rest++[last] = ys at cont next nonempty
      cases ys with
      | nil => contradiction
      | cons v tail =>
        rw [List.map_cons] at cont
        obtain ⟨e2,_⟩ := List.isChain_cons_cons.mp cont
        rw [pEq] at e2
        have vb : v<22 := nb v (eq.symm ▸ List.mem_cons_self)
        have two := (short_neighbor_exact p room cu vb).mpr e2
        change PetersenFivePump.selectedTriples 5 (shortInitial p) (shortAll p).toArray prev
          (u::(rest++[last]))
        rw [eq]
        exact ⟨cu,actualOne,two,tripleLen,next⟩
  intro int first all bd chain nd
  exact PetersenFivePump.forced_from_two_neighbors 5 (shortInitial p) (shortAll p).toArray
    (int++[last]) first nd (make int first all bd chain nd)

#print axioms old_frame_forces_trace
end PetersenFiveBase

namespace PetersenFiveBase
theorem exitNbr_short_corresponds (mask : Nat) (w : Array Nat) (i : Nat) (hi:i<12) :
    PetersenFivePump.exitNbr 5 mask w i = [inPort 5 i] ↔
    10+i ∈ PetersenFivePump.insideNbr 5 mask w (inPort 5 i) := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [PetersenFivePump.exitNbr,inPort,PetersenFivePump.insideNbr]

#print axioms exitNbr_short_corresponds
end PetersenFiveBase

namespace PetersenFiveBase

theorem old_exit_exact {n : Nat} {hn : 12≤n} {s t : Fin (2*n)}
    (p : (graph n hn).Walk s t) (room : 15≤n) (i : Nat) (hi : i<12) :
    PetersenFivePump.exitNbr 5 (shortInitial p) (shortAll p).toArray i=[inPort 5 i] ↔
      chosenBy p (inPort 5 i) (outPort n 5 i) := by
  rw [exitNbr_short_corresponds _ _ i hi]
  have port := ports_are_crossing_edges (l:=5) (n:=n) (by decide) (by omega) hi
  rw [short_neighbor_exact p room (by simpa using port.1) (by omega : 10+i<22)]
  have decode : decodeStrip n 5 (10+i)=outPort n 5 i := by
    unfold decodeStrip
    simp [show ¬10+i<2*5 by omega,show 10+i-2*5=i by omega]
  rw [decode]

#print axioms old_exit_exact
end PetersenFiveBase
