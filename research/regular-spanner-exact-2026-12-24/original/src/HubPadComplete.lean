import HubLeExceptPad
import WindowStripBase
open Finset GraphClassRows Classical WindowStructure HubEndpointCheck
namespace HubIntegrated
variable {n:ℕ}
def padGraph (A:Fin n→Fin n→Bool) (a:Fin n) : Fin (n+1)→Fin (n+1)→Bool :=
  Fin.lastCases (Fin.lastCases false (fun y=>decide (y=a)))
    (fun x=>Fin.lastCases (decide (x=a)) (fun y=>A x y))
def padClass (isD:Fin n→Bool) : Fin (n+1)→Bool :=
  Fin.lastCases false isD
theorem padGraph_symm {A:Fin n→Fin n→Bool} {a:Fin n}
    (hs:∀ x y,A x y=A y x) : ∀ x y,padGraph A a x y=padGraph A a y x := by
  intro x y
  induction x using Fin.lastCases <;> induction y using Fin.lastCases <;> simp [padGraph,hs]
theorem padGraph_loop {A:Fin n→Fin n→Bool} {a:Fin n}
    (hl:∀ x,A x x=false) : ∀ x,padGraph A a x x=false := by
  intro x; induction x using Fin.lastCases <;> simp [padGraph,hl]
theorem padGraph_old_degree (A:Fin n→Fin n→Bool) (a x:Fin n) :
    GraphClassRows.d (padGraph A a) x.castSucc=GraphClassRows.d A x+indicator (x=a) := by
  unfold GraphClassRows.d
  rw [Fin.sum_univ_castSucc]
  simp [padGraph,indicator,add_comm]
theorem padGraph_new_degree (A:Fin n→Fin n→Bool) (a:Fin n) :
    GraphClassRows.d (padGraph A a) (Fin.last n)=1 := by
  unfold GraphClassRows.d
  rw [Fin.sum_univ_castSucc]
  simp [padGraph,indicator]
theorem padGraph_class_counts (isD:Fin n→Bool) :
    (∑ x:Fin (n+1),indicator (padClass isD x=true))=(∑ x:Fin n,indicator (isD x=true)) ∧
    (∑ x:Fin (n+1),indicator (padClass isD x=false))=(∑ x:Fin n,indicator (isD x=false))+1 := by
  constructor <;> rw [Fin.sum_univ_castSucc] <;> simp [padClass,indicator]
theorem padGraph_edges (A:Fin n→Fin n→Bool) (a:Fin n)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false) :
    (edgeSet (padGraph A a)).card=(edgeSet A).card+1 := by
  have h1:=degreeSumEdges A hs hl
  have h2:=degreeSumEdges (padGraph A a) (padGraph_symm hs) (padGraph_loop hl)
  rw [Fin.sum_univ_castSucc] at h2
  simp only [padGraph_old_degree,padGraph_new_degree,sum_add_distrib] at h2
  have hsum:(∑ x:Fin n,indicator (x=a))=1:=by simp [indicator]
  rw [hsum] at h2
  omega
#print axioms padGraph_edges
theorem padGraph_old_need (A:Fin n→Fin n→Bool) (a x:Fin n) :
    (∑ v:Fin n,indicator (A x v=true)*GraphClassRows.d A v)≤
      ∑ v:Fin (n+1),indicator (padGraph A a x.castSucc v=true)*GraphClassRows.d (padGraph A a) v := by
  rw [Fin.sum_univ_castSucc]
  simp only [padGraph,Fin.lastCases_castSucc,Fin.lastCases_last]
  simp only [padGraph_old_degree,padGraph_new_degree]
  calc
    _≤∑ v:Fin n,indicator (A x v=true)*(GraphClassRows.d A v+indicator (v=a)) := by
      apply sum_le_sum
      intro v hv
      exact Nat.mul_le_mul_left _ (by omega)
    _≤_ := by omega

theorem padGraph_old_reach {A:Fin n→Fin n→Bool} {a x y:Fin n}
    (hs:∀ v u,A v u=A u v) (hl:∀ v,A v v=false)
    (h:Relation.ReflTransGen (fun v u=>edgeLabel v u∈edgeSet A) x y) :
    Relation.ReflTransGen (fun v u=>edgeLabel v u∈edgeSet (padGraph A a)) x.castSucc y.castSucc := by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | @tail t u hxy hstep ih =>
    have hA: A t u=true := (edgeLabel_mem hs hl t u).mp hstep
    have hP:padGraph A a t.castSucc u.castSucc=true := by simpa [padGraph] using hA
    exact ih.tail ((edgeLabel_mem (padGraph_symm hs) (padGraph_loop hl) _ _).mpr hP)

theorem padGraph_conn {A:Fin n→Fin n→Bool} {a:Fin n}
    (hs:∀ v u,A v u=A u v) (hl:∀ v,A v v=false)
    (hconn:∀ x y,Relation.ReflTransGen (fun v u=>edgeLabel v u∈edgeSet A) x y) :
    ∀ x y,Relation.ReflTransGen (fun v u=>edgeLabel v u∈edgeSet (padGraph A a)) x y := by
  have h1 : edgeLabel a.castSucc (Fin.last n)∈edgeSet (padGraph A a) :=
    (edgeLabel_mem (padGraph_symm hs) (padGraph_loop hl) _ _).mpr (by simp [padGraph])
  have h2 : edgeLabel (Fin.last n) a.castSucc∈edgeSet (padGraph A a) :=
    (edgeLabel_mem (padGraph_symm hs) (padGraph_loop hl) _ _).mpr (by simp [padGraph])
  intro x y
  induction x using Fin.lastCases <;> induction y using Fin.lastCases
  · exact Relation.ReflTransGen.refl
  · exact (Relation.ReflTransGen.single h2).trans (padGraph_old_reach hs hl (hconn _ _))
  · exact (padGraph_old_reach hs hl (hconn _ _)).tail h1
  · exact padGraph_old_reach hs hl (hconn _ _)

theorem pad_slack_exists {n d p m ρ L:ℕ}
    (hd:4≤d) (hp:2≤p) (hρ:1≤ρ) (hm:1≤m)
    (A:Fin n→Fin n→Bool) (isD:Fin n→Bool)
    (hs:∀ x y,A x y=A y x) (hl:∀ x,A x x=false)
    (he:(edgeSet A).card+2=d+L+m)
    (hD:∑ x,indicator (isD x=true)=d)
    (hL:∑ x,indicator (isD x=false)=L) :
    ∃ x,GraphClassRows.d A x<(if isD x then m+ρ else p+ρ-1) := by
  by_contra! h
  have hsum:=sum_le_sum (fun x (hx:x∈univ)=>h x)
  have heq : (∑ x:Fin n,(if isD x then m+ρ else p+ρ-1))=d*(m+ρ)+L*(p+ρ-1) := by
    have hlocal : ∀ x:Fin n,(if isD x then m+ρ else p+ρ-1)=indicator (isD x=true)*(m+ρ)+indicator (isD x=false)*(p+ρ-1) := by
      intro x; cases isD x <;> simp [indicator]
    rw [sum_congr rfl (fun x hx=>hlocal x),sum_add_distrib,←sum_mul,←sum_mul,hD,hL]
  rw [heq,degreeSumEdges A hs hl] at hsum
  have hE2: (edgeSet A).card*2+4=2*d+2*L+2*m:=by omega
  have h1:2≤p+ρ-1:=by omega
  have h2:=Nat.mul_le_mul_left L h1
  have h3:2*d+2*m≤d*(m+ρ)+2:=by
    zify at *
    have hmul:=mul_nonneg (show 0≤(d:ℤ)-2 by omega) (show 0≤(m:ℤ)-1 by omega)
    have hmul':=mul_nonneg (show 0≤(d:ℤ) by positivity) (show 0≤(ρ:ℤ)-1 by omega)
    nlinarith only [hmul,hmul']
  omega
#print axioms padGraph_old_need
#print axioms padGraph_conn
#print axioms pad_slack_exists
theorem hub_le_no_complete {n d p m ρ L : ℕ}
    (hd : 4≤d) (hp : 2≤p) (hp' : p≤d)
    (hpar : (d*p)%2=0) (hρ : 1≤ρ) (hmpos : 1≤m)
    (hS : m+ρ≤sFor d p) (hcond : p*(d+1-p)≤ρ*(2*p+ρ-1))
    (hLL : L≤p+ρ) (hne : (d,p,m,ρ)≠(4,3,2,1))
    (A : Fin n→Fin n→Bool) (isD : Fin n→Bool)
    (hl : ∀ x,A x x=false) (hs : ∀ x y,A x y=A y x)
    (hconn : ∀ a b,Relation.ReflTransGen (fun a b=>edgeLabel a b∈edgeSet A) a b)
    (he : (edgeSet A).card+2=d+L+m)
    (hD : ∑ x,indicator (isD x=true)=d)
    (hL : ∑ x,indicator (isD x=false)=L)
    (hDeg : ∀ x, if isD x then 2≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤m+ρ else
      1≤GraphClassRows.d A x ∧ GraphClassRows.d A x≤p+ρ-1)
    (hNeed : ∀ x,isD x=true → d+p-1≤∑ v,indicator (A x v=true)*GraphClassRows.d A v) : False := by
  generalize ht:p+ρ-L=t
  induction t generalizing n L with
  | zero =>
    exact hub_le_no_exceptPad hd hp hp' hpar hρ hmpos hS hcond hLL hne (Or.inl (by omega))
      A isD hl hs hconn he hD hL hDeg hNeed
  | succ t ih =>
    obtain ⟨a,ha⟩:=pad_slack_exists hd hp hρ hmpos A isD hs hl he hD hL
    let A':=padGraph A a
    let D':=padClass isD
    have hDeg' : ∀ x:Fin (n+1),if D' x then 2≤GraphClassRows.d A' x∧GraphClassRows.d A' x≤m+ρ else
        1≤GraphClassRows.d A' x∧GraphClassRows.d A' x≤p+ρ-1 := by
      intro x
      induction x using Fin.lastCases with
      | last => simp [A',D',padClass,padGraph_new_degree]; omega
      | cast x =>
        simp only [D',padClass,Fin.lastCases_castSucc]
        change if isD x then 2≤GraphClassRows.d (padGraph A a) x.castSucc∧GraphClassRows.d (padGraph A a) x.castSucc≤m+ρ
          else 1≤GraphClassRows.d (padGraph A a) x.castSucc∧GraphClassRows.d (padGraph A a) x.castSucc≤p+ρ-1
        rw [padGraph_old_degree]
        by_cases hxa:x=a
        · subst x
          have hh:=hDeg a
          cases h:isD a <;> simp [h,indicator] at hh ha ⊢ <;> omega
        · have hh:=hDeg x
          cases h:isD x <;> simp [h,hxa,indicator] at hh ⊢ <;> omega
    have hNeed' : ∀ x:Fin (n+1),D' x=true→d+p-1≤∑ v,indicator (A' x v=true)*GraphClassRows.d A' v := by
      intro x
      induction x using Fin.lastCases with
      | last => simp [D',padClass]
      | cast x =>
        intro hx
        simp only [D',padClass,Fin.lastCases_castSucc] at hx
        exact (hNeed x hx).trans (padGraph_old_need A a x)
    have he' : (edgeSet A').card+2=d+(L+1)+m := by
      have hh:=padGraph_edges A a hs hl
      change (edgeSet A').card=(edgeSet A).card+1 at hh
      omega
    have hD' : ∑ x:Fin (n+1),indicator (D' x=true)=d := (padGraph_class_counts isD).1.trans hD
    have hL' : ∑ x:Fin (n+1),indicator (D' x=false)=L+1 := by rw [(padGraph_class_counts isD).2,hL]
    exact ih (L:=L+1) (by omega) A' D' (padGraph_loop hl) (padGraph_symm hs) (padGraph_conn hs hl hconn) he' hD' hL' hDeg' hNeed' (by omega)
#print axioms hub_le_no_complete
end HubIntegrated
