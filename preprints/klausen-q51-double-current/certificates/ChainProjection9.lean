import Mathlib
namespace ChainProjection
open Finset

def bitMass (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def weight (p : ℝ) {L : ℕ} (b : Fin L → Bool) : ℝ :=
  ∏ i,bitMass p (b i)

theorem total_weight (p : ℝ) (L : ℕ) : ∑ b : Fin L → Bool,weight p b = 1 := by
  unfold weight
  rw [←Fintype.prod_sum]
  simp [bitMass]

theorem all_open_weight (p : ℝ) (L : ℕ) : weight p (fun _ : Fin L=>true) = p^L := by
  simp [weight,bitMass]

def fullOpen {L : ℕ} (b : Fin L → Bool) : Bool :=
  decide (b = fun _ => true)

def output {L : ℕ} (a b : Bool) (sprinkle : Fin L → Bool) : Bool :=
  a || b || fullOpen sprinkle

def edgeMass (p : ℝ) (a b s : Bool) : ℝ :=
  if a || b then (if s then 1 else 0) else bitMass p s

theorem full_open_mass (p : ℝ) (L : ℕ) :
  (∑ u : Fin L → Bool, if fullOpen u then weight p u else 0) = p^L := by
  unfold fullOpen
  simp only [decide_eq_true_eq]
  simp [all_open_weight]

theorem closed_mass (p : ℝ) (L : ℕ) :
  (∑ u : Fin L → Bool, if fullOpen u then 0 else weight p u) = 1-p^L := by
  have h := total_weight p L
  have ho := full_open_mass p L
  have hsplit : (∑ u : Fin L → Bool,weight p u) =
      (∑ u : Fin L → Bool,if fullOpen u then weight p u else 0) +
      (∑ u : Fin L → Bool,if fullOpen u then 0 else weight p u) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    split <;> simp_all
  linarith

theorem path_mass (x : ℝ) (L : ℕ) (a b s : Bool) :
    (∑ u : Fin L → Bool,if output a b u = s then weight (x^2) u else 0) =
       edgeMass ((x^L)^2) a b s := by
  have hp : (x^2)^L=(x^L)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 2 L]
  cases a <;> cases b <;> cases s <;> simp [output,edgeMass,bitMass,total_weight,full_open_mass,hp]
  rw [←hp,←closed_mass]
  apply sum_congr rfl
  intro u _
  cases fullOpen u <;> rfl

variable {E : Type} [Fintype E] [DecidableEq E]

theorem joint_projection (x : ℝ) (L : ℕ) (a b target : E → Bool) :
    (∑ u : E → Fin L → Bool,
      ∏ e,if output (a e) (b e) (u e) = target e then weight (x^2) (u e) else 0) =
    ∏ e,edgeMass ((x^L)^2) (a e) (b e) (target e) := by
  calc
    _ = ∏ e,∑ u : Fin L → Bool,if output (a e) (b e) u = target e then weight (x^2) u else 0 :=
      (Fintype.prod_sum (fun e u=>if output (a e) (b e) u=target e then weight (x^2) u else 0)).symm
    _ = _ := prod_congr rfl (fun e _=>path_mass x L (a e) (b e) (target e))

theorem constant_chain (L : ℕ) (f : Fin (L+1) → Bool)
    (h : ∀ i : Fin L,f i.castSucc=f i.succ) (j : Fin (L+1)) : f j=f 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => rw [←h i]; exact ih


def liftLoop (L : ℕ) (a : E → Bool) : E → Fin (L+1) → Bool :=
  fun e _=>a e

def baseLoopWeight (x : ℝ) (a : E → Bool) : ℝ :=
  ∏ e,if a e then x else 1

def expandedLoopWeight (x : ℝ) (L : ℕ) (a : E → Fin (L+1) → Bool) : ℝ :=
  ∏ e,∏ j,if a e j then x else 1

omit [Fintype E] [DecidableEq E] in
theorem lift_injective (L : ℕ) : Function.Injective (liftLoop (E:=E) L) := by
  intro a b h
  funext e
  exact congrFun (congrFun h e) 0

omit [DecidableEq E] in
theorem lift_weight (x : ℝ) (L : ℕ) (a : E → Bool) :
    expandedLoopWeight x L (liftLoop L a) = baseLoopWeight (x^(L+1)) a := by
  unfold expandedLoopWeight baseLoopWeight liftLoop
  apply prod_congr rfl
  intro e _
  cases a e <;> simp

omit [Fintype E] [DecidableEq E] in
theorem lifted_if_constant (L : ℕ) (f : E → Fin (L+1) → Bool)
    (h : ∀ (e : E) (i : Fin L), f e i.castSucc=f e i.succ) :
    f=liftLoop L (fun e=>f e 0) := by
  funext e j
  exact constant_chain L (f e) (h e) j

def baseMass (x : ℝ) (S : Finset (E → Bool)) (target : E → Bool) : ℝ :=
  ∑ a ∈ S,∑ b ∈ S,baseLoopWeight x a * baseLoopWeight x b *
    ∏ e,edgeMass (x^2) (a e) (b e) (target e)

def expandedMass (x : ℝ) (L : ℕ) (S : Finset (E → Bool)) (target : E → Bool) : ℝ :=
  ∑ a ∈ S.image (liftLoop L),∑ b ∈ S.image (liftLoop L),
      expandedLoopWeight x L a * expandedLoopWeight x L b *
        (∑ u : E → Fin (L+1) → Bool,
          ∏ e,if output (a e 0) (b e 0) (u e) = target e then weight (x^2) (u e) else 0)

theorem expanded_mass_matches (x : ℝ) (L : ℕ) (S : Finset (E → Bool)) (target : E → Bool) :
    expandedMass x L S target = baseMass (x^(L+1)) S target := by
  unfold expandedMass baseMass
  rw [sum_image (fun a _ b _ h=>lift_injective L h)]
  apply sum_congr rfl
  intro a _
  rw [sum_image (fun a _ b _ h=>lift_injective L h)]
  apply sum_congr rfl
  intro b _
  rw [lift_weight,lift_weight,joint_projection]
  rfl

omit [DecidableEq E] in
theorem expanded_loop_normalizer (x : ℝ) (L : ℕ) (S : Finset (E → Bool)) :
    (∑ a ∈ S.image (liftLoop L),expandedLoopWeight x L a) =
    ∑ a ∈ S,baseLoopWeight (x^(L+1)) a := by
  rw [sum_image (fun a _ b _ h=>lift_injective L h)]
  exact sum_congr rfl (fun a _=>lift_weight x L a)


theorem grid_parameter : ∃ x : ℝ, 0<x ∧ x<1 ∧ x^(400:ℕ)=1/2 := by
  let x : ℝ := (1/2:ℝ)^(1/(400:ℝ))
  refine ⟨x,Real.rpow_pos_of_pos (by norm_num) _,?_,?_⟩
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  · have h := (Real.rpow_mul_natCast (by norm_num : 0≤(1/2:ℝ)) (1/(400:ℝ)) 400).symm
    change x^(400:ℕ)=1/2
    norm_num at h
    exact h


section Even
variable {V : Type} [DecidableEq V]
def bitNat (b : Bool) : ℕ := if b then 1 else 0

def baseEven (src dst : E → V) (a : E → Bool) : Prop :=
  ∀ v, (∑ e, ((if src e = v then bitNat (a e) else 0) +
              (if dst e = v then bitNat (a e) else 0))) % 2=0

def expandedEven (src dst : E → V) (L : ℕ) (a : E → Fin (L+1) → Bool) : Prop :=
  (∀ (e : E) (i : Fin L), a e i.castSucc = a e i.succ) ∧
  ∀ v, (∑ e, ((if src e = v then bitNat (a e 0) else 0) +
              (if dst e = v then bitNat (a e (Fin.last L)) else 0))) % 2=0

omit [DecidableEq E] in
theorem expanded_even_iff (src dst : E → V) (L : ℕ) (f : E → Fin (L+1) → Bool) :
    expandedEven src dst L f ↔ ∃ a,baseEven src dst a ∧ f=liftLoop L a := by
  constructor
  · intro hf
    have h := lifted_if_constant L f hf.1
    refine ⟨fun e=>f e 0,?_,h⟩
    have he := hf.2
    rw [h] at he
    exact he
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun _ _=>rfl,ha⟩
end Even


section Pullback
omit [Fintype E] [DecidableEq E] in
theorem full_open_mono {L : ℕ} (a b : Fin L → Bool)
    (h : ∀ i,a i=true → b i=true) (ha : fullOpen a=true) : fullOpen b=true := by
  simp only [fullOpen,decide_eq_true_eq] at ha ⊢
  funext i
  exact h i (congrFun ha i)

theorem full_open_output {L : ℕ} (a b : Bool) (u : Fin L → Bool) :
    fullOpen (fun i=>a || b || u i)=output a b u := by
  cases a <;> cases b <;> simp [fullOpen,output]

def projection {L : ℕ} (u : E → Fin L → Bool) : E → Bool :=
  fun e=>fullOpen (u e)

omit [Fintype E] [DecidableEq E] in
theorem projection_mono {L : ℕ} (a b : E → Fin L → Bool)
    (h : ∀ e i,a e i=true → b e i=true) (e : E)
    (ha : projection a e=true) : projection b e=true :=
  full_open_mono (a e) (b e) (h e) ha

omit [Fintype E] [DecidableEq E] in
theorem event_pullback_increasing {L : ℕ} (A : (E → Bool) → Bool)
    (hA : ∀ a b,(∀ e,a e=true → b e=true) → A a=true → A b=true)
    (a b : E → Fin L → Bool) (hab : ∀ e i,a e i=true → b e i=true)
    (ha : A (projection a)=true) : A (projection b)=true :=
  hA _ _ (fun e he=>projection_mono a b hab e he) ha

def eventMass (w : (E → Bool) → ℝ) (A : (E → Bool) → Bool) : ℝ :=
  ∑ t,if A t then w t else 0

def negAssoc (w : (E → Bool) → ℝ) (A B : (E → Bool) → Bool) : Prop :=
  eventMass w (fun a=>A a && B a) * (∑ t,w t) < eventMass w A * eventMass w B

theorem preserves_negAssoc (x : ℝ) (L : ℕ) (S : Finset (E → Bool))
    (A B : (E → Bool) → Bool)
    (h : negAssoc (baseMass (x^(L+1)) S) A B) :
    negAssoc (expandedMass x L S) A B := by
  have he : expandedMass x L S=baseMass (x^(L+1)) S := funext (expanded_mass_matches x L S)
  rwa [he]

theorem grid_preserves_negAssoc (S : Finset (E → Bool)) (A B : (E → Bool) → Bool)
    (h : negAssoc (baseMass (1/2) S) A B) :
    ∃ x : ℝ,0<x ∧ x<1 ∧ negAssoc (expandedMass x 399 S) A B := by
  obtain ⟨x,hp,hl,he⟩:=grid_parameter
  refine ⟨x,hp,hl,preserves_negAssoc x 399 S A B ?_⟩
  change negAssoc (baseMass (x^400) S) A B
  rwa [he]
end Pullback


section Dependent
def dlift (L : E → ℕ) (a : E → Bool) : ∀ e,Fin (L e+1) → Bool :=
  fun e _=>a e

omit [Fintype E] [DecidableEq E] in
theorem dlift_injective (L : E → ℕ) : Function.Injective (dlift L) := by
  intro a b h
  funext e
  exact congrFun (congrFun h e) 0

def dbaseWeight (y : E → ℝ) (a : E → Bool) : ℝ :=
  ∏ e,if a e then y e else 1

def dloopWeight (x : ℝ) (L : E → ℕ) (a : ∀ e,Fin (L e+1) → Bool) : ℝ :=
  ∏ e,∏ i,if a e i then x else 1

omit [DecidableEq E] in
theorem dlift_weight (x : ℝ) (L : E → ℕ) (a : E → Bool) :
    dloopWeight x L (dlift L a) = dbaseWeight (fun e=>x^(L e+1)) a := by
  unfold dloopWeight dbaseWeight dlift
  apply prod_congr rfl
  intro e _
  cases a e <;> simp

theorem djoint_projection (x : ℝ) (L : E → ℕ) (a b target : E → Bool) :
    (∑ u : ∀ e,Fin (L e+1) → Bool,
      ∏ e,if output (a e) (b e) (u e)=target e then weight (x^2) (u e) else 0) =
    ∏ e,edgeMass ((x^(L e+1))^2) (a e) (b e) (target e) := by
  calc
    _ = ∏ e,∑ u : Fin (L e+1) → Bool,
      if output (a e) (b e) u=target e then weight (x^2) u else 0 :=
        (Fintype.prod_sum (fun e u=>if output (a e) (b e) u=target e then weight (x^2) u else 0)).symm
    _ = _ := prod_congr rfl (fun e _=>path_mass x (L e+1) (a e) (b e) (target e))

def dbaseMass (y : E → ℝ) (S : Finset (E → Bool)) (target : E → Bool) : ℝ :=
  ∑ a ∈ S,∑ b ∈ S,dbaseWeight y a * dbaseWeight y b *
    ∏ e,edgeMass ((y e)^2) (a e) (b e) (target e)

def dexpandedMass (x : ℝ) (L : E → ℕ) (S : Finset (E → Bool)) (target : E → Bool) : ℝ :=
  ∑ a ∈ S.image (dlift L),∑ b ∈ S.image (dlift L),
    dloopWeight x L a * dloopWeight x L b *
    (∑ u : ∀ e,Fin (L e+1) → Bool,
     ∏ e,if output (a e 0) (b e 0) (u e)=target e then weight (x^2) (u e) else 0)

theorem dexpanded_mass_matches (x : ℝ) (L : E → ℕ) (S : Finset (E → Bool)) (target : E → Bool) :
    dexpandedMass x L S target=dbaseMass (fun e=>x^(L e+1)) S target := by
  unfold dexpandedMass dbaseMass
  rw [sum_image (fun a _ b _ h=>dlift_injective L h)]
  apply sum_congr rfl
  intro a _
  rw [sum_image (fun a _ b _ h=>dlift_injective L h)]
  apply sum_congr rfl
  intro b _
  rw [dlift_weight,dlift_weight,djoint_projection]
  rfl

omit [DecidableEq E] in
theorem dexpanded_normalizer (x : ℝ) (L : E → ℕ) (S : Finset (E → Bool)) :
    (∑ a ∈ S.image (dlift L),dloopWeight x L a)=∑ a ∈ S,dbaseWeight (fun e=>x^(L e+1)) a := by
  rw [sum_image (fun a _ b _ h=>dlift_injective L h)]
  exact sum_congr rfl (fun a _=>dlift_weight x L a)

def dexpandedEven {V : Type} [DecidableEq V] (src dst : E → V) (L : E → ℕ)
    (a : ∀ e,Fin (L e+1) → Bool) : Prop :=
  (∀ (e : E) (i : Fin (L e)),a e i.castSucc=a e i.succ) ∧
  ∀ v,(∑ e,((if src e=v then bitNat (a e 0) else 0)+
            (if dst e=v then bitNat (a e (Fin.last (L e))) else 0)))%2=0

omit [DecidableEq E] in
theorem dexpanded_even_iff {V : Type} [DecidableEq V] (src dst : E → V) (L : E → ℕ)
    (f : ∀ e,Fin (L e+1) → Bool) :
    dexpandedEven src dst L f ↔ ∃ a,baseEven src dst a ∧ f=dlift L a := by
  constructor
  · intro hf
    have h : f=dlift L (fun e=>f e 0) := by
      funext e i
      exact constant_chain (L e) (f e) (hf.1 e) i
    refine ⟨fun e=>f e 0,?_,h⟩
    have he:=hf.2
    rw [h] at he
    exact he
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun _ _=>rfl,ha⟩

def dprojection (L : E → ℕ) (u : ∀ e,Fin (L e+1) → Bool) : E → Bool :=
  fun e=>fullOpen (u e)

omit [Fintype E] [DecidableEq E] in
theorem dpullback_increasing (L : E → ℕ) (A : (E → Bool) → Bool)
    (hA : ∀ a b,(∀ e,a e=true → b e=true) → A a=true → A b=true)
    (a b : ∀ e,Fin (L e+1) → Bool) (hab : ∀ e i,a e i=true → b e i=true)
    (ha : A (dprojection L a)=true) : A (dprojection L b)=true :=
  hA _ _ (fun e he=>full_open_mono (a e) (b e) (hab e) he) ha

theorem d_preserves_negAssoc (x : ℝ) (L : E → ℕ) (S : Finset (E → Bool))
    (A B : (E → Bool) → Bool)
    (h : negAssoc (dbaseMass (fun e=>x^(L e+1)) S) A B) :
    negAssoc (dexpandedMass x L S) A B := by
  have he : dexpandedMass x L S=dbaseMass (fun e=>x^(L e+1)) S :=
    funext (dexpanded_mass_matches x L S)
  rwa [he]
end Dependent

end ChainProjection
#print axioms ChainProjection.total_weight
#print axioms ChainProjection.full_open_mass
#print axioms ChainProjection.closed_mass
#print axioms ChainProjection.path_mass
#print axioms ChainProjection.joint_projection
#print axioms ChainProjection.constant_chain

#print axioms ChainProjection.lift_injective
#print axioms ChainProjection.lift_weight
#print axioms ChainProjection.lifted_if_constant
#print axioms ChainProjection.expanded_mass_matches
#print axioms ChainProjection.expanded_loop_normalizer

#print axioms ChainProjection.grid_parameter

#print axioms ChainProjection.expanded_even_iff

#print axioms ChainProjection.full_open_mono
#print axioms ChainProjection.full_open_output
#print axioms ChainProjection.projection_mono
#print axioms ChainProjection.event_pullback_increasing
#print axioms ChainProjection.preserves_negAssoc
#print axioms ChainProjection.grid_preserves_negAssoc

#print axioms ChainProjection.dlift_injective
#print axioms ChainProjection.dlift_weight
#print axioms ChainProjection.djoint_projection
#print axioms ChainProjection.dexpanded_mass_matches
#print axioms ChainProjection.dexpanded_normalizer
#print axioms ChainProjection.dexpanded_even_iff
#print axioms ChainProjection.dpullback_increasing
#print axioms ChainProjection.d_preserves_negAssoc
