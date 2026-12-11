# Lean skeleton (TEXT ONLY, not compiled)
```lean
import Mathlib
open Finset

namespace OreClique
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- relative degree inside a vertex set `S` -/
def degIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : V) : ℕ :=
  (S.filter (G.Adj x)).card

/-- edges of H as ordered pairs X→Y given a 2-colouring `col` -/
def orientedEdges (H : SimpleGraph V) [DecidableRel H.Adj] (col : V → Fin 2) : Finset (V × V) :=
  (univ ×ˢ univ).filter (fun p => H.Adj p.1 p.2 ∧ col p.1 = 0)

def Close (G : SimpleGraph V) (p q : V × V) : Prop :=
  p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2 ∨
  G.Adj p.1 q.1 ∨ G.Adj p.1 q.2 ∨ G.Adj p.2 q.1 ∨ G.Adj p.2 q.2

structure Inst (G : SimpleGraph V) [DecidableRel G.Adj] where
  S    : Finset V
  E    : Finset (V × V)            -- oriented edges of the bipartite strong clique H, X→Y
  col  : V → Fin 2
  sub  : ∀ p ∈ E, p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2 ∧ col p.1 = 0 ∧ col p.2 = 1
  clique : ∀ p ∈ E, ∀ q ∈ E, Close G p q

def Inst.sigma (I : Inst G) : ℕ := I.E.sup (fun p => degIn G I.S p.1 + degIn G I.S p.2)
def Inst.hdeg (I : Inst G) (x : V) : ℕ := (I.E.filter (fun p => p.1 = x ∨ p.2 = x)).card
def Inst.Delta (I : Inst G) : ℕ := I.S.sup I.hdeg

noncomputable def Γ (β Δ s : ℝ) : ℝ := Δ*(s-Δ) + Δ^2*β*(s-Δ)^2/(Δ^2+β*(s-Δ)^2)

/-- KMP one-step, parametrised by an IH constant β. -/
theorem one_step (β : ℝ) (hβ : 0 ≤ β)
    (IH : ∀ J : Inst G, J.E.card < I.E.card → (J.E.card : ℝ) ≤ β * (J.sigma : ℝ)^2)
    (I : Inst G) (h2 : 2 ≤ I.E.card) :
    (I.E.card : ℝ) ≤ Γ β I.Delta I.sigma := by sorry

/-- Step 1 (new): Δ·|E(F)| ≤ Δ(F)·Π + Σ_{x∈B_X} h_x f_x. -/
theorem step1 (I : Inst G) (v : V) /- KMP data … -/ : True := by sorry

/-- Real inequality, proved from the certificate. -/
theorem lemmaC (t d ε : ℝ) (ht : 0 < t) (ht1 : t < 1) (hd : 0 < d) (hdt : d ≤ t) (hds : d < 1 - t)
    (hε : 0 ≤ ε) (hU : ε ≤ min ((2991/10000)*(1-t)^2) (Γ (2991/10000) d (1-t))) :
    t*(1-t) + ε - (t/d)*ε^2/(t^2+ε) ≤ 2991/10000 := by sorry  -- := Cert.sound Cert.data (by decide +kernel) …

theorem main (I : Inst G) : (I.E.card : ℝ) ≤ (2991/10000) * (I.sigma : ℝ)^2 := by
  -- strong induction on I.E.card; cases E(F)=∅ / |E(F)|=1 / ≥2; combine (1),(2),(3), one_step, lemmaC
  sorry
end OreClique

namespace OreClique.Cert
inductive Cert | leaf (e0 : ℚ) | empty | splitT (l r : Cert) | splitD (l r : Cert)
def β : ℚ := 2991/10000
def Tbar (t0 t1 : ℚ) : ℚ := if t0 ≤ 1/2 ∧ 1/2 ≤ t1 then 1/4 else max (t0*(1-t0)) (t1*(1-t1))
def leafBound (t0 t1 d0 d1 e0 : ℚ) : ℚ :=
  let d1' := min d1 (min t1 (1-t0)); let s1 := 1 - t0
  let k := max 1 (t0/d1'); let c := t1*t1
  let X1 := β*(s1-d0)^2
  let Ub := min (β*s1*s1) (if s1 - d0 ≤ 0 then 0 else d1'*(s1-d0) + d1'*d1'*X1/(d1'*d1'+X1))
  let e := max 0 (min e0 Ub)
  let ψ := fun x : ℚ => x - k*x*x/(c+x)
  let dψ := 1 - k*(e*e+2*c*e)/((c+e)*(c+e))
  Tbar t0 t1 + ψ e + max (dψ*(0-e)) (dψ*(Ub-e))
def check : Cert → ℚ → ℚ → ℚ → ℚ → Bool
  | .empty,      t0, t1, d0, _  => decide (d0 > t1 ∨ d0 ≥ 1 - t0)
  | .leaf e0,    t0, t1, d0, d1 => decide (leafBound t0 t1 d0 d1 e0 ≤ β)
  | .splitT l r, t0, t1, d0, d1 => check l t0 ((t0+t1)/2) d0 d1 && check r ((t0+t1)/2) t1 d0 d1
  | .splitD l r, t0, t1, d0, d1 => check l t0 t1 d0 ((d0+d1)/2) && check r t0 t1 ((d0+d1)/2) d1
-- theorem sound … ; def data : Cert := … (generated) ; example : check data 0 1 0 (1/2) = true := by decide +kernel
end OreClique.Cert
```
