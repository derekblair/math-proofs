import P52.Base

open Finset SimpleGraph

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace P52

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Quadrangle condition rooted at `v` (`G` is `v`-meshed). -/
def QC (G : SimpleGraph V) (v : V) : Prop :=
  ∀ x z y : V, x ≠ z → G.Adj x y → G.Adj z y → G.dist v x = G.dist v z →
    G.dist v y = G.dist v x + 1 → ∃ u, G.Adj u x ∧ G.Adj u z ∧ G.dist v u + 1 = G.dist v x

/-- Every induced `Q3^-` is completed to a `Q3`. -/
def Cube (G : SimpleGraph V) : Prop :=
  ∀ t x1 x2 x3 y12 y13 y23 : V, IsQ G t x1 x2 x3 y12 y13 y23 →
    ∃ u, G.Adj u y12 ∧ G.Adj u y13 ∧ G.Adj u y23

/-- The triple `(v, x, y)` has median `m`. -/
def Med (G : SimpleGraph V) (v x y m : V) : Prop :=
  G.dist v m + G.dist m x = G.dist v x ∧ G.dist x m + G.dist m y = G.dist x y ∧
    G.dist v m + G.dist m y = G.dist v y

section prop
variable {μ : V} (hc : G.Connected) (hμ : Medico G μ)
include hc hμ

lemma QC_mu : QC G μ := fun x z y hne hx hz hl _ => downEx hc hμ hne hl hx hz

lemma wv {w v : V} (h : G.Adj w v) (t : V) :
    G.dist w t + 1 = G.dist v t ∨ G.dist v t + 1 = G.dist w t := by
  have := adjr hc hμ t h
  rw [SimpleGraph.dist_comm (u := t), SimpleGraph.dist_comm (u := t)] at this
  exact this

variable (hcube : Cube G)
include hcube

lemma mixQ {v x z y b c q p : V} {s' : ℕ}
    (hbad : ∀ u, G.Adj u x → G.Adj u z → G.dist v u + 1 ≠ s' + 1)
    (hxy : G.Adj x y) (hzy : G.Adj z y) (hq1 : G.Adj z q) (hb1 : G.Adj b q) (hb2 : G.Adj b y)
    (hc1 : G.Adj c x) (hc2 : G.Adj c b) (hp1 : G.Adj p c) (hp2 : G.Adj p q)
    (hy : G.dist v y = s' + 2) (hp : G.dist v p + 1 = s') (hx : G.dist v x = s' + 1)
    (hc' : G.dist v c = s') (hq : G.dist v q = s') : False := by
  have hQ : IsQ G b y c q x z p := mkQ hc hμ hb2 hc2.symm hb1 hxy.symm hc1 hzy.symm hq1.symm
    hp1.symm hp2.symm
    (fun h => by have := adjr hc hμ v h; omega)
    (fun h => hbad c hc1 h (by omega))
    (fun h => hbad q h hq1.symm (by omega))
  obtain ⟨u, hu1, hu2, hu3⟩ := hcube _ _ _ _ _ _ _ hQ
  exact hbad u hu1 hu2 (by have := adjr hc hμ v hu1; have := adjr hc hμ v hu3; omega)

lemma inwQ {v x z y a t p b : V} {s' : ℕ}
    (hbad : ∀ u, G.Adj u x → G.Adj u z → G.dist v u + 1 ≠ s' + 1)
    (hxy : G.Adj x y) (hzy : G.Adj z y) (hp1 : G.Adj x p) (ha1 : G.Adj a p) (ha2 : G.Adj a y)
    (ht1 : G.Adj t a) (ht2 : G.Adj t z) (hb1 : G.Adj b p) (hb2 : G.Adj b t)
    (hpv : G.dist v p = s') (htv : G.dist v t = s')
    (hy : G.dist v y = s' + 2) (hb : G.dist v b + 1 = s') (hx : G.dist v x = s' + 1) : False := by
  have hQ : IsQ G a p t y b x z := mkQ hc hμ ha1 ht1.symm ha2 hb1.symm hb2.symm hp1.symm
    hxy.symm ht2 hzy.symm
    (fun h => hbad p hp1.symm h (by omega))
    (fun h => hbad t h ht2 (by omega))
    (fun h => by have := adjr hc hμ v h; omega)
  obtain ⟨u, hu1, hu2, hu3⟩ := hcube _ _ _ _ _ _ _ hQ
  exact hbad u hu2 hu3 (by have := adjr hc hμ v hu2; have := adjr hc hμ v hu1; omega)

lemma mixed {w v : V} (hw : QC G w) (hwv : G.Adj w v) : ∀ (s : ℕ) (x z y : V), x ≠ z → G.Adj x y →
    G.Adj z y → G.dist v x = s → G.dist v z = s → G.dist v y = s + 1 → G.dist w x + 1 = s →
    G.dist w z = s + 1 → G.dist w y = s → ∃ u, G.Adj u x ∧ G.Adj u z ∧ G.dist v u + 1 = s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x z y hxz hxy hzy hx hz hy hwx hwz hwy
  by_contra hbad
  push Not at hbad
  have hzv : v ≠ z := by
    intro e; rw [← e, SimpleGraph.dist_self] at hz; omega
  obtain ⟨q, hq1, hq2⟩ := step hc hzv
  have hwq : G.dist w q = s := by
    have := wv hc hμ hwv q; have := adjr hc hμ w hq1; omega
  have hqy : q ≠ y := by intro e; rw [e] at hq2; omega
  obtain ⟨b, hb1, hb2, hb3⟩ := hw q y z hqy hq1.symm hzy.symm (by omega) (by omega)
  have hvb : G.dist v b = s := by
    have := wv hc hμ hwv b; have := adjr hc hμ v hb2; omega
  have hbx : b ≠ x := by
    intro e; rw [e] at hb1; exact hbad q hb1.symm hq1.symm (by omega)
  obtain ⟨c, hc1, hc2, hc3⟩ := hw x b y hbx.symm hxy hb2 (by omega) (by omega)
  have hvc : G.dist v c + 1 = s := by
    have := wv hc hμ hwv c; have := adjr hc hμ v hc1; omega
  have hcq : c ≠ q := by intro e; rw [e] at hc3; omega
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have e1 : G.dist v c = s' := by omega
  have e2 : G.dist v q = s' := by omega
  have e3 : G.dist v b = s' + 1 := by omega
  have e4 : G.dist w c + 1 = s' := by omega
  have e5 : G.dist w q = s' + 1 := by omega
  have e6 : G.dist w b = s' := by omega
  obtain ⟨p, hp1, hp2, hp3⟩ := ih s' (Nat.lt_succ_self s') c q b hcq hc2 hb1.symm e1 e2 e3 e4 e5 e6
  exact mixQ hc hμ hcube hbad hxy hzy hq1 hb1 hb2 hc1 hc2 hp1 hp2 (by omega) (by omega) hx e1 e2

lemma inward {w v : V} (hw : QC G w) (hwv : G.Adj w v) : ∀ (s : ℕ) (x z y : V), x ≠ z → G.Adj x y →
    G.Adj z y → G.dist v x = s → G.dist v z = s → G.dist v y = s + 1 → G.dist w x = s + 1 →
    G.dist w z = s + 1 → G.dist w y = s → ∃ u, G.Adj u x ∧ G.Adj u z ∧ G.dist v u + 1 = s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro x z y hxz hxy hzy hx hz hy hwx hwz hwy
  by_contra hbad
  push Not at hbad
  have hxv : v ≠ x := by
    intro e
    have h0 : s = 0 := by rw [← e, SimpleGraph.dist_self] at hx; omega
    have : G.dist v z = 0 := by omega
    exact hxz (e.symm.trans ((dz hc).mp this))
  obtain ⟨p, hp1, hp2⟩ := step hc hxv
  have hwp : G.dist w p = s := by
    have := wv hc hμ hwv p; have := adjr hc hμ w hp1; omega
  have hpy : p ≠ y := by intro e; rw [e] at hp2; omega
  obtain ⟨a, ha1, ha2, ha3⟩ := hw p y x hpy hp1.symm hxy.symm (by omega) (by omega)
  have hva : G.dist v a = s := by
    have := wv hc hμ hwv a; have := adjr hc hμ v ha2; omega
  have haz : a ≠ z := by intro e; rw [e] at ha3; omega
  obtain ⟨t, ht1, ht2, ht3⟩ := mixed hc hμ hcube hw hwv s a z y haz ha2 hzy hva hz hy
    (by omega) hwz hwy
  have hwt : G.dist w t = s := by
    have := wv hc hμ hwv t; have := adjr hc hμ w ht2; omega
  have hpt : p ≠ t := by
    intro e; exact hbad p hp1.symm (by rw [e]; exact ht2) (by omega)
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have e1 : G.dist v p = s' := by omega
  have e2 : G.dist v t = s' := by omega
  have e3 : G.dist v a = s' + 1 := by omega
  have e4 : G.dist w p = s' + 1 := by omega
  have e5 : G.dist w t = s' + 1 := by omega
  have e6 : G.dist w a = s' := by omega
  obtain ⟨b, hb1, hb2, hb3⟩ := ih s' (Nat.lt_succ_self s') p t a hpt ha1.symm ht1 e1 e2 e3 e4 e5 e6
  exact inwQ hc hμ hcube hbad hxy hzy hp1 ha1 ha2 ht1 ht2 hb1 hb2 e1 e2 (by omega) hb3 hx

lemma prop33 {w v : V} (hw : QC G w) (hwv : G.Adj w v) : QC G v := by
  intro x z y hxz hxy hzy hl hy
  have ex := wv hc hμ hwv x
  have ez := wv hc hμ hwv z
  have ey := wv hc hμ hwv y
  have axy := adjr hc hμ w hxy
  have azy := adjr hc hμ w hzy
  rcases ey with ey | ey
  · -- d w y = s
    rcases ex with ex | ex <;> rcases ez with ez | ez
    · obtain ⟨u, hu1, hu2, hu3⟩ := hw x z y hxz hxy hzy (by omega) (by omega)
      exact ⟨u, hu1, hu2, by have := wv hc hμ hwv u; have := adjr hc hμ v hu1; omega⟩
    · exact mixed hc hμ hcube hw hwv _ x z y hxz hxy hzy rfl hl.symm hy (by omega) (by omega)
        (by omega)
    · exact (mixed hc hμ hcube hw hwv (G.dist v x) z x y hxz.symm hzy hxy hl.symm rfl hy
        (by omega) (by omega) (by omega)).imp fun u h => ⟨h.2.1, h.1, h.2.2⟩
    · exact inward hc hμ hcube hw hwv _ x z y hxz hxy hzy rfl hl.symm hy (by omega) (by omega)
        (by omega)
  · -- d w y = s + 2
    obtain ⟨u, hu1, hu2, hu3⟩ := hw x z y hxz hxy hzy (by omega) (by omega)
    rcases adjr hc hμ v hu1 with e | e
    · exact ⟨u, hu1, hu2, by omega⟩
    · have := wv hc hμ hwv u
      exact inward hc hμ hcube hw hwv _ x z u hxz hu1.symm hu2.symm rfl hl.symm (by omega)
        (by omega) (by omega) (by omega)

lemma QC_all (v : V) : QC G v := by
  have key : ∀ {a b : V} (p : G.Walk a b), QC G a → QC G b := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h q ih => intro ha; exact ih (prop33 hc hμ hcube ha h)
  obtain ⟨p⟩ := hc.preconnected μ v
  exact key p (QC_mu hc hμ)

end prop

end P52
