import MathProofs.CompressedJump.Exact
import MathProofs.CompressedJump.Pool

/-! # Constructing the common-depth comparison table -/
namespace CompressedJump.Scheduler
open Priority Batch

variable {α : Type*}

def meetAt (h : α → Nat) (p : α × α) := max (h p.1) (h p.2)

def compareAt (h : α → Nat) (t : α × α → Bool) (x y : Label α) :=
  if depth h x = depth h y then t (letter x,letter y) else decide (depth h x < depth h y)

variable [PartialOrder α] [DecidableEq α]
    {w : List α} {r : Label α → Nat} {sig : Label α → List Nat} {h L : α → Nat}

def ByIndex (types : List α) (r : Label α → Nat) (w : List α) :=
  ∀ x ∈ number w, ∀ y ∈ number w, (∀ z ∈ number w, x < z ↔ y < z) →
    (r x ≤ r y ↔ types.idxOf (letter x) ≤ types.idxOf (letter y))

theorem compareAt_spec {D : Nat} (fit : Fits L w) (s : Sequential r (number w) sig)
    (o : Offsets (fun a => w.count a) h w) {t : α × α → Bool}
    (ok : ∀ p, meetAt h p < D → t p = reference L h r p)
    {x y : Label α} (hx : x ∈ number w) (hy : y ∈ number w) (lo : depth h x < D) :
    compareAt h t x y = true ↔ r x ≤ r y := by
  unfold compareAt
  split
  · next eq =>
    obtain ⟨a,i,rfl⟩ := all_labels x
    obtain ⟨b,j,rfl⟩ := all_labels y
    change h a + i = h b + j at eq
    change h a + i < D at lo
    have hi := (mem_number _ _ _).mp hx
    have hj := (mem_number _ _ _).mp hy
    change t (a,b) = true ↔ _
    rw [ok _ (by simp only [meetAt];omega),← same_depth s hj hi eq.symm]
    simp only [reference,decide_eq_true_eq,← fit.2,keys]
    exact ⟨fun e => e.2.2,fun e => ⟨by omega,by omega,e⟩⟩
  · next ne =>
    rw [decide_eq_true_eq]
    exact ⟨fun lt => (s.depth_order o.depth hx hy lt).le,fun le =>
      lt_of_not_ge fun ge => (s.depth_order o.depth hy hx (lt_of_le_of_ne ge (Ne.symm ne))).not_ge le⟩

variable [DecidableLT (Label α)] (types : List α)

def row (L h : α → Nat) (p : α × α) (t : α × α → Bool) :=
  let (a,b) := p
  let x := label a (h b - h a)
  let y := label b (h a - h b)
  if h b - h a < L a ∧ h a - h b < L b then
    duel (compareAt h t) (decide (types.idxOf a ≤ types.idxOf b))
      (best (compareAt h t) (pool types L x y)) (best (compareAt h t) (pool types L y x))
  else false

def pairs (types : List α) := types.flatMap fun a => types.map fun b => (a,b)

def bits (L h : α → Nat) :=
  solve (pairs types) (meetAt h) false (row types L h)

theorem bits_eq (all : ∀ a, a ∈ types) (fit : Fits L w)
    (s : Sequential r (number w) sig) (idx : ByIndex types r w)
    (o : Offsets (fun a => w.count a) h w) :
    bits types L h = reference L h r := by
  have full : ∀ p, p ∈ pairs types := by
    rintro ⟨a,b⟩
    exact List.mem_flatMap.mpr ⟨a,all a,List.mem_map.mpr ⟨b,all b,rfl⟩⟩
  refine solve_eq _ full _ _ _ _ ?_
  rintro ⟨a,b⟩ t ok
  simp only [row,reference]
  split
  · next pos =>
    let x := label a (h b - h a)
    let y := label b (h a - h b)
    have hx : x ∈ number w := (mem_number _ _ _).mpr (by rw [fit.2]; exact pos.1)
    have hy : y ∈ number w := (mem_number _ _ _).mpr (by rw [fit.2]; exact pos.2)
    have dx : depth h x = meetAt h (a,b) := by
      change h a + (h b - h a) = max (h a) (h b); omega
    have dy : depth h y = meetAt h (a,b) := by
      change h b + (h a - h b) = max (h a) (h b); omega
    have c := @compareAt_spec α _ _ w r sig h L _ fit s o t ok
    have wx := winner types all fit s hx y (compareAt h t)
      (fun _ _ hu hv => c hu.1 hv.1 ((o.drop x hx _ hu.1 hu.2.1).trans_eq dx))
    have wy := winner types all fit s hy x (compareAt h t)
      (fun _ _ hu hv => c hu.1 hv.1 ((o.drop y hy _ hu.1 hu.2.1).trans_eq dy))
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,pos.1,pos.2,true_and]
    exact duel_spec s hx hy wx wy (fun same => (idx _ hx _ hy same).trans (iff_of_eq decide_eq_true_eq).symm)
      (fun _ _ hu hv => c hu.1 hv.1 ((o.drop x hx _ hu.1 hu.2.1).trans_eq dx))
  · next no =>
    symm
    exact decide_eq_false fun e => no ⟨e.1,e.2.1⟩

end CompressedJump.Scheduler
