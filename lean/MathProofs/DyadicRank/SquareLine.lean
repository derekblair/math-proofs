import MathProofs.DyadicRank.CropRam

/-! Straight-line allocation inside an inverse frame. A line appends
its squares starting at z, ending with its result. All nested calls
reuse scratch starting at w. The reader passed to the continuation
closes over addresses, never over the array returned by a call. -/
noncomputable section
namespace DyadicRank.Shared.Ram
open SevenProduct BufferStack

structure Line (I : Type) (d : ℕ) where
  offset : ℕ
  plan : Plan
  run : (Mem → I) → ℕ → ℕ → Mem → Mem × ℕ

namespace Line
variable {I J : Type} {d e : ℕ}

def words (p : Line I d) := p.offset + d^2

def Stable (z : ℕ) (A : Mem → I) : Prop :=
  ∀ ⦃a b : Mem⦄ ⦃h : ℕ⦄, Change z h a b → A b = A a

def Sound (p : Line I d) (f : I → Sq ℕ d × ℕ) : Prop :=
  ∀ (A : Mem → I) (z w : ℕ) (a : Mem), Stable z A → z+p.words ≤ w →
    w+peak p.plan ≤ a.size →
    let b := p.run A z w a
    Change z (w+peak p.plan) a b.1 ∧ (load d (z+p.offset) b.1,b.2) = f (A a)

theorem Sound.agree {p : Line I d} {f k : I → Sq ℕ d × ℕ}
    (hp : p.Sound f) (he : ∀ i, f i = k i) : p.Sound k := by
  rw [← funext he]
  exact hp

def pre (p : Line I d) (g : J → I) : Line J d :=
  ⟨p.offset,p.plan,fun A => p.run (fun a => g (A a))⟩

theorem Sound.pre {p : Line I d} {f : I → Sq ℕ d × ℕ}
    (hp : p.Sound f) (g : J → I) : (p.pre g).Sound (fun i => f (g i)) := by
  intro A z w a ha
  exact hp (fun b => g (A b)) z w a (by intro u v h t; exact congrArg g (ha t))

/-- Feed the saved square and older inputs to the following line.
Only the two calls to run do work. The plan records nested frames. -/
def link (p : Line I d) (g : I → Sq ℕ d → J) (q : Line J e) : Line I e where
  offset := p.words + q.offset
  plan := .seq p.plan q.plan
  run A z w a :=
    let u := p.run A z w a
    let R := fun b => g (A b) (load d (z+p.offset) b)
    let v := q.run R (z+p.words) w u.1
    (v.1,u.2+v.2)

def feed (f : I → Sq ℕ d × ℕ) (g : I → Sq ℕ d → J) (k : J → Sq ℕ e × ℕ)
    (i : I) : Sq ℕ e × ℕ :=
  let u := f i
  let v := k (g i u.1)
  (v.1,u.2+v.2)

theorem Sound.link {p : Line I d} {q : Line J e}
    {f : I → Sq ℕ d × ℕ} {k : J → Sq ℕ e × ℕ}
    (hp : p.Sound f) (g : I → Sq ℕ d → J) (hq : q.Sound k) :
    (p.link g q).Sound (feed f g k) := by
  intro A z w a ha hw hs
  let u := p.run A z w a
  let R := fun b => g (A b) (load d (z+p.offset) b)
  have hwords : (p.link g q).words = p.words + q.words :=
    Nat.add_assoc p.words q.offset (e^2)
  rw [hwords,← Nat.add_assoc z p.words q.words] at hw
  have hz : z ≤ z+p.words := Nat.le_add_right _ _
  have ep : w+peak p.plan ≤ w+peak (p.link g q).plan :=
    Nat.add_le_add_left (le_max_left _ (peak q.plan)) _
  have eq : w+peak q.plan ≤ w+peak (p.link g q).plan :=
    Nat.add_le_add_left (le_max_right (peak p.plan) _) _
  obtain ⟨eu,ru⟩ := hp A z w a ha (by omega) (ep.trans hs)
  have hr : Stable (z+p.words) R := by
    intro b c h t
    exact congrArg₂ g (ha (t.widen hz le_rfl))
      (load_eq t (Or.inl (add_assoc z p.offset (d^2)).le))
  obtain ⟨ev,rv⟩ := hq R (z+p.words) w u.1 hr hw (by rw [eu.size]; exact eq.trans hs)
  have hread : R u.1 = g (A a) (f (A a)).1 :=
    congrArg₂ g (ha eu) (congrArg Prod.fst ru)
  refine ⟨(eu.widen le_rfl ep).trans (ev.widen hz eq),?_⟩
  rw [hread] at rv
  have addr := congrArg (fun x => load e x (q.run R (z+p.words) w u.1).1)
    (Nat.add_assoc z p.words q.offset).symm
  exact Prod.ext (addr.trans (congrArg Prod.fst rv))
    (congrArg₂ Nat.add (congrArg Prod.snd ru) (congrArg Prod.snd rv))

/-- Pointwise arithmetic emits one full square into the next slot. -/
def point (f : I → Sq ℕ d) (fee : ℕ) : Line I d :=
  ⟨0,.empty,fun A z _ a => (store z (fun b => f (A b)) a,fee)⟩

theorem point_sound (f : I → Sq ℕ d) (fee : ℕ) :
    (point f fee).Sound (fun i => (f i,fee)) := by
  intro A z w a ha hw hs
  have h : z+d^2 ≤ w := by simpa only [point,words,zero_add] using hw
  have ht := h.trans (Nat.le_add_right w (peak (point f fee).plan))
  obtain ⟨e,r⟩ := store_spec (z := z) (fun b => f (A b)) (f (A a))
    (ht.trans hs) (fun _ t => congrArg f (ha t))
  exact ⟨e.widen le_rfl ht,Prod.ext r rfl⟩

/-- The nested job writes the next slot before returning to the line. -/
def call (plan : Plan) (K : (Mem → I) → ℕ → ℕ → Mem → Mem × ℕ) : Line I d :=
  ⟨0,plan,K⟩

def Writes (plan : Plan) (K : (Mem → I) → ℕ → ℕ → Mem → Mem × ℕ)
    (f : I → Sq ℕ d × ℕ) : Prop :=
  ∀ (A : Mem → I) (out z : ℕ) (a : Mem), Stable z A →
    out+d^2 ≤ z → z+peak plan ≤ a.size →
    let b := K A out z a
    Produces out z (z+peak plan) a b.1 (f (A a)).1 ∧ b.2 = (f (A a)).2

theorem call_sound {plan : Plan} {K : (Mem → I) → ℕ → ℕ → Mem → Mem × ℕ}
    {f : I → Sq ℕ d × ℕ} (hk : Writes plan K f) :
    (call (d := d) plan K).Sound f := by
  intro A z w a ha hw hs
  have ho : z+d^2 ≤ w := by simpa only [call,words,zero_add] using hw
  have hw' : Stable w A := by
    intro b c h t
    exact ha (t.widen ((Nat.le_add_right _ _).trans ho) le_rfl)
  obtain ⟨e,r⟩ := hk A z w a hw' ho hs
  exact ⟨e.changes le_rfl ho le_rfl (Nat.le_add_right _ _),Prod.ext e.2 r⟩

def product (K : Driver) (X Y : I → Sq ℕ d) : Line I d :=
  call (cropPlan d) (fun A => K d (fun a => X (A a)) (fun a => Y (A a)))

theorem product_sound (S B q t : ℕ) (X Y : I → Sq ℕ d) :
    (product (driver S B q t) X Y).Sound (fun i => prepare S B q t d (X i) (Y i)) := by
  unfold product
  refine Sound.agree (f := fun i => (MomentGrid.square S B q (X i) (Y i),cropCost B t d))
    ?_ (fun i => (prepare_eq S B q t d (X i) (Y i)).symm)
  apply call_sound
  intro A out z a ha ho hs
  have hx : Below z (fun b => X (A b)) := by
    intro b c h e
    exact congrArg X (ha e)
  have hy : Below z (fun b => Y (A b)) := by
    intro b c h e
    exact congrArg Y (ha e)
  exact driver_spec S B q t d (fun b => X (A b)) (fun b => Y (A b)) out z a hx hy ho hs

end Line
end DyadicRank.Shared.Ram
