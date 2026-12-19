import MathProofs.DyadicRank.PanelWriter

/-! Each internal split uses two consecutive directory cells. The last
holds the two panel roots. Its predecessor points to the child splits.
All descendants and panels remain accessible after either sibling is built. -/
namespace DyadicRank.Arena
open Heap Route
variable {n : ℕ} {h g : Heap n}

def Represents (h : Heap n) : (d : ℕ) → ℕ → Tables n d → Prop
  | 0, p, _ => p = 0
  | d+1, p, t =>
    p ≤ h.top ∧
    Represents h d (h.read (p-1)).1 t.ll ∧ Represents h d (h.read (p-1)).2 t.rr ∧
    Index h (h.read p).1 t.lr ∧ Index h (h.read p).2 t.rl

theorem Represents.le {d p : ℕ} {t : Tables n d} (r : Represents h d p t) : p ≤ h.top := by
  cases d with
  | zero => rw [Represents] at r; rw [r]; exact Nat.zero_le _
  | succ d => exact r.1

theorem Represents.persist (a : Good h) (e : Extends h g) {d p : ℕ} {t : Tables n d}
    (r : Represents h d p t) : Represents g d p t := by
  induction d generalizing p with
  | zero => exact r
  | succ d ih =>
    rw [Represents, e.same p r.le, e.same (p-1) ((Nat.sub_le _ _).trans r.le)]
    exact ⟨r.le.trans e.le,ih r.2.1,ih r.2.2.1,
      r.2.2.2.1.persist a e,r.2.2.2.2.persist a e⟩

def directory (h : Heap n) (l r x y : ℕ) :=
  (h.push (l,r)).push (x,y)

theorem directory_spec (a : Good h) {d l r x y : ℕ} {t u : Tables n d} {b c : Panel n}
    (hl : Represents h d l t) (hr : Represents h d r u) (hx : Index h x b) (hy : Index h y c) :
    let v := directory h l r x y
    Effect h v 2 ∧ Represents v (d+1) v.top ⟨t,u,b,c⟩ := by
  have e := push_effect a (c := (l,r)) ⟨hl.le,hr.le⟩
  have f := push_effect e.good (c := (x,y)) ⟨hx.bound.trans e.le,hy.bound.trans e.le⟩
  have q := e.thenDo f
  refine ⟨q,?_⟩
  simp only [Represents, directory, top_push, Nat.add_sub_cancel]
  have h₁ : ((h.push (l,r)).push (x,y)).read (h.top+1) = (l,r) := by
    rw [f.same _ (by simp),newest]
  have h₂ : ((h.push (l,r)).push (x,y)).read (h.top+1+1) = (x,y) := by
    rw [← top_push h (l,r),newest]
  rw [h₁,h₂]
  exact ⟨le_rfl,hl.persist a q.toExtends,hr.persist a q.toExtends,
    hx.persist a q.toExtends,hy.persist a q.toExtends⟩

def writeTree (N : Input n) : ℕ → List (Fin n) → Heap n → Heap n × ℕ
  | 0, _, h => (h,0)
  | d+1, vs, h =>
    let l := left vs
    let r := right vs
    let a := writeTree N d l h
    let b := writeTree N d r a.1
    let x := writePanel N l r b.1
    let y := writePanel N r l x.1
    let g := directory y.1 a.2 b.2 x.2 y.2
    (g,g.top)

def directoryFee : ℕ → ℕ
  | 0 => 0
  | d+1 => directoryFee d + directoryFee d + 2

theorem directory_fee (d : ℕ) : directoryFee d + 2 = 2*2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [directoryFee,pow_succ]
    omega

def treeFee (n d a m : ℕ) :=
  d * ((a+m)*rowFee n+a*(2*height n+1)) + directoryFee d

theorem tree_written (N : Input n) (d : ℕ) (vs : List (Fin n)) (hn : vs.Nodup)
    (a : Good h) :
    let v := writeTree N d vs h
    Effect h v.1 (treeFee n d vs.length (volume N vs)) ∧
      Represents v.1 d v.2 (route N d vs).1 := by
  induction d generalizing h vs with
  | zero =>
    simp only [writeTree,treeFee,zero_mul,directoryFee,zero_add,Represents]
    exact ⟨Effect.id a,trivial⟩
  | succ d ih =>
    obtain ⟨hl,hr,_⟩ := shores hn
    obtain ⟨e₁,t₁⟩ := ih (left vs) hl a
    obtain ⟨e₂,t₂⟩ := ih (right vs) hr e₁.good
    obtain ⟨e₃,t₃⟩ := panel_written N (left vs) (right vs) hl e₂.good
    obtain ⟨e₄,t₄⟩ := panel_written N (right vs) (left vs) hr e₃.good
    have e₃₄ := e₃.thenDo e₄
    have e₂₄ := e₂.thenDo e₃₄
    have t := directory_spec e₄.good (t₁.persist e₁.good e₂₄.toExtends)
      (t₂.persist e₂.good e₃₄.toExtends) (t₃.persist e₃.good e₄.toExtends) t₄
    refine ⟨((e₁.thenDo e₂₄).thenDo t.1).weaken ?_,t.2⟩
    have he : vs.length = (left vs).length + (right vs).length := by
      rw [← List.length_append,join]
    unfold buildFee treeFee
    rw [directoryFee, volume_split N vs hn, he]
    exact le_of_eq (by ring)

end DyadicRank.Arena
