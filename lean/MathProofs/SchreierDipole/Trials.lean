import MathProofs.SchreierDipole.Univariate

namespace SchreierDipole.One
open Affine

structure Frame where
  right : Bool
  r : Triple

def go (c : ℕ) (r s : Triple) : Bool :=
  let a := Pack.atom 96
  match c with
  | 0 => r.x.pack.agrees s.x.pack && r.y.pack.agrees s.y.pack && r.z.pack.agrees s.z.pack
  | 1 => (r.x.pack.plus a).agrees s.x.pack && (r.y.pack.shift 8).agrees s.y.pack &&
      ((r.z.pack.shift 8).plus a).agrees s.z.pack
  | _+2 => (r.x.pack.shift 8).agrees s.x.pack && (r.y.pack.plus a).agrees s.y.pack &&
      (r.z.pack.shift 8).agrees s.z.pack

def next (c : ℕ) (r s : Frame) : Bool :=
  (r.right != s.right) && (if r.right then go c s.r r.r else go c r.r s.r)

/-- The last step closes by the universal endpoint theorem. -/
def followsTrace : List ℕ → Frame → List Frame → Bool
  | [_], _, [] => true
  | c::cs, r, s::l => next c r s && followsTrace cs s l
  | _, _, _ => false

def diffs (r : Frame) : List Frame → List Delta
  | [] => []
  | s::l => if r.right == s.right then r.r.sub s.r :: diffs r l else diffs r l

def comparisons : List Frame → List Delta
  | [] => []
  | r::l => diffs r l ++ comparisons l

def checked (t : List Triple) : List Delta → List Witness → Bool
  | [], _ => true
  | _::_, [] => false
  | d::l,w::ws => cover t d w && checked t l ws

universe u
variable {F : Type u} [AddCommGroup F] {p : Plane F} {g : Board.{u}}
  (f : Projection p g)

def read (t : F) (r : Triple) := f.x t = r.x.val g.x.v.f ∧
    f.y t = r.y.val g.y.v.f ∧ f.z t = r.z.val g.z.v.f

def sync (v : Vertex F) (r : Frame) := v.1 = r.right ∧ read f v.2 r.r

theorem go_sound {t : F} {r s : Triple} {c : ℕ} (h : go c r s) :
    read f t r ↔ read f (forward p c t) s := by
  have x := r.x.valid g.x.v.f
  have y := r.y.valid g.y.v.f
  have z := r.z.valid g.z.v.f
  match c with
  | 0 =>
    simp only [go,Bool.and_eq_true] at h
    simp only [forward,read,x.eq (s.x.valid _) h.1.1,y.eq (s.y.valid _) h.1.2,
      z.eq (s.z.valid _) h.2]
  | 1 =>
    simp only [go,Bool.and_eq_true] at h
    have hx := (x.plus (Pack.valid_atom 96)).eq (s.x.valid _) h.1.1
    have hy := (y.shift _ _ g.y.v.step).eq (s.y.valid _) h.1.2
    have hz := ((z.shift _ _ g.z.v.step).plus (Pack.valid_atom 96)).eq (s.z.valid _) h.2
    simp only [forward,read,f.xa,f.ya,f.za,← hx,← hy,← hz,add_left_inj,EmbeddingLike.apply_eq_iff_eq]
  | _+2 =>
    simp only [go,Bool.and_eq_true] at h
    have hx := (x.shift _ _ g.x.v.step).eq (s.x.valid _) h.1.1
    have hy := (y.plus (Pack.valid_atom 96)).eq (s.y.valid _) h.1.2
    have hz := (z.shift _ _ g.z.v.step).eq (s.z.valid _) h.2
    simp only [forward,read,f.xb,f.yb,f.zb,← hx,← hy,← hz,add_left_inj,EmbeddingLike.apply_eq_iff_eq]

theorem synced {cs : List ℕ} {r : Frame} {l : List Frame} {b : Bool} {t : F}
    (h : followsTrace cs r l) (e : sync f (b,t) r) :
    List.Forall₂ (sync f) (trace p b t cs) (r::l) := by
  induction l generalizing r b t cs with
  | nil =>
    match cs with
    | [] | _::_::_ => simp [followsTrace] at h
    | [_] => exact .cons e .nil
  | cons s l ih =>
    cases cs with
    | nil => simp [followsTrace] at h
    | cons c cs =>
      simp only [followsTrace,next,Bool.and_eq_true] at h
      refine .cons e (ih h.2 ?_)
      obtain ⟨hb,hr⟩ := e
      change b = r.right at hb
      change read f t r.r at hr
      rw [← hb] at h
      cases b <;> cases hs : s.right <;> simp [hs] at h
      · exact ⟨hs.symm,(go_sound f h.1).mp hr⟩
      · refine ⟨hs.symm,(go_sound f h.1).mpr ?_⟩
        change read f (forward p c (backward p c t)) r.r
        rw [step_rev]
        exact hr

theorem diff_mem {r s : Frame} {l : List Frame} (m : s ∈ l)
    (e : r.right = s.right) : r.r.sub s.r ∈ diffs r l := by
  induction l with
  | nil => contradiction
  | cons q l ih =>
    rcases List.mem_cons.mp m with rfl|m
    · simp [diffs,e]
    · rw [diffs]
      split
      · exact List.mem_cons_of_mem _ (ih m)
      · exact ih m

theorem collision {v : Vertex F} {r s : Frame} (hr : sync f v r) (hs : sync f v s) :
    (r.r.sub s.r).vanish g := by
  have eq (a : Axis) (p q : Row) (h : p.val a.v.f = q.val a.v.f) :
      Pack.Valid a.v.f (p.pack.plus q.pack.minus) 0 := by
    simpa only [h,add_neg_cancel] using (p.valid a.v.f).plus (q.valid a.v.f).minus
  exact ⟨eq _ _ _ (hr.2.1.symm.trans hs.2.1),eq _ _ _ (hr.2.2.1.symm.trans hs.2.2.1),
    eq _ _ _ (hr.2.2.2.symm.trans hs.2.2.2)⟩

theorem distinct {vs : List (Vertex F)} {l : List Frame} (h : List.Forall₂ (sync f) vs l)
    (sep : ∀ d ∈ comparisons l, ¬d.vanish g) : vs.Nodup := by
  induction h with
  | nil => exact .nil
  | @cons v r vs l h t ih =>
    refine List.nodup_cons.mpr ⟨?_,ih (fun d m => sep d (List.mem_append_right _ m))⟩
    intro mv
    have find {vs l} (hh : List.Forall₂ (sync f) vs l) (m : v ∈ vs) : ∃ s ∈ l, sync f v s := by
      induction hh with
      | nil => contradiction
      | cons a _ ind =>
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,List.mem_cons_self,a⟩
        · obtain ⟨s,ms,b⟩ := ind m
          exact ⟨s,List.mem_cons_of_mem _ ms,b⟩
    obtain ⟨s,m,e⟩ := find t mv
    exact sep _ (List.mem_append_left _ (diff_mem m (h.1.symm.trans e.1))) (collision f h e)

def Trial (t : List Triple) : Prop :=
  ∀ (F : Type u) [AddCommGroup F] (p : Plane F) (g : Board.{u}),
    Projection p g → ¬Dyadic (edge p) → ∃ r ∈ t, r.vanish g

theorem trial {t : List Triple} (w : List ℕ) (hw : w = first ∨ w = second)
    (a : Triple) (l : List Frame) (hints : List Witness)
    (ok : followsTrace w ⟨false,a⟩ l && checked t (comparisons (⟨false,a⟩::l)) hints) :
    Trial.{u} t := by
  intro F _ p g f no
  obtain ⟨hwk,hc⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,x,y,z⟩ := f.joint (a.x.val g.x.v.f) (a.y.val g.y.v.f) (a.z.val g.z.v.f)
  have hs := synced f hwk (b := false) (t := u) ⟨rfl,x,y,z⟩
  by_contra h
  have sep {ll ws} (e : checked t ll ws) : ∀ d ∈ ll, ¬d.vanish g := by
    induction ll generalizing ws with
    | nil => simp
    | cons d ll ih =>
      cases ws with
      | nil => contradiction
      | cons k ws =>
        simp only [checked,Bool.and_eq_true] at e
        exact List.forall_mem_cons.mpr ⟨fun v => h (cover_sound e.1 v),ih e.2⟩
  have hh := walk p false u w
  rw [closed p w hw] at hh
  exact no ⟨5,by decide,_,_,hh,distinct f hs (sep hc),
    by rw [length]; rcases hw with rfl|rfl <;> rfl⟩

end SchreierDipole.One
