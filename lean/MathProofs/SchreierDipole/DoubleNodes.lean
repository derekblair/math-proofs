import MathProofs.SchreierDipole.DoublePaths

namespace SchreierDipole.Double
open Affine
universe u

def deltas (p : Cell) : List Cell → List Pack
  | [] => []
  | q::l => if p.i == q.i && p.right == q.right then
      p.r.pack.plus q.r.pack.minus :: deltas p l else deltas p l

def pairs : List Cell → List Pack
  | [] => []
  | p::l => deltas p l ++ pairs l

def covers (t : List Poly) : List Pack → List (ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l, (i,j,k)::hs =>
    match t[i]? with
    | none => false
    | some r => compareRows a (r.move j k).pack && covers t l hs

variable {F S : Type u} [AddCommGroup F] {s : Space F}
  {E : Vertex S → Vertex S → Prop} {t : List Poly}

theorem compare_sound {r : Poly} {j k : ℕ} (s : Space F) {a : Pack} {x : F}
    (v : Pack.Valid s.f a x) (h : compareRows a (r.move j k).pack) :
    x = 0 ↔ r.val s = 0 := by
  have m := (r.move j k).valid s
  rw [Poly.val_move] at m
  rcases Bool.or_eq_true_iff.mp h with e|e
  · rw [v.eq m e,map_eq_zero_iff _ (s.shift _ _).injective]
  · rw [v.eq m.minus e,neg_eq_zero,map_eq_zero_iff _ (s.shift _ _).injective]

theorem covers_sound {l : List Pack} {hs : List (ℕ × ℕ × ℕ)} (h : covers t l hs)
    (hn : ∀ r ∈ t, r.val s ≠ 0) : ∀ r ∈ l, ¬Pack.Valid s.f r 0 := by
  induction l generalizing hs with
  | nil => simp
  | cons a l ih =>
    match hs with
    | [] => contradiction
    | (i,j,k)::hs =>
      rw [covers] at h
      split at h
      · contradiction
      · rename_i r he
        simp only [Bool.and_eq_true] at h
        exact List.forall_mem_cons.mpr ⟨fun hv => hn r (List.mem_of_getElem? he)
          ((compare_sound s hv h.1).mp rfl),ih h.2⟩

theorem distinct (d : Diagram s E) {l : List Cell} (bound : ∀ p ∈ l, p.i < 7)
    (h : ∀ a ∈ pairs l, ¬Pack.Valid s.f a 0) : (l.map (read d)).Nodup := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.map_cons,List.nodup_cons]
    rw [List.forall_mem_cons] at bound
    refine ⟨?_,ih bound.2 (fun _ m => h _ (List.mem_append_right _ m))⟩
    intro m
    obtain ⟨q,hq,e⟩ := List.mem_map.mp m
    obtain ⟨hb,he⟩ := Prod.mk.inj e.symm
    obtain ⟨hi,hv⟩ := d.sep bound.1 (bound.2 q hq) he
    have mem {u : List Cell} (hu : q ∈ u) : p.r.pack.plus q.r.pack.minus ∈ deltas p u := by
      induction u with
      | nil => contradiction
      | cons r u ind =>
        rcases List.mem_cons.mp hu with rfl|m
        · simp [deltas,hi,hb]
        · rw [deltas]
          split
          · exact List.mem_cons_of_mem _ (ind m)
          · exact ind m
    apply h _ (List.mem_append_left _ (mem hq))
    simpa only [hv,add_neg_cancel] using (p.r.valid s).plus (q.r.valid s).minus

def Step (e : Poly) (t : List Poly) : Prop :=
  ∀ b : Bad.{u}, e.val b.s = 0 → ¬(∀ r ∈ t, r.val b.s ≠ 0)

def word (b : Bool) (i : ℕ) (l : List Cell) (z e : Poly) (j k : ℕ)
    (t : List Poly) (hs : List (ℕ × ℕ × ℕ)) (n : ℕ) : Bool :=
  let a := (⟨b,i,.zero⟩ : Cell) :: l
  decide (2 ≤ n) && a.length == 2^n && chain ⟨b,i,z⟩ a &&
    compareRows z.pack (e.move j k).pack && covers t (pairs a) hs

theorem byWord {e : Poly} (b : Bool) (i : ℕ) (l : List Cell) (z : Poly) (j k : ℕ)
    (hs : List (ℕ × ℕ × ℕ)) (n : ℕ) (h : word b i l z e j k t hs n) : Step.{u} e t := by
  intro d he hn
  simp only [word,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk,hl⟩,hw⟩,hz⟩,hc⟩ := h
  have closed := (compare_sound d.s (z.valid _) hz).mpr he
  have ok := bounds hw
  have w := walk d.diagram (z := ⟨b,i,z⟩) (ok ⟨b,i,.zero⟩ List.mem_cons_self) hw
  have same : read d.diagram ⟨b,i,z⟩ = read d.diagram ⟨b,i,.zero⟩ := by
    simp [read,closed]
    simp [Poly.val,Poly.row,Poly.zero,Row.val]
  rw [same] at w
  exact d.no ⟨n,hk,_,_,w,distinct d.diagram ok (covers_sound hc hn),by rw [List.length_map];exact hl⟩

def Forces (ctx : List Poly) (alts : List (List Poly)) : Prop :=
  ∀ b : Bad.{u}, Holds b.s ctx → ∃ rs ∈ alts, Holds b.s rs

def Children (ctx : List Poly) (alts : List (List Poly)) (t : List Poly) : Prop :=
  ∀ r ∈ t, Forces.{u} (r::ctx) alts

variable {ctx : List Poly} {alts : List (List Poly)} {r : Poly}

theorem Children.nil : Children.{u} ctx alts [] := by simp [Children]
theorem Children.add (p : Forces.{u} (r::ctx) alts) (ps : Children.{u} ctx alts t) :
    Children.{u} ctx alts (r::t) := List.forall_mem_cons.mpr ⟨p,ps⟩

theorem branch (w : Step.{u} r t) (a : Sum) (h : check ctx r a)
    (kids : Children.{u} ctx alts t) : Forces.{u} ctx alts := by
  intro b hg
  by_contra he
  apply w b (sound hg h)
  exact fun r m h0 => he (kids r m b (List.forall_mem_cons.mpr ⟨h0,hg⟩))

def implies (ctx : List Poly) : List Poly → List Sum → Bool
  | [], _ => true
  | _::_, [] => false
  | r::l, a::t => check ctx r a && implies ctx l t

theorem finish (n : ℕ) (w : List Sum) (h : (alts[n]?.map fun l => implies ctx l w) = some true) :
    Forces.{u} ctx alts := by
  intro b hg
  cases hn : alts[n]? with
  | none => simp [hn] at h
  | some rs =>
    simp only [hn,Option.map_some,Option.some.injEq] at h
    refine ⟨rs,List.mem_of_getElem? hn,?_⟩
    clear hn
    induction rs generalizing w with
    | nil => simp [Holds]
    | cons r l ih =>
      cases w with
      | nil => contradiction
      | cons a w =>
        simp only [implies,Bool.and_eq_true] at h
        exact List.forall_mem_cons.mpr ⟨sound hg h.1,ih w h.2⟩

end SchreierDipole.Double
