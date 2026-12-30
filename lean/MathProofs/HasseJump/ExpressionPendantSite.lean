import MathProofs.HasseJump.ExpressionPendantContext

/-! # Descending to the last link on the four edges

The test is whether a link acts, even redundantly. Immediately
below it the future matrix supplies one boundary edge and leaves
another terminal colour completely unused on this support.
-/

namespace HasseJump.Clique.Search.Pendant.Strip
open Term Finset Exterior

variable {V K : Type} [DecidableEq V] [DecidableEq K] {s : Strip V}
  {t : Term V K} {f : Future K} {a b : K}

structure Site (s : Strip V) (f : Future K) (t : Term V K) (i : Fin 4) (z : V) : Prop where
  fits : Fits s.d s.G f t
  all : ∀ j, s.v j ∈ t.verts
  bare : ∀ x ∈ t.verts, x ∉ s.E
  port : (s.G (s.v i.castSucc) (s.v i.succ) →
      f (t.color (s.v i.castSucc),t.color (s.v i.succ)) = true) ∧
    (s.G (s.v i.succ) (s.v i.castSucc) →
      f (t.color (s.v i.succ),t.color (s.v i.castSucc)) = true)
  old : s.tip z
  off : ∀ y ∈ t.verts, ¬ (f (t.color z,t.color y) = true ∨ f (t.color y,t.color z) = true)
  diff : t.color (s.v i.succ) ≠ t.color z

def pair (t : Term V K) (a b : K) (x y : V) :=
  x ∈ t.verts ∧ y ∈ t.verts ∧
    ((t.color x = a ∧ t.color y = b) ∨ (t.color y = a ∧ t.color x = b))

theorem locate (h : s.Ready f (link a b t))
    (asym : s.d = true → ∀ x y, s.G x y → ¬ s.G y x) :
    s.Ready (add s.d a b f) t ∨ ∃ i z, s.Site (add s.d a b f) t i z := by
  have fit := (fits_link.mp h.fits).1
  have forward (x) (hx : x ∈ t.verts) (y) (hy : y ∈ t.verts)
      (p : t.color x = a) (q : t.color y = b) : s.G x y :=
    (fit.arcs x hx y hy).mpr (.inr (by simp [add,p,q]))
  have sub (x y) (e : pair t a b x y) : touches s.G x y := by
    rcases e with ⟨mx,my,⟨p,q⟩|⟨p,q⟩⟩
    · exact .inl (forward x mx y my p q)
    · exact .inr (forward y my x mx p q)
  have sym (x y) (e : pair t a b x y) : pair t a b y x := ⟨e.2.1,e.1,e.2.2.symm⟩
  have cross (x y z w) (e : pair t a b x y) (u : pair t a b z w) :
      (touches s.G x z ∧ touches s.G y w) ∨ (touches s.G x w ∧ touches s.G y z) := by
    rcases e with ⟨mx,my,⟨p,q⟩|⟨p,q⟩⟩ <;> rcases u with ⟨mz,mw,⟨r,l⟩|⟨r,l⟩⟩
    · exact .inr ⟨.inl (forward x mx w mw p l),.inr (forward z mz y my r q)⟩
    · exact .inl ⟨.inl (forward x mx z mz p l),.inr (forward w mw y my r q)⟩
    · exact .inl ⟨.inr (forward z mz x mx r q),.inl (forward y my w mw p l)⟩
    · exact .inr ⟨.inr (forward w mw x mx r q),.inl (forward y my z mz p l)⟩
  have lift (x) (p : s.tip x) (y) (my : y ∈ t.verts)
      (e : add s.d a b f (t.color x,t.color y) = true ∨
        add s.d a b f (t.color y,t.color x) = true) : ∃ j, pair t a b x (s.v j) ∧ y = s.v j := by
    have off := h.quiet x p y my
    change ¬ (f (t.color x,t.color y) = true ∨ f (t.color y,t.color x) = true) at off
    have mx : x ∈ t.verts := by obtain ⟨k,_,rfl⟩ := p; exact h.all k
    have both : pair t a b x y := by
      refine ⟨mx,my,?_⟩
      simp only [add,Bool.or_eq_true,decide_eq_true_eq] at e
      rcases e with ((⟨u,v⟩|⟨_,u,v⟩)|old)|((⟨u,v⟩|⟨_,u,v⟩)|old)
      · exact .inl ⟨u,v⟩
      · exact .inr ⟨v,u⟩
      · exact (off (.inl old)).elim
      · exact .inr ⟨u,v⟩
      · exact .inl ⟨v,u⟩
      · exact (off (.inr old)).elim
    obtain ⟨j,rfl⟩ := s.near x y (.inl p) (h.bare y my) (sub _ _ both)
    exact ⟨j,both,rfl⟩
  by_cases hit : ∃ i : Fin 4, pair t a b (s.v i.castSucc) (s.v i.succ)
  · right
    obtain ⟨i,z,join,pos,_,free⟩ := Pendant.choose _ _ _ s.path sub sym cross hit
    have tip : s.tip (s.v z) := ⟨z,pos,rfl⟩
    have off (y) (my : y ∈ t.verts)
        (e : add s.d a b f (t.color (s.v z),t.color y) = true ∨
          add s.d a b f (t.color y,t.color (s.v z)) = true) : False := by
      obtain ⟨j,both,_⟩ := lift _ tip y my e
      exact free j both
    have send (x y) (m : pair t a b x y) (e : s.G x y) :
        add s.d a b f (t.color x,t.color y) = true := by
      rcases m with ⟨mx,my,⟨p,q⟩|⟨p,q⟩⟩
      · simp [add,p,q]
      · cases dir : s.d with
        | false => simp [add,p,q]
        | true => exact (asym dir x y e (forward y my x mx p q)).elim
    refine ⟨i,s.v z,fit,h.all,h.bare,⟨send _ _ join,send _ _ (sym _ _ join)⟩,tip,off,?_⟩
    intro eq
    apply off _ join.1
    rw [← eq]
    exact (sub _ _ join).elim (fun e => .inr (send _ _ join e))
      (fun e => .inl (send _ _ (sym _ _ join) e))
  left
  refine ⟨fit,h.all,h.bare,?_⟩
  rintro _ ⟨i,p,rfl⟩ y my e
  obtain ⟨j,both,_⟩ := lift _ ⟨i,p,rfl⟩ y my e
  rcases (s.path i j).mp (sub _ _ both) with step|step
  · let k : Fin 4 := ⟨i.val,by omega⟩
    have eq : k.succ = j := Fin.ext step
    exact hit ⟨k,by rw [eq]; exact both⟩
  · let k : Fin 4 := ⟨j.val,by omega⟩
    have eq : k.succ = i := Fin.ext step
    exact hit ⟨k,by rw [eq]; exact sym _ _ both⟩

end HasseJump.Clique.Search.Pendant.Strip
