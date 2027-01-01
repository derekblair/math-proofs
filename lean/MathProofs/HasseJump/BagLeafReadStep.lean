import MathProofs.HasseJump.BagLeafRestore

/-! # Reading a pair of small child messages

The child bag determines the original key. Select the compatible pair
before constructing either child. In particular no tree construction
is performed while testing the unsuccessful pairs.
-/

namespace HasseJump.Frontier.Detour.Leaf.Direction
open Finset Guide

variable {n k i d e : ℕ} {G : Fin n → Fin n → Bool} {U A B C : Area n}
  {s t u : Target n} {a b : Receipt n} {H : Reader n} {x y : Row n}
  {T S : Book n (Receipt n)} {L R : Rows n}

def readSide (G : Fin n → Fin n → Bool) (U : Area n) (H : Reader n) (s : Target n)
    (T : Book n (Receipt n)) (x : Row n) :=
  let v := key G U s x.1
  restore H v (T.read v) x.2

theorem readSide_spec (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H)
    (l : T.Records L (Stored G U A k s d)) (m : x ∈ side G U A H.test B L) :
    Sized G U A k s d (U.card+1) x (readSide G U H s T x) ∧ allows G U B x = true := by
  obtain ⟨⟨P,D⟩,h,rfl⟩ := mem_image.mp m
  obtain ⟨hit,pass,edge⟩ := mem_filter.mp h
  obtain ⟨eq,good⟩ := l.2 _ hit
  change (P,D) = key G U s P at eq
  unfold readSide
  simp only [← eq]
  exact ⟨restore_spec sym ok good pass,edge⟩

def partners (B : Area n) (R : Rows n) (x : Row n) :=
  R.filter fun y => x.2 ∩ y.2 ⊆ B

def selectPair (B : Area n) (L R : Rows n) :=
  let a := firstRow (L.filter fun x => (partners B R x).Nonempty)
  (a,firstRow (partners B R a))

theorem selectPair_spec (h : ∃ a ∈ L, ∃ b ∈ R, a.2 ∩ b.2 ⊆ B) :
    let p := selectPair B L R
    p.1 ∈ L ∧ p.2 ∈ R ∧ p.1.2 ∩ p.2.2 ⊆ B := by
  obtain ⟨a,ha,b,hb,ok⟩ := h
  have ne : (L.filter fun x => (partners B R x).Nonempty).Nonempty :=
    ⟨a,mem_filter.mpr ⟨ha,b,mem_filter.mpr ⟨hb,ok⟩⟩⟩
  obtain ⟨m,hit⟩ := mem_filter.mp (firstRow_mem ne)
  exact ⟨m,mem_filter.mp (firstRow_mem hit)⟩

theorem join_sized (sym : ∀ x y, G x y = G y x)
    (lift : ∀ {p q}, Expansion s p → Expansion t q → Expansion u (.fork C i p q))
    (choice : B ∈ offers U A k C i)
    (left : Sized G U A k s d (U.card+1) x a) (right : Sized G U A k t e (U.card+1) y b)
    (ax : allows G U B x = true) (ay : allows G U B y = true) (meet : x.2 ∩ y.2 ⊆ B) :
    Stored G U A k u (d+e+1) (key G U u B)
      ((Receipt.join C i B a b).trim (forced G U B u.boundary)) := by
  rw [offers_eq] at choice
  obtain ⟨⟨ea,fa,da,va,rfl⟩,sa,ca⟩ := left
  obtain ⟨⟨eb,fb,db,vb,rfl⟩,sb,cb⟩ := right
  have h : Receipt.Good G U A k u (B,B ∪ (a.tree.names ∪ b.tree.names))
      (Receipt.join C i B a b) :=
    ⟨lift ea eb,.fork choice fa fb,.fork da db,(valid_fork sym).mpr
      ⟨mem_powerset.mp (mem_filter.mp choice).1,va,vb,ax,ay,meet⟩,rfl⟩
  refine ⟨rfl,h.trim sym,?_,?_⟩
  · simp only [Receipt.trim,Receipt.join,forks_copy,forks]
    omega
  simp only [Receipt.trim,Receipt.join,forks_copy,forks,Nat.add_mul,one_mul]
  omega

def readStep (G : Fin n → Fin n → Bool) (U A : Area n) (k : ℕ) (H : Reader n)
    (C : Area n) (i : ℕ) (s t u : Target n) (T S : Book n (Receipt n)) :
    Book n (Receipt n) :=
  ⟨step G U A k H.test C i u T.keys S.keys,fun v =>
    let p := selectPair v.1 (side G U A H.test v.1 T.keys) (side G U A H.test v.1 S.keys)
    let a := readSide G U H s T p.1
    let b := readSide G U H t S p.2
    (Receipt.join C i v.1 a b).trim v.2⟩

theorem readStep_spec (sym : ∀ x y, G x y = G y x) (ok : Reader.Sound G U k H)
    (l : T.Records L (Stored G U A k s d)) (r : S.Records R (Stored G U A k t e))
    (lift : ∀ {p q}, Expansion s p → Expansion t q → Expansion u (.fork C i p q)) :
    (readStep G U A k H C i s t u T S).Records (step G U A k H.test C i u L R)
      (Stored G U A k u (d+e+1)) := by
  refine ⟨by simp only [readStep,l.1,r.1],?_⟩
  intro v m
  obtain ⟨P,h,rfl⟩ := mem_image.mp m
  obtain ⟨choice,hit⟩ := mem_filter.mp h
  obtain ⟨hx,hy,meet⟩ := selectPair_spec hit
  obtain ⟨left,ax⟩ := readSide_spec sym ok l hx
  obtain ⟨right,ay⟩ := readSide_spec sym ok r hy
  simp only [readStep,l.1,r.1]
  exact join_sized sym lift choice left right ax ay meet

end HasseJump.Frontier.Detour.Leaf.Direction
