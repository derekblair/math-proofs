import MathProofs.PolyspacePoset.SignedChild

/-! Both arities use the first record's projected keys.
The final two terms of a pair repeat exactly one site. -/
namespace PolyspacePoset.Store.Physical.Builder
open Machine Serial
open Volume Division

variable {s : Sample}

def Signed.singleCalls (p : Signed s) (x : ℕ) :=
  p.descend 2 [joint 1 x] [] ++ p.descend (-2) [joint 0 x] []

def Signed.pairCalls (p : Signed s) (x y : ℕ) :=
  let A := joint 0 x
  let B := joint 1 x
  let C := joint 0 y
  let D := joint 1 y
  let gate := joint x y
  p.descend 2 [B,D] [] ++ (p.descend (-2) [A,D] [] ++
    (p.descend 2 [A,C] [] ++ (p.descend (-2) [B,C] [joint 0 gate] ++
      (p.descend (-1) [B,B] [joint 1 gate] ++ p.descend (-1) [C,C] [joint 1 gate]))))

theorem Signed.calls_eq (p : Signed s) (live : p.rest ≠ []) :
    let i := nth (p.rest.map (oneKey s).code) 0
    (if 0 < sideR i then p.pairCalls (sideL i) (sideR i) else p.singleCalls (sideL i)) =
      p.calls := by
  have e (b : TermData (Vertex s)) := p.descend_eq b
  cases g : p.rest with
  | nil => exact False.elim (live g)
  | cons a l =>
    unfold calls children
    rw [g,List.map_cons]
    simp only [List.flatMap_map,show l = p.rest.tail by rw [g]; rfl,← e]
    cases a <;> simp [oneKey,Keying.up,recordOf,nth,(vertexKey s).pos,termsFor,
      singleCalls,pairCalls,siteKey,doorKey]

theorem signed_calls {X : Type} {W : Scope X} {s : X → Sample} {p : ∀ i, Signed (s i)}
    (h : SignedRows W p) (live : ∀ i, (p i).rest ≠ []) :
    PrintsAt W (fun i => (p i).calls) := by
  have x := h.rest.head.left
  have y := h.rest.head.right
  have A := Span.singleton ((Makes.zero W).joint x)
  have B := Span.singleton ((Makes.const W 1).joint x)
  have C := Span.singleton ((Makes.zero W).joint y)
  have D := Span.singleton ((Makes.const W 1).joint y)
  have T := Span.singleton ((Makes.const W 1).joint (x.joint y))
  have F := Span.singleton ((Makes.zero W).joint (x.joint y))
  have E := empty_keys W
  have k : IsFactor 2 := .inl rfl
  have l : IsFactor (-2) := .inr (.inl rfl)
  have q : IsFactor (-1) := .inr (.inr rfl)
  have a := (h.descend k B E).cat (h.descend l A E)
  have b := (h.descend k (B.append D) E).cat ((h.descend l (A.append D) E).cat
    ((h.descend k (A.append C) E).cat ((h.descend l (B.append C) F).cat
      ((h.descend q (B.append B) T).cat (h.descend q (C.append C) T)))))
  exact (y.printIf b a).eq (fun i => (p i).calls_eq (live i))

end PolyspacePoset.Store.Physical.Builder
