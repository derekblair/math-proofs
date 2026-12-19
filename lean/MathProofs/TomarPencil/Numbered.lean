import MathProofs.TomarPencil.FourTypes
import MathProofs.TomarPencil.Placement

/-! Number the nine zeros once for all three packets. The numbering
also records the three groups, including repeated deficit triples. -/
namespace TomarPencil
open Finset Columns Tiles Patterns

namespace Tiles
abbrev Profile := Cell → Mark
def nine : List Cell := [0,1,2,3,4,5,6,7,8]
theorem nine_mem : ∀ z : Cell, z ∈ nine := by decide
theorem nine_nd : nine.Nodup := by decide

def profile (s : TypeCode) : Profile :=
  fun i => ((Test.mk s 0 []).marks[i.val]?).getD base

theorem reading : ∀ s ∈ remaining, nine.map (profile s) = (Test.mk s 0 []).marks ∧
    ∀ z, (profile s z).1 = z.val / 3 := by decide +kernel

def valAt (m : Mark) (p : Fin 3) := if p = 0 then first m else if p = 1 then second m else third m

def orderMap (a b c : Fin 3) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

theorem order_injective : ∀ o ∈ orders, ∀ i j : Fin 3,
    orderMap o.1 o.2.1 o.2.2 i = orderMap o.1 o.2.1 o.2.2 j → i = j := by decide +kernel

theorem sorted_mem (a b c : ℕ) : sorted a b c ∈ shuffles a b c := by
  simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false,sorted,Prod.mk.injEq]
  omega
end Tiles

namespace Board
variable {P L : Type*} [DecidableEq P] [DecidableEq L] {B : Board P L} {s : TypeCode}

structure Numbered (B : Board P L) (u : Tiles.Profile) where
  packet : Fin 3 ≃ Fin 3
  zero : Cell → P
  inj : Function.Injective zero
  range : ∀ z, z ∈ B.Z ↔ ∃ i, zero i = z
  col : ∀ i p, B.deficit (packet p) (zero i) = valAt (u i) p
  cross : ∀ i j, i.val/3 ≠ j.val/3 → B.Cross (zero i) (zero j)
  sep : ∀ i j, i ≠ j → B.Cross (zero i) (zero j) → i.val/3 ≠ j.val/3

theorem Sieved.in_frame (h : B.Sieved) (k : B.HasType s) :
    Nonempty (B.Frame (Test.mk s 0 [])) := by
  obtain ⟨p,hp,U,V,W,e,rfl⟩ := k
  have make (X Y Z) (v : B.parts = {X,Y,Z})
      (t : sorted (B.signature p U) (B.signature p V) (B.signature p W) =
        (B.signature p X,B.signature p Y,B.signature p Z)) :
      Nonempty (B.Frame (Test.mk (sorted (B.signature p U) (B.signature p V) (B.signature p W)) 0 [])) :=
    ⟨⟨h,p.1,p.2.1,p.2.2,hp,X,Y,Z,v,t⟩⟩
  have m := sorted_mem (B.signature p U) (B.signature p V) (B.signature p W)
  simp only [shuffles,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with a|a|a|a|a|a
  all_goals apply make _ _ _ _ a
  all_goals first | exact e | (ext z; rw [e]; simp only [mem_insert,mem_singleton]; tauto)

theorem Sieved.numbered (h : B.Sieved) (a : s ∈ remaining) (k : B.HasType s) :
    Nonempty (B.Numbered (profile s)) := by
  obtain ⟨F⟩ := h.in_frame k
  let e := Equiv.ofBijective (orderMap F.p F.q F.r)
    (Finite.injective_iff_bijective.mp (fun {i j} => order_injective _ F.order i j))
  let l := F.U.toList ++ (F.V.toList ++ F.W.toList)
  have mem (x) : x ∈ l ↔ x ∈ B.Z := by
    rw [h.valid.union_eq F.parts]
    simp only [l,List.mem_append,mem_toList,mem_union,or_assoc]
  have t : (l.map F.mark).Perm (nine.map (profile s)) := by
    rw [(reading _ a).1]
    simpa only [l,List.map_append] using F.readAll.symm
  obtain ⟨v,sub,m⟩ := lift_perm _ t
  have size : v.length = 9 := by simpa [nine] using congrArg List.length m
  let f (i : Cell) := v[i.val]'(by omega)
  have sur (x) : x ∈ B.Z ↔ ∃ i, f i = x := by
    rw [← mem,← sub.mem_iff,List.mem_iff_getElem]
    exact ⟨fun ⟨i,b,u⟩ => ⟨⟨i,by omega⟩,u⟩,fun ⟨i,u⟩ => ⟨i.val,by omega,u⟩⟩
  have b (i) := (sur _).mpr ⟨i,rfl⟩
  have inj : Function.Injective f := by
    have eq : univ.image f = B.Z := by ext x; simp [sur]
    exact fun i j t => (card_image_iff.mp (show (univ.image f).card = univ.card by
      rw [eq,h.valid.zeros]; decide)) (mem_univ i) (mem_univ j) t
  have iden (i : Cell) : F.mark (f i) = profile s i := by
    have u := congrArg (fun w : List Mark => w[i.val]?) m
    have r : nine[i.val]? = some i := (show ∀ j : Cell, nine[j.val]? = some j by decide) i
    simp only [List.getElem?_map,List.getElem?_eq_getElem (show i.val < v.length by omega),r,
      Option.map_some,Option.some.injEq] at u
    exact u
  refine ⟨⟨e,f,inj,sur,?_,?_,?_⟩⟩
  · intro i j
    rw [← iden]
    obtain ⟨d,g,y⟩ := F.digits (b i)
    fin_cases j
    · exact d.symm
    · exact g.symm
    exact y.symm
  · intro i j ne D v w z
    apply ne
    rw [← (reading _ a).2 i,← (reading _ a).2 j,← iden,← iden]
    exact F.constant v w z
  intro i j _ c
  rw [← (reading _ a).2 i,← (reading _ a).2 j,← iden,← iden]
  exact F.indices (b _) (b _) c

end Board
end TomarPencil
