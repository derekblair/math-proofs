import FourRailsWeight

namespace StrongCliqueWeighted
variable {V : Type*}
open scoped BigOperators

theorem four_rails_order_nodup (u v : Fin 4 → V) (L : Fin 4 → List V)
    (hbase : Function.Injective (fun p : Fin 4 × Bool ↦ if p.2 then v p.1 else u p.1))
    (hLN : ∀ i, (L i).Nodup)
    (hLD : ∀ i j, i ≠ j → ∀ x ∈ L i, x ∉ L j)
    (hNA : ∀ i j, u i ∉ L j ∧ v i ∉ L j) :
    ((u 0 :: v 0 :: L 0) ++ (u 1 :: v 1 :: L 1) ++
      (u 2 :: v 2 :: L 2) ++ (u 3 :: v 3 :: L 3)).Nodup := by
  let Q := fun i : Fin 4 ↦ u i :: v i :: L i
  have hqN : ∀ i, (Q i).Nodup := by
    intro i
    have huv : u i ≠ v i := by
      intro he
      have hh : (i,false) = (i,true) := hbase (by simpa using he)
      exact Bool.false_ne_true (congrArg Prod.snd hh)
    simp [Q, List.nodup_cons, huv, (hNA i i).1, (hNA i i).2, hLN i]
  have hqD : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ y ∈ Q j, x ≠ y := by
    intro i j hij x hx y hy he
    subst y
    have hbase' (a b : Bool) :
        (if a then v i else u i) ≠ (if b then v j else u j) :=
      fun h ↦ hij (congrArg Prod.fst (@hbase (i,a) (j,b) h))
    change x ∈ u i :: v i :: L i at hx
    change x ∈ u j :: v j :: L j at hy
    rcases List.mem_cons.mp hx with rfl|hx
    · rcases List.mem_cons.mp hy with hh|hy
      · exact hbase' false false hh
      · rcases List.mem_cons.mp hy with hh|hy
        · exact hbase' false true hh
        · exact (hNA i j).1 hy
    · rcases List.mem_cons.mp hx with rfl|hx
      · rcases List.mem_cons.mp hy with hh|hy
        · exact hbase' true false hh
        · rcases List.mem_cons.mp hy with hh|hy
          · exact hbase' true true hh
          · exact (hNA i j).2 hy
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact (hNA j i).1 hx
        · rcases List.mem_cons.mp hy with rfl|hy
          · exact (hNA j i).2 hx
          · exact hLD i j hij x hx hy
  change (Q 0 ++ Q 1 ++ Q 2 ++ Q 3).Nodup
  simp only [List.append_assoc]
  refine List.nodup_append.mpr ⟨hqN 0,List.nodup_append.mpr ⟨hqN 1,
    List.nodup_append.mpr ⟨hqN 2,hqN 3,hqD 2 3 (by decide)⟩,?_⟩,?_⟩
  · intro x hx y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hqD 1 2 (by decide) x hx y hy
    · exact hqD 1 3 (by decide) x hx y hy
  · intro x hx y hy
    rcases List.mem_append.mp hy with hy|hy
    · exact hqD 0 1 (by decide) x hx y hy
    · rcases List.mem_append.mp hy with hy|hy
      · exact hqD 0 2 (by decide) x hx y hy
      · exact hqD 0 3 (by decide) x hx y hy

end StrongCliqueWeighted
