import WindowShortPath
open Finset Classical
namespace ShapeReduction
theorem shortPath_degree_sum {b m:ℕ} (hm:m<b):
 ∑ x:Fin b,(univ.filter (shortPath m x)).card=2*m:=by
  classical
  simp_rw [shortPath_degree hm]
  rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,mul_one,mul_one]
  let f:Fin m↪Fin b:=⟨fun i=>⟨i.val,by have :=i.isLt; omega⟩,fun i j h=>Fin.ext (congrArg (fun x:Fin b=>x.val) h)⟩
  let g:Fin m↪Fin b:=⟨fun i=>⟨i.val+1,by have :=i.isLt; omega⟩,by intro i j h; apply Fin.ext; have hh:=congrArg Fin.val h; change i.val+1=j.val+1 at hh; omega⟩
  have hf:(univ.filter (fun x:Fin b=>x.val<m))=univ.map f:=by
    ext x
    constructor
    · intro h
      exact mem_map.mpr ⟨⟨x.val,(mem_filter.mp h).2⟩,mem_univ _,Fin.ext rfl⟩
    · intro h
      obtain ⟨y,hy,he⟩:=mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [←he]; exact y.isLt⟩
  have hg:(univ.filter (fun x:Fin b=>0<x.val∧x.val≤m))=univ.map g:=by
    ext x
    constructor
    · intro h
      have hh:=(mem_filter.mp h).2
      exact mem_map.mpr ⟨⟨x.val-1,by omega⟩,mem_univ _,Fin.ext (by change x.val-1+1=x.val; omega)⟩
    · intro h
      obtain ⟨y,hy,he⟩:=mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,by rw [←he]; change 0<y.val+1∧y.val+1≤m; have :=y.isLt; omega⟩
  rw [hf,hg,card_map,card_map,card_univ,Fintype.card_fin]
  simp only [Nat.cast_id]
  omega
#print axioms shortPath_degree_sum
end ShapeReduction
