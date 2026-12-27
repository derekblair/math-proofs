from pathlib import Path
def save(n,s):Path(n+'.lean').write_text(s)
h='open scoped BigOperators\nopen Finset StencilPSD\nnamespace Stencil90\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
s=''.join(f'import Matrix90Row{i:02}\n' for i in range(90))+h
for name,ty,pr,params in [
 ('res_all','(i j : Fin 90) : |scale*q i j-(∑ b : Fin 90,U i b*U j b)-(if i=j then delta else 0)|≤c','rowResidual','j'),
 ('sym_all','(i j : Fin 90) : q i j=q j i','rowSym','j'),
 ('diff_all','(i j : Fin 90) (v : Fin 5) : diff (g (i,j)) v=W i v-W j v','rowDiff','j v'),
 ('cover_all','(i j : Fin 90) : (i,j)∈members (g (i,j))','rowCoverage','j')]:
 s+=f'theorem {name} {ty} := by\n  fin_cases i\n'+''.join(f'  · exact {pr}{i:02} {params}\n' for i in range(90))+f'#print axioms {name}\n'
s+='''theorem Q_psd : Q.PosSemidef := by
  exact integer_rounded_gram_psd q U scale delta c (by decide) (by decide) (by decide) sym_all res_all
#print axioms Q_psd
end Stencil90
'''
save('Matrix90Rows',s)
s=''.join(f'import Matrix90Key{i:03}\n' for i in range(130))+'import Matrix90Sparse\n'+h
s+='def allKeys : List (Fin 1291) := '+' ++ '.join(f'keyChunk{i:03}' for i in range(130))+'\n'
s+='theorem allKeys_eq : allKeys = List.finRange 1291 := by decide\n'
s+='theorem allKeys_ok : allKeys.all keyCheck = true := by\n  simp only [allKeys,List.all_append,'+','.join(f'keyChunk{i:03}_pass' for i in range(130))+',Bool.and_self]\n'
s+='''theorem key_all (d : Fin 1291) : keyCheck d=true := by
  have hd : d ∈ allKeys := by rw [allKeys_eq]; exact List.mem_finRange d
  exact List.all_eq_true.mp allKeys_ok d hd
theorem forward_all (d : Fin 1291) (p : Fin 90×Fin 90) (hp : p∈members d) : g p=d :=
  (keyCheck_spec d (key_all d)).1 p hp
theorem nodup_all (d : Fin 1291) : (members d).Nodup := (keyCheck_spec d (key_all d)).2.1
theorem witness_all (d : Fin 1291) : witnessOK d := (keyCheck_spec d (key_all d)).2.2.1
theorem unique_all (d : Fin 1291) : (∀ v,diff d v=0)→d=z :=
  (keyCheck_spec d (key_all d)).2.2.2
#print axioms allKeys_eq
#print axioms allKeys_ok
#print axioms key_all
#print axioms forward_all
#print axioms nodup_all
#print axioms witness_all
#print axioms unique_all
end Stencil90
'''
save('Matrix90Keys',s)
