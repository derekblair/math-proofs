from pathlib import Path
for f in sorted(Path('.').glob('Matrix90Row[0-9][0-9].lean')):
 s=f.read_text();i=int(f.stem[-2:]);a=s.index('theorem rowFast');b=s.index('theorem rowResidual')
 replacement=f'def rowCols{i:02} : List (Fin 90) := '+' ++ '.join(str(list(range(k,k+5))) for k in range(0,90,5))+'\n'
 for k in range(18):
  replacement+=f'theorem rowFast{i:02}_{k:02} : ({list(range(k*5,k*5+5))} : List (Fin 90)).all (fun j=>decide (resOK {i} j)) = true := by decide\n'
 replacement+=f'''theorem rowFast{i:02} : (List.finRange 90).all (fun j=>decide (resOK {i} j)) = true := by
  have he : List.finRange 90 = rowCols{i:02} := by decide
  rw [he]
  simp only [rowCols{i:02},List.all_append,'''+','.join(f'rowFast{i:02}_{k:02}' for k in range(18))+',Bool.and_self]\n'
 f.write_text(s[:a]+replacement+s[b:])
