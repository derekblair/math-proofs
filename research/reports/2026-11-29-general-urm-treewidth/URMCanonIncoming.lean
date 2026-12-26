import URMCanonRaw

namespace URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
open URMChoice
variable {R : Type} [CommRing R] {b : ℕ}

theorem bind_labels {xs : Rows (State b) R} (h : Sound xs)
    {f g : State b → Rows (State b) R}
    (step : ∀ u, Good u → mapKeys labelOf (f u) = g u) :
    mapKeys labelOf (bindRows xs f) = bindRows xs g := by
  have shift (x : Value R) (ys : Rows (State b) R) :
      mapKeys labelOf (URMChoice.extend x ys) = URMChoice.extend x (mapKeys labelOf ys) := by
    simp only [mapKeys,URMChoice.extend,List.map_map,Function.comp_def]
  have app (ys zs : Rows (State b) R) :
      mapKeys labelOf (ys ++ zs) = mapKeys labelOf ys ++ mapKeys labelOf zs := by
    simp only [mapKeys,List.map_append]
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    have head := step p.1 (h p (by simp))
    have tail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change mapKeys labelOf (URMChoice.extend p.2 (f p.1) ++ bindRows ps f) =
      URMChoice.extend p.2 (g p.1) ++ bindRows ps g
    rw [app,shift,head,tail]

theorem incoming_labels (X : R) (t : Tree b) :
    mapKeys labelOf (rawRows X t) = incoming (compile X t) := by
  cases t with
  | empty => rfl
  | add x t =>
    rw [rawRows,compile,incoming]
    exact bind_labels (table_good X t) (intro_labels x)
  | drop x t =>
    rw [rawRows,compile,incoming]
    exact bind_labels (table_good X t) (fun u _ => forget_labels x u)
  | edge x y req allow w t =>
    rw [rawRows,compile,incoming]
    exact bind_labels (table_good X t) (fun u _ => edge_labels X x y req allow w u)
  | join l r =>
    rw [rawRows,compile,incoming]
    apply bind_labels (table_good X l)
    intro u _
    apply bind_labels (table_good X r)
    exact fun v _ => join_labels u v

theorem incoming_bits (X : R) (t : Tree b) :
    (rawRows X t).map (fun p => (render (payload p.1)).value) =
      (incoming (compile X t)).map (fun p => encodeKey p.1) := by
  rw [← incoming_labels]
  simp only [mapKeys,List.map_map,Function.comp_def,render_spec]

theorem incoming_gates (X : R) (t : Tree b) :
    ((rawRows X t).map (fun p => (render (payload p.1)).gates)).sum =
      charge (incoming (compile X t)) costOf := by
  rw [← incoming_labels]
  simp only [charge,mapKeys,List.map_map,Function.comp_def,render_spec]

end URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.bind_labels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.incoming_labels
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.incoming_bits
#print axioms URMForestLift.Reduction.Summary.Bits.Program.Radix.Circuit.Static.KeyBits.Canon.incoming_gates
