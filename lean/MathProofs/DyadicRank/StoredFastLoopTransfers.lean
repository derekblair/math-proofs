import MathProofs.DyadicRank.StoredFastLoopAccess
import MathProofs.DyadicRank.StoredFastLoopGuard

/-! The extra quotient read occurs exactly between adjacent runs.
The number of probes and the number of saves come from execution. -/
namespace DyadicRank.StoredBit.FastLoop.Pivot.Access

theorem load_length (a p : ℕ) (c : List ℕ) (cs : List (List ℕ)) :
    (load a p c cs).length + (cs.length-1) =
      (1+a) + (2+3*a)*c.length + cs.length := by
  cases cs <;> simp [load,hits_length] <;> omega

theorem trace_length (q : ℕ) (xs : List ℕ) (cs : List (List ℕ)) (m : Array ℕ) (p r : ℕ) :
    let a := xs.length
    let z := drive q xs cs m
    (trace q a cs m p r).length =
      (1+a)*cs.length + (cs.length-1) + (2+3*a)*cs.flatten.length + z.result.tests +
        (4+2*a+4*a*a)*z.result.kept.length := by
  induction cs generalizing m p r with
  | nil => simp [trace,drive]
  | cons c cs ih =>
    have h := load_length xs.length p c cs
    simp only [trace, drive]
    cases hf : (List.range xs.length).find? (fun i => cell (sample q xs.length m c) i != 0) with
    | none =>
      simp only [List.length_append,seek,List.length_map,List.length_range,ih,
        List.length_cons,List.flatten_cons,Nat.mul_succ,Nat.mul_add]
      omega
    | some i =>
      simp only [List.length_append,seek,List.length_map,List.length_range,save_length,ih,
        clear_eq,List.length_cons,List.flatten_cons,Nat.mul_succ,Nat.mul_add]
      omega

def traffic (q : ℕ) (N : Rows) (t : Shore) (xs : List ℕ) :=
  trace q xs.length (columns xs.length (keys N t xs)) (identity xs.length) 0 0

theorem transfers {q : ℕ} [Fact q.Prime] {xs : List ℕ} {N : Rows} (t : Shore)
    (hd : xs.Nodup) (hn : simple N xs) :
    let a := xs.length
    let ks := keys N t xs
    let m := ks.length
    let c := (columns a ks).length
    let z := (batch q N t xs).result
    let moves' := moves (Batch.bits m) 1 m
    (2*a + m + moves' + moves' + (a*a + a + a + a*(a+1)) + a) +
      (traffic q N t xs).length =
      transferCount a m (2*a) m moves' c (m+(c-1)) z.tests z.kept.length ∧
    transferCount a m (2*a) m moves' c (m+(c-1)) z.tests z.kept.length ≤ meter a m := by
  intro a ks m c z moves'
  constructor
  · unfold traffic
    rw [trace_length]
    have hf : (columns a ks).flatten.length = m := by
      rw [columns,(runs_spec ..).1,List.length_mergeSort]
    change _ + ((1+a)*c + (c-1) + (2+3*a)*(columns a ks).flatten.length + z.tests +
      (4+2*a+4*a*a)*z.kept.length) = _
    rw [hf, transferCount]
    ring
  · have hz : z = scan q xs (columns a ks) (identity a) xs := batch_eq hd hn
    obtain ⟨⟨rest,hperm⟩,hp⟩ := scan_spec q xs (columns a ks) (identity a) xs
    have h := hperm.length_eq
    rw [List.length_append] at h
    rw [hz]
    exact transfer_le (le_refl _) (le_refl _) (le_refl _) (columns_le ..)
      (Nat.add_le_add_left (Nat.sub_le _ _) _) hp ((Nat.le_add_right _ rest.length).trans_eq h)

end DyadicRank.StoredBit.FastLoop.Pivot.Access
