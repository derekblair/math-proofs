import MathProofs.DyadicRank.StoredWalkRoles

/-! Transport the entire pinned sum. Distinct middle blocks may still
choose the same vertex. No factorial or invertibility is needed. -/
noncomputable section
namespace DyadicRank.StoredWalk
open StoredBit Finset
variable {p n : ℕ}

theorem weight_encode (a : List ℕ) (z : Pattern.Weight p n) (f : Pattern.Label p n) :
    Jet.weight (weights z) (encode (label f) (decode p a)) = ∏ i, z (i, f i) := by
  have hu : (roles (decode p a)).toFinset = univ :=
    eq_univ_of_forall fun r => List.mem_toFinset.mpr (all_roles a r)
  rw [Jet.weight, encode, List.map_map, ← List.prod_toFinset _ (roles_nodup (decode_nodup p a)), hu]
  exact Equiv.prod_comp (unnumber p) (fun i => z (i, f i))

theorem mass_eq (hp : 0 < p) (N : Graph n) (a : List ℕ) (ha : a.length = p)
    (z : Pattern.Weight p n) (j : Pattern.Role p × Fin n) :
    Jet.pinned (weights z) (slot j) (words N (decode p a)) =
      Raw.mass (Pattern.grouped (Pattern.atSite N j) a) z := by
  rw [Jet.pinned, ← List.sum_toFinset _ ((words_once N p a).filter _), Raw.mass]
  symm
  apply Finset.sum_bij (fun f _ => encode (label f) (decode p a))
  · intro f hf
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, site_iff, label_iff hp]
    exact (grouped_iff N a ha j f).mp hf
  · intro f _ g _ he
    have h := encode_inj a he
    funext i
    simpa [label] using congrFun h ((unnumber p).symm i)
  · intro m hm
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hm
    obtain ⟨f,hf,rfl⟩ := (cover hp N a m).mp hm.1
    let g := f ∘ (unnumber p).symm
    have hg : label g = f := by funext i; simp [label, g]
    refine ⟨g, (grouped_iff N a ha j g).mpr ?_, by rw [hg]⟩
    rw [hg]
    exact ⟨hf, (site_iff a f _).mp hm.2⟩
  · exact fun f _ => (weight_encode a z f).symm

end DyadicRank.StoredWalk
