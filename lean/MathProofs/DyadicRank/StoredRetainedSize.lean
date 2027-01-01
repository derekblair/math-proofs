import MathProofs.DyadicRank.StoredRetainedPlan

/-! Distinguish initial and updated register names from the six-word
body. The requested output uses one further table read. -/
noncomputable section
namespace DyadicRank.StoredRetained.Lower
open StoredBit.Stream StoredLift StoredBody
open StoredJet (Program)
open StoredNumber (layout)
variable {n p q b r : ℕ}

def room (p n L : ℕ) := address (width p n)+6*(L+1)

theorem plan_size (q : ℕ) (a : Fin n) (P : Program (n+n) p) :
    let t := build q P
    let c := plan q a P
    cursor (c.body ++ blank c) = room p n P.code.length ∧
      t.body.length = P.code.length+1 ∧ t.tab.size = width p n+(P.k+1) ∧
      t.accesses+1 ≤ width p n+(P.k+1)+3*P.code.length+1 := by
  let e := layout (n+n) p P.k
  let s := startFile q (width p n) e (initialName P.k (width p n) port)
  have hc := (build_match P (fun _ => (0 : ZMod q)) (fun _ => 0) (fun _ _ => rfl)).next
  obtain ⟨hn,hl,ha,ht⟩ := size_spec e P.code s
  have he : Fintype.card (StoredNumber.Reg (n+n) p P.k) = width p n+(P.k+1) := by
    rw [StoredNumber.card,width,Nat.add_comm 2 p,two_mul]
  have hs : s.tab.size = width p n+(P.k+1) := (Array.size_ofFn ..).trans he
  have hx : s.accesses = width p n+(P.k+1) := he
  rw [hx] at ha
  refine ⟨hc.trans (hn.trans ?_),hl.trans (Nat.add_comm _ _),ht.trans hs,Nat.succ_le_succ ha⟩
  change address (width p n)+6+6*P.code.length = _
  unfold room
  ring

theorem room_mono {L K : ℕ} (h : L ≤ K) : room p n L ≤ room p n K :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _

end DyadicRank.StoredRetained.Lower
