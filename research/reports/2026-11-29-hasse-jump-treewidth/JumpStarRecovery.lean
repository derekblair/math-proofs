import JumpStarBatch
import MathProofs.HasseJump.AnchorDecoder
import MathProofs.HasseJump.AnchorPacket

/-! # The costed arithmetic on the actual network

Joint check with PR #194 at 69bc78a14908. Any bijection of the item
names with a range is allowed. Neither the order of a Fintype
enumeration nor a decoder supplied by the caller is required.
-/

namespace JumpStar
open HasseJump HasseJump.AnchorOrder HasseStarForest
open HasseStarForest.CliqueNetwork HasseStarForest.ChineseRemainder HasseStarForest.PartiteClique

section Network
variable {k : ℕ} {G : PartiteGraph k} (net : Network k G) {b : ℕ} (r : net.Item ≃ Fin b)

noncomputable def packetFor := (family net).packet r k (primeBound net) (shift net)

theorem read_one (hU : 1 ≤ net.U) {p : ℕ} [Fact p.Prime] (hp : primeBound net < p) :
    let y := (family net).lifted r p (shift net)
    Arithmetic.decode (Batch.parameters (packetFor net r))
      (p,y.val.1.code.N / 2,Modulator.countTarget y % Arithmetic.modulus p) =
    decoder net p (OracleResidue.extensionCount net.src net.dst net.d net.T p) := by
  obtain ⟨hK,hT,_⟩ := lt_of_primeBound_lt net hp
  have hu := (oracleUnit_spec net hU hK hT).2
  have n : ((family net).lifted r p (shift net)).val.1.code.N / 2 = oracleSize net p := by
    rw [query_size]
    exact Nat.mul_div_cancel_left _ (by decide)
  have prod : (Batch.parameters (packetFor net r)).2.2.prod = ∏ e, net.d e :=
    (family net).packet_product r k (primeBound net) (shift net)
  dsimp only
  rw [n,query_count _ _ _ r (forward_family net)]
  let a := OracleResidue.extensionCount net.src net.dst net.d net.T p
  have eq := Arithmetic.decode_eq (p := p) k (1+2*net.m+k) (oracleSize net p) net.m a
    (Batch.parameters (packetFor net r)).2.2 hu
  rw [prod] at eq
  exact eq

theorem read_join (hk : 0 < k) (hU : 1 ≤ net.U) :
    Arithmetic.join (Arithmetic.rows (Batch.parameters (packetFor net r))
      (Batch.reports (packetFor net r))) = mcliqueCount G := by
  let ps := selected k (primeBound net)
  obtain ⟨hp,inj,lo,_⟩ := selected_spec k (show 0 < primeBound net by unfold primeBound; omega)
  let rs := fun i => @decoder k G net (ps i) ⟨hp i⟩
    (OracleResidue.extensionCount net.src net.dst net.d net.T (ps i))
  have rows : Arithmetic.rows (Batch.parameters (packetFor net r))
      (Batch.reports (packetFor net r)) = (List.finRange k).map fun i => (ps i,rs i) := by
    unfold packetFor
    rw [Arithmetic.rows,(family net).packet_reports r k (primeBound net) (shift net),List.map_map]
    apply congrArg (fun f => (List.finRange k).map f)
    funext i
    letI : Fact (ps i).Prime := ⟨hp i⟩
    exact congrArg (fun a => (ps i,a)) (read_one net r hU (p := ps i) (lo i))
  rw [rows]
  obtain ⟨small,mods⟩ := Arithmetic.join_spec ps rs hp inj
  exact (eq_crtLift ps rs hp inj small mods).trans
    (mcliqueCount_eq_crtLift_of_decoder net hk hU ps hp inj lo)

end Network

theorem solve_packet {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    let net := mkNetwork (ofSimpleGraph H k) hk
    ∀ {b : ℕ} (r : net.Item ≃ Fin b), Batch.solve (packetFor net r) = kcliqueCount H k := by
  let G := ofSimpleGraph H k
  let net := mkNetwork G hk
  dsimp only
  intro b r
  have eq := (read_join net r (by omega) (mkNetwork_U_pos G hk)).trans
    (mcliqueCount_ofSimpleGraph H k)
  exact (congrArg (fun a => a / k.factorial) eq).trans (Nat.mul_div_cancel_left _ (Nat.factorial_pos k))

theorem solve_input {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    {k : ℕ} (hk : 2 ≤ k) :
    Batch.solve (input (mkNetwork (ofSimpleGraph H k) hk)) = kcliqueCount H k :=
  solve_packet H hk (Fintype.equivFin _)

#check solve_packet
#check solve_input
#print axioms packetFor
#print axioms read_one
#print axioms read_join
#print axioms solve_packet
#print axioms solve_input

end JumpStar
