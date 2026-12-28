import MathProofs.HasseJump.WeightedLineInput
import MathProofs.HasseJump.PacketObstruction
import MathProofs.HasseJump.SlotExpressionTime

/-! # The full signed packet cannot be emitted in FPT time on the tree machine

The hypothesis on the writer concerns only its output length on the
named link-free tapes. No particular ordering of the directory is needed.
-/

namespace HasseJump.Clique.Verifier.Weighted.Lines
open HasseTreedepth Param
open Sparse.Circuit (Packet)
open Slots.Syntax.Compiler (byPalette)

noncomputable def packet (k m : ℕ) : Packet :=
  Ties.prepare (vertices k m) (List.finRange (k+1)) (fun _ => 0) (expression k m)

theorem directory_length (k m : ℕ) : (m+1)^((k+1)*2) ≤ (packet k m).2.2.length := by
  have h := Ties.directory_lower (xs := vertices k m) all_vertices (List.finRange (k+1))
    (0 : Fin (k+1))
  rw [Fintype.card_fin,Fintype.card_fin] at h
  exact h

def Full (writer : Input → Packet) : Prop :=
  ∀ k m, (packet k m).2.2.length ≤ (writer (request k m)).2.2.length

theorem Full.time {writer : Input → Packet} (full : Full writer) :
    ¬ ∃ (τ : Input → ℕ) (h : ℕ → ℕ) (e : ℕ), treeModel.Runs writer τ ∧
      ∀ k m, τ (request k m) ≤ h k * (m+1)^e :=
  PacketDepth.obstruction (x := request) (f := writer) (g := fun k => 6*(k+12)^2)
    (d := 2) request_size (fun k m => (directory_length k m).trans (full k m))

theorem Full.no_fpt {writer : Input → Packet} (full : Full writer) :
    ¬ FPTComputable treeModel (byPalette fun a : Input => a.1.1) writer :=
  PacketDepth.no_fpt (P := byPalette fun a : Input => a.1.1) (x := request)
    (write := writer) (r := fun k => k+1)
    (g := fun k => 6*(k+12)^2) (s := fun k => 6*(k+12)^2) (d := 2) (b := 2)
    request_size (fun k m => (directory_length k m).trans (full k m))
    (fun _ _ => le_rfl) request_size

theorem exact_writer {writer : Input → Packet} (eq : ∀ k m, writer (request k m) = packet k m) :
    ¬ FPTComputable treeModel (byPalette fun a : Input => a.1.1) writer := by
  apply Full.no_fpt
  intro k m
  rw [eq]

end HasseJump.Clique.Verifier.Weighted.Lines
