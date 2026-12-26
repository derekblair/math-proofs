import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk079 : List (Fin 1291) := [790, 791, 792, 793, 794, 795, 796, 797, 798, 799]
theorem keyChunk079_pass : keyChunk079.all keyCheck=true := by decide
#print axioms keyChunk079_pass
end Stencil90
