import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk026 : List (Fin 1291) := [260, 261, 262, 263, 264, 265, 266, 267, 268, 269]
theorem keyChunk026_pass : keyChunk026.all keyCheck=true := by decide
#print axioms keyChunk026_pass
end Stencil90
