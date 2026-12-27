import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk103 : List (Fin 1291) := [1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039]
theorem keyChunk103_pass : keyChunk103.all keyCheck=true := by decide
#print axioms keyChunk103_pass
end Stencil90
