import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk101 : List (Fin 1291) := [1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019]
theorem keyChunk101_pass : keyChunk101.all keyCheck=true := by decide
#print axioms keyChunk101_pass
end Stencil90
