import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk120 : List (Fin 1291) := [1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209]
theorem keyChunk120_pass : keyChunk120.all keyCheck=true := by decide
#print axioms keyChunk120_pass
end Stencil90
