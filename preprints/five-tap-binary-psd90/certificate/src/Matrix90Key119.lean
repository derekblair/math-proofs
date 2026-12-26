import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk119 : List (Fin 1291) := [1190, 1191, 1192, 1193, 1194, 1195, 1196, 1197, 1198, 1199]
theorem keyChunk119_pass : keyChunk119.all keyCheck=true := by decide
#print axioms keyChunk119_pass
end Stencil90
