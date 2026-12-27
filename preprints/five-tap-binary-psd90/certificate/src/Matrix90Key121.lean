import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk121 : List (Fin 1291) := [1210, 1211, 1212, 1213, 1214, 1215, 1216, 1217, 1218, 1219]
theorem keyChunk121_pass : keyChunk121.all keyCheck=true := by decide
#print axioms keyChunk121_pass
end Stencil90
