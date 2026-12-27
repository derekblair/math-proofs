import Matrix90KeyDefs
namespace Stencil90
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def keyChunk105 : List (Fin 1291) := [1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059]
theorem keyChunk105_pass : keyChunk105.all keyCheck=true := by decide
#print axioms keyChunk105_pass
end Stencil90
