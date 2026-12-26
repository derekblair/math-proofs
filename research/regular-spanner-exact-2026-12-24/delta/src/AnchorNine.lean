import AnchorNineSplitRoster
import AnchorNineRoster1321
import AnchorNineRoster2221
import AnchorNineRoster1222
open Finset GraphClassRows WindowStructure
namespace ShapeReduction
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9_2311:∀ E : ((anchorRestEdges 9).powersetCard 4), ¬localTwoFactorConditions (anchorA 2 3 1 E.val):= anchor9PartitionAssemble anchor9SplitAll
#print axioms anchor9_2311
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9_1321:∀ E : ((anchorRestEdges 9).powersetCard 5), ¬localTwoFactorConditions (anchorA 1 3 2 E.val):= anchor9GenericPartitionAssemble 1 3 2 5 anchor9SplitAll1321
#print axioms anchor9_1321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9_2221:∀ E : ((anchorRestEdges 9).powersetCard 5), ¬localTwoFactorConditions (anchorA 2 2 2 E.val):= anchor9GenericPartitionAssemble 2 2 2 5 anchor9SplitAll2221
#print axioms anchor9_2221
set_option maxRecDepth 100000 in
set_option maxHeartbeats 600000000 in
theorem anchor9_1222:∀ E : ((anchorRestEdges 9).powersetCard 4), ¬localTwoFactorConditions (anchorA 1 2 2 E.val):= anchor9GenericPartitionAssemble 1 2 2 4 anchor9SplitAll1222
#print axioms anchor9_1222
end ShapeReduction
