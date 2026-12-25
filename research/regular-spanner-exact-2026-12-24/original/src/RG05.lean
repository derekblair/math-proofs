import HubRangeJoin
import R490
import R493
import R496
import R499
import R501
import R503
import R505
import R507
import R509
import R511
import R513
import R515
import R517
import R519
import R521
import R523
import R525
import R527
import R529
import R531
namespace HubEndpointCheck
theorem rowsGroup05 : rows 490 532=true := (rows_join (l:=490) (m:=512) (h:=532) (by decide) (by decide) (rows_join (l:=490) (m:=502) (h:=512) (by decide) (by decide) (rows_join (l:=490) (m:=495) (h:=502) (by decide) (by decide) (rows_join (l:=490) (m:=492) (h:=495) (by decide) (by decide) checkedR490 checkedR493) (rows_join (l:=496) (m:=498) (h:=502) (by decide) (by decide) checkedR496 (rows_join (l:=499) (m:=500) (h:=502) (by decide) (by decide) checkedR499 checkedR501))) (rows_join (l:=503) (m:=506) (h:=512) (by decide) (by decide) (rows_join (l:=503) (m:=504) (h:=506) (by decide) (by decide) checkedR503 checkedR505) (rows_join (l:=507) (m:=508) (h:=512) (by decide) (by decide) checkedR507 (rows_join (l:=509) (m:=510) (h:=512) (by decide) (by decide) checkedR509 checkedR511)))) (rows_join (l:=513) (m:=522) (h:=532) (by decide) (by decide) (rows_join (l:=513) (m:=516) (h:=522) (by decide) (by decide) (rows_join (l:=513) (m:=514) (h:=516) (by decide) (by decide) checkedR513 checkedR515) (rows_join (l:=517) (m:=518) (h:=522) (by decide) (by decide) checkedR517 (rows_join (l:=519) (m:=520) (h:=522) (by decide) (by decide) checkedR519 checkedR521))) (rows_join (l:=523) (m:=526) (h:=532) (by decide) (by decide) (rows_join (l:=523) (m:=524) (h:=526) (by decide) (by decide) checkedR523 checkedR525) (rows_join (l:=527) (m:=528) (h:=532) (by decide) (by decide) checkedR527 (rows_join (l:=529) (m:=530) (h:=532) (by decide) (by decide) checkedR529 checkedR531)))))
#print axioms rowsGroup05
end HubEndpointCheck
