import HubRangeJoin
import R533
import R535
import R537
import R539
import R541
import R543
import R545
import R547
import R549
import R551
import R553
import R555
import R557
import R559
import R561
import R563
import R565
import R567
import R569
import R571
namespace HubEndpointCheck
theorem rowsGroup06 : rows 533 572=true := (rows_join (l:=533) (m:=552) (h:=572) (by decide) (by decide) (rows_join (l:=533) (m:=542) (h:=552) (by decide) (by decide) (rows_join (l:=533) (m:=536) (h:=542) (by decide) (by decide) (rows_join (l:=533) (m:=534) (h:=536) (by decide) (by decide) checkedR533 checkedR535) (rows_join (l:=537) (m:=538) (h:=542) (by decide) (by decide) checkedR537 (rows_join (l:=539) (m:=540) (h:=542) (by decide) (by decide) checkedR539 checkedR541))) (rows_join (l:=543) (m:=546) (h:=552) (by decide) (by decide) (rows_join (l:=543) (m:=544) (h:=546) (by decide) (by decide) checkedR543 checkedR545) (rows_join (l:=547) (m:=548) (h:=552) (by decide) (by decide) checkedR547 (rows_join (l:=549) (m:=550) (h:=552) (by decide) (by decide) checkedR549 checkedR551)))) (rows_join (l:=553) (m:=562) (h:=572) (by decide) (by decide) (rows_join (l:=553) (m:=556) (h:=562) (by decide) (by decide) (rows_join (l:=553) (m:=554) (h:=556) (by decide) (by decide) checkedR553 checkedR555) (rows_join (l:=557) (m:=558) (h:=562) (by decide) (by decide) checkedR557 (rows_join (l:=559) (m:=560) (h:=562) (by decide) (by decide) checkedR559 checkedR561))) (rows_join (l:=563) (m:=566) (h:=572) (by decide) (by decide) (rows_join (l:=563) (m:=564) (h:=566) (by decide) (by decide) checkedR563 checkedR565) (rows_join (l:=567) (m:=568) (h:=572) (by decide) (by decide) checkedR567 (rows_join (l:=569) (m:=570) (h:=572) (by decide) (by decide) checkedR569 checkedR571)))))
#print axioms rowsGroup06
end HubEndpointCheck
