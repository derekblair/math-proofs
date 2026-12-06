import SharpKLOutwardMidJoin2

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem midCapCert551 : (⟨0,32,184,208,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,184,208,488,800⟩) (m:=624) midCapCert552 midCapCert553

theorem midCapCert547 : (⟨0,32,160,208,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,488,800⟩) (m:=184) midCapCert548 midCapCert551

theorem midCapCert555 : (⟨0,32,160,184,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,160,184,800,1248⟩) (m:=16) midCapCert556 midCapCert557

theorem midCapCert558 : (⟨0,32,184,208,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,184,208,800,1248⟩) (m:=16) midCapCert559 midCapCert560

theorem midCapCert554 : (⟨0,32,160,208,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,800,1248⟩) (m:=184) midCapCert555 midCapCert558

theorem midCapCert546 : (⟨0,32,160,208,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,208,488,1248⟩) (m:=800) midCapCert547 midCapCert554

theorem midCapCert563 : (⟨0,32,208,256,488,624⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,256,488,624⟩) (m:=232) midCapCert564 midCapCert565

theorem midCapCert566 : (⟨0,32,208,256,624,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,256,624,800⟩) (m:=232) midCapCert567 midCapCert568

theorem midCapCert562 : (⟨0,32,208,256,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,488,800⟩) (m:=624) midCapCert563 midCapCert566

theorem midCapCert570 : (⟨0,32,208,232,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,208,232,800,1248⟩) (m:=16) midCapCert571 midCapCert572

theorem midCapCert569 : (⟨0,32,208,256,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,256,800,1248⟩) (m:=232) midCapCert570 midCapCert573

theorem midCapCert561 : (⟨0,32,208,256,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,488,1248⟩) (m:=800) midCapCert562 midCapCert569

theorem midCapCert545 : (⟨0,32,160,256,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,256,488,1248⟩) (m:=208) midCapCert546 midCapCert561

theorem midCapCert513 : (⟨0,32,96,256,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,256,488,1248⟩) (m:=160) midCapCert514 midCapCert545

theorem midCapCert365 : (⟨0,32,96,256,0,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,256,0,1248⟩) (m:=488) midCapCert366 midCapCert513

theorem midCapCert579 : (⟨0,32,96,108,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,96,108,1248,1696⟩) (m:=16) midCapCert580 midCapCert581

theorem midCapCert582 : (⟨0,32,96,108,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,108,1696,2240⟩) (m:=102) midCapCert583 midCapCert584

theorem midCapCert578 : (⟨0,32,96,108,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,108,1248,2240⟩) (m:=1696) midCapCert579 midCapCert582

theorem midCapCert585 : (⟨0,32,108,120,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,108,120,1248,2240⟩) (m:=1696) midCapCert586 midCapCert587

theorem midCapCert577 : (⟨0,32,96,120,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,120,1248,2240⟩) (m:=108) midCapCert578 midCapCert585

theorem midCapCert590 : (⟨0,32,96,108,2240,3136⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,108,2240,3136⟩) (m:=102) midCapCert591 midCapCert592

theorem midCapCert593 : (⟨0,32,96,108,3136,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,108,3136,4096⟩) (m:=102) midCapCert594 midCapCert595

theorem midCapCert589 : (⟨0,32,96,108,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,108,2240,4096⟩) (m:=3136) midCapCert590 midCapCert593

theorem midCapCert597 : (⟨0,32,108,120,2240,3136⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,108,120,2240,3136⟩) (m:=114) midCapCert598 midCapCert599

theorem midCapCert600 : (⟨0,32,108,120,3136,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,108,120,3136,4096⟩) (m:=114) midCapCert601 midCapCert602

theorem midCapCert596 : (⟨0,32,108,120,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,108,120,2240,4096⟩) (m:=3136) midCapCert597 midCapCert600

theorem midCapCert588 : (⟨0,32,96,120,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,120,2240,4096⟩) (m:=108) midCapCert589 midCapCert596

theorem midCapCert576 : (⟨0,32,96,120,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,1248,4096⟩) (m:=2240) midCapCert577 midCapCert588

theorem midCapCert606 : (⟨0,32,120,136,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,136,1248,1696⟩) (m:=128) midCapCert607 midCapCert608

theorem midCapCert609 : (⟨0,32,120,136,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,136,1696,2240⟩) (m:=128) midCapCert610 midCapCert611

theorem midCapCert605 : (⟨0,32,120,136,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,136,1248,2240⟩) (m:=1696) midCapCert606 midCapCert609

theorem midCapCert613 : (⟨0,32,120,128,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,128,2240,4096⟩) (m:=3136) midCapCert614 midCapCert615

theorem midCapCert616 : (⟨0,32,128,136,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,128,136,2240,4096⟩) (m:=3136) midCapCert617 midCapCert618

theorem midCapCert612 : (⟨0,32,120,136,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,136,2240,4096⟩) (m:=128) midCapCert613 midCapCert616

theorem midCapCert604 : (⟨0,32,120,136,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,136,1248,4096⟩) (m:=2240) midCapCert605 midCapCert612

theorem midCapCert621 : (⟨0,32,136,148,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,136,148,1248,2240⟩) (m:=1696) midCapCert622 midCapCert623

theorem midCapCert624 : (⟨0,32,148,160,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,148,160,1248,2240⟩) (m:=1696) midCapCert625 midCapCert626

theorem midCapCert620 : (⟨0,32,136,160,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,136,160,1248,2240⟩) (m:=148) midCapCert621 midCapCert624

theorem midCapCert628 : (⟨0,32,136,148,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,136,148,2240,4096⟩) (m:=3136) midCapCert629 midCapCert630

theorem midCapCert631 : (⟨0,32,148,160,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,148,160,2240,4096⟩) (m:=3136) midCapCert632 midCapCert633

theorem midCapCert627 : (⟨0,32,136,160,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,136,160,2240,4096⟩) (m:=148) midCapCert628 midCapCert631

theorem midCapCert619 : (⟨0,32,136,160,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,136,160,1248,4096⟩) (m:=2240) midCapCert620 midCapCert627

theorem midCapCert603 : (⟨0,32,120,160,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,1248,4096⟩) (m:=136) midCapCert604 midCapCert619

theorem midCapCert575 : (⟨0,32,96,160,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,160,1248,4096⟩) (m:=120) midCapCert576 midCapCert603

theorem midCapCert638 : (⟨0,32,160,184,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,184,1248,1696⟩) (m:=172) midCapCert639 midCapCert640

theorem midCapCert641 : (⟨0,32,160,184,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,184,1696,2240⟩) (m:=172) midCapCert642 midCapCert643

theorem midCapCert637 : (⟨0,32,160,184,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,184,1248,2240⟩) (m:=1696) midCapCert638 midCapCert641

theorem midCapCert645 : (⟨0,32,184,208,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,184,208,1248,1696⟩) (m:=16) midCapCert646 midCapCert647

theorem midCapCert648 : (⟨0,32,184,208,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,184,208,1696,2240⟩) (m:=196) midCapCert649 midCapCert650

theorem midCapCert644 : (⟨0,32,184,208,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,184,208,1248,2240⟩) (m:=1696) midCapCert645 midCapCert648

theorem midCapCert636 : (⟨0,32,160,208,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,1248,2240⟩) (m:=184) midCapCert637 midCapCert644

theorem midCapCert653 : (⟨0,32,160,172,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,172,2240,4096⟩) (m:=3136) midCapCert654 midCapCert655

theorem midCapCert656 : (⟨0,32,172,184,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,172,184,2240,4096⟩) (m:=3136) midCapCert657 midCapCert658

theorem midCapCert652 : (⟨0,32,160,184,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,184,2240,4096⟩) (m:=172) midCapCert653 midCapCert656

theorem midCapCert660 : (⟨0,32,184,196,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,184,196,2240,4096⟩) (m:=3136) midCapCert661 midCapCert662

theorem midCapCert663 : (⟨0,32,196,208,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,196,208,2240,4096⟩) (m:=3136) midCapCert664 midCapCert665

theorem midCapCert659 : (⟨0,32,184,208,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,184,208,2240,4096⟩) (m:=196) midCapCert660 midCapCert663

theorem midCapCert651 : (⟨0,32,160,208,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,2240,4096⟩) (m:=184) midCapCert652 midCapCert659

theorem midCapCert635 : (⟨0,32,160,208,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,208,1248,4096⟩) (m:=2240) midCapCert636 midCapCert651

theorem midCapCert668 : (⟨0,32,208,232,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,232,1248,2240⟩) (m:=1696) midCapCert669 midCapCert670

theorem midCapCert671 : (⟨0,32,232,256,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,232,256,1248,2240⟩) (m:=1696) midCapCert672 midCapCert673

theorem midCapCert667 : (⟨0,32,208,256,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,256,1248,2240⟩) (m:=232) midCapCert668 midCapCert671

theorem midCapCert676 : (⟨0,32,208,232,2240,3136⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,232,2240,3136⟩) (m:=220) midCapCert677 midCapCert678

theorem midCapCert679 : (⟨0,32,208,232,3136,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,232,3136,4096⟩) (m:=220) midCapCert680 midCapCert681

theorem midCapCert675 : (⟨0,32,208,232,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,232,2240,4096⟩) (m:=3136) midCapCert676 midCapCert679

theorem midCapCert683 : (⟨0,32,232,256,2240,3136⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,232,256,2240,3136⟩) (m:=244) midCapCert684 midCapCert685

theorem midCapCert686 : (⟨0,32,232,256,3136,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,232,256,3136,4096⟩) (m:=244) midCapCert687 midCapCert688

theorem midCapCert682 : (⟨0,32,232,256,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,232,256,2240,4096⟩) (m:=3136) midCapCert683 midCapCert686

theorem midCapCert674 : (⟨0,32,208,256,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,256,2240,4096⟩) (m:=232) midCapCert675 midCapCert682

theorem midCapCert666 : (⟨0,32,208,256,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,1248,4096⟩) (m:=2240) midCapCert667 midCapCert674

theorem midCapCert634 : (⟨0,32,160,256,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,256,1248,4096⟩) (m:=208) midCapCert635 midCapCert666

theorem midCapCert574 : (⟨0,32,96,256,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,256,1248,4096⟩) (m:=160) midCapCert575 midCapCert634

theorem midCapCert364 : (⟨0,32,96,256,0,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,256,0,4096⟩) (m:=1248) midCapCert365 midCapCert574

theorem midCapCert0 : (⟨0,32,32,256,0,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,256,0,4096⟩) (m:=96) midCapCert1 midCapCert364

end SharpKL
