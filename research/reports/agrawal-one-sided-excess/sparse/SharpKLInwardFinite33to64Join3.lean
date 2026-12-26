import SharpKLInwardFinite33to64Join2

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem InwardFinite33to64Cert472 : (⟨57,60,10696049115004928,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,60,10696049115004928,576460752303423488,1984,12032⟩) (m:=76561193665298432) InwardFinite33to64Cert473 InwardFinite33to64Cert474

theorem InwardFinite33to64Cert470 : (⟨57,60,60129542144,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,60,60129542144,576460752303423488,1984,12032⟩) (m:=10696049115004928) InwardFinite33to64Cert471 InwardFinite33to64Cert472

theorem InwardFinite33to64Cert468 : (⟨57,60,60129542144,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,60,60129542144,576460752303423488,1152,12032⟩) (m:=1984) InwardFinite33to64Cert469 InwardFinite33to64Cert470

theorem InwardFinite33to64Cert523 : (⟨61,62,243194379878006784,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨61,62,243194379878006784,576460752303423488,2880,7424⟩) (m:=5888) InwardFinite33to64Cert524 InwardFinite33to64Cert525

theorem InwardFinite33to64Cert521 : (⟨61,62,189151184349560832,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,62,189151184349560832,576460752303423488,2880,7424⟩) (m:=243194379878006784) InwardFinite33to64Cert522 InwardFinite33to64Cert523

theorem InwardFinite33to64Cert519 : (⟨61,62,130604389193744384,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,62,130604389193744384,576460752303423488,2880,7424⟩) (m:=189151184349560832) InwardFinite33to64Cert520 InwardFinite33to64Cert521

theorem InwardFinite33to64Cert517 : (⟨61,62,130604389193744384,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨61,62,130604389193744384,576460752303423488,1984,7424⟩) (m:=2880) InwardFinite33to64Cert518 InwardFinite33to64Cert519

theorem InwardFinite33to64Cert530 : (⟨63,64,270215977642229760,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨63,64,270215977642229760,576460752303423488,2880,7424⟩) (m:=5888) InwardFinite33to64Cert531 InwardFinite33to64Cert532

theorem InwardFinite33to64Cert528 : (⟨63,64,130604389193744384,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨63,64,130604389193744384,576460752303423488,2880,7424⟩) (m:=270215977642229760) InwardFinite33to64Cert529 InwardFinite33to64Cert530

theorem InwardFinite33to64Cert526 : (⟨63,64,130604389193744384,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨63,64,130604389193744384,576460752303423488,1984,7424⟩) (m:=2880) InwardFinite33to64Cert527 InwardFinite33to64Cert528

theorem InwardFinite33to64Cert516 : (⟨61,64,130604389193744384,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨61,64,130604389193744384,576460752303423488,1984,7424⟩) (m:=62) InwardFinite33to64Cert517 InwardFinite33to64Cert526

theorem InwardFinite33to64Cert514 : (⟨61,64,29273397577908224,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,64,29273397577908224,576460752303423488,1984,7424⟩) (m:=130604389193744384) InwardFinite33to64Cert515 InwardFinite33to64Cert516

theorem InwardFinite33to64Cert537 : (⟨61,64,414331165718085632,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨61,64,414331165718085632,576460752303423488,7424,12032⟩) (m:=62) InwardFinite33to64Cert538 InwardFinite33to64Cert539

theorem InwardFinite33to64Cert535 : (⟨61,64,270215977642229760,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,64,270215977642229760,576460752303423488,7424,12032⟩) (m:=414331165718085632) InwardFinite33to64Cert536 InwardFinite33to64Cert537

theorem InwardFinite33to64Cert533 : (⟨61,64,29273397577908224,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,64,29273397577908224,576460752303423488,7424,12032⟩) (m:=270215977642229760) InwardFinite33to64Cert534 InwardFinite33to64Cert535

theorem InwardFinite33to64Cert513 : (⟨61,64,29273397577908224,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨61,64,29273397577908224,576460752303423488,1984,12032⟩) (m:=7424) InwardFinite33to64Cert514 InwardFinite33to64Cert533

theorem InwardFinite33to64Cert511 : (⟨61,64,3435973836800,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,64,3435973836800,576460752303423488,1984,12032⟩) (m:=29273397577908224) InwardFinite33to64Cert512 InwardFinite33to64Cert513

theorem InwardFinite33to64Cert509 : (⟨61,64,3435973836800,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨61,64,3435973836800,576460752303423488,1152,12032⟩) (m:=1984) InwardFinite33to64Cert510 InwardFinite33to64Cert511

theorem InwardFinite33to64Cert507 : (⟨61,64,60129542144,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨61,64,60129542144,576460752303423488,1152,12032⟩) (m:=3435973836800) InwardFinite33to64Cert508 InwardFinite33to64Cert509

theorem InwardFinite33to64Cert467 : (⟨57,64,60129542144,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨57,64,60129542144,576460752303423488,1152,12032⟩) (m:=60) InwardFinite33to64Cert468 InwardFinite33to64Cert507

theorem InwardFinite33to64Cert465 : (⟨57,64,285212672,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,285212672,576460752303423488,1152,12032⟩) (m:=60129542144) InwardFinite33to64Cert466 InwardFinite33to64Cert467

theorem InwardFinite33to64Cert463 : (⟨57,64,229376,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,229376,576460752303423488,1152,12032⟩) (m:=285212672) InwardFinite33to64Cert464 InwardFinite33to64Cert465

theorem InwardFinite33to64Cert461 : (⟨57,64,16,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,16,576460752303423488,1152,12032⟩) (m:=229376) InwardFinite33to64Cert462 InwardFinite33to64Cert463

theorem InwardFinite33to64Cert459 : (⟨57,64,16,576460752303423488,528,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,64,16,576460752303423488,528,12032⟩) (m:=1152) InwardFinite33to64Cert460 InwardFinite33to64Cert461

theorem InwardFinite33to64Cert457 : (⟨57,64,16,576460752303423488,200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,64,16,576460752303423488,200,12032⟩) (m:=528) InwardFinite33to64Cert458 InwardFinite33to64Cert459

theorem InwardFinite33to64Cert455 : (⟨57,64,16,576460752303423488,51,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,64,16,576460752303423488,51,12032⟩) (m:=200) InwardFinite33to64Cert456 InwardFinite33to64Cert457

theorem InwardFinite33to64Cert453 : (⟨57,64,16,576460752303423488,0,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,64,16,576460752303423488,0,12032⟩) (m:=51) InwardFinite33to64Cert454 InwardFinite33to64Cert455

theorem InwardFinite33to64Cert369 : (⟨49,64,16,576460752303423488,0,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,64,16,576460752303423488,0,12032⟩) (m:=56) InwardFinite33to64Cert370 InwardFinite33to64Cert453

theorem InwardFinite33to64Cert553 : (⟨49,56,153122387330596864,324259173170675712,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,56,153122387330596864,324259173170675712,12032,22016⟩) (m:=15616) InwardFinite33to64Cert554 InwardFinite33to64Cert555

theorem InwardFinite33to64Cert557 : (⟨49,56,324259173170675712,432345564227567616,12032,15616⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,56,324259173170675712,432345564227567616,12032,15616⟩) (m:=52) InwardFinite33to64Cert558 InwardFinite33to64Cert559

theorem InwardFinite33to64Cert560 : (⟨49,56,324259173170675712,432345564227567616,15616,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,56,324259173170675712,432345564227567616,15616,22016⟩) (m:=52) InwardFinite33to64Cert561 InwardFinite33to64Cert562

theorem InwardFinite33to64Cert556 : (⟨49,56,324259173170675712,432345564227567616,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,56,324259173170675712,432345564227567616,12032,22016⟩) (m:=15616) InwardFinite33to64Cert557 InwardFinite33to64Cert560

theorem InwardFinite33to64Cert552 : (⟨49,56,153122387330596864,432345564227567616,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,153122387330596864,432345564227567616,12032,22016⟩) (m:=324259173170675712) InwardFinite33to64Cert553 InwardFinite33to64Cert556

theorem InwardFinite33to64Cert566 : (⟨49,52,432345564227567616,486388759756013568,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,52,432345564227567616,486388759756013568,12032,22016⟩) (m:=15616) InwardFinite33to64Cert567 InwardFinite33to64Cert568

theorem InwardFinite33to64Cert565 : (⟨49,52,432345564227567616,504403158265495552,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,52,432345564227567616,504403158265495552,12032,22016⟩) (m:=486388759756013568) InwardFinite33to64Cert566 InwardFinite33to64Cert569

theorem InwardFinite33to64Cert564 : (⟨49,52,432345564227567616,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,52,432345564227567616,576460752303423488,12032,22016⟩) (m:=504403158265495552) InwardFinite33to64Cert565 InwardFinite33to64Cert570

theorem InwardFinite33to64Cert572 : (⟨53,56,432345564227567616,540431955284459520,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,56,432345564227567616,540431955284459520,12032,22016⟩) (m:=15616) InwardFinite33to64Cert573 InwardFinite33to64Cert574

theorem InwardFinite33to64Cert571 : (⟨53,56,432345564227567616,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,56,432345564227567616,576460752303423488,12032,22016⟩) (m:=540431955284459520) InwardFinite33to64Cert572 InwardFinite33to64Cert575

theorem InwardFinite33to64Cert563 : (⟨49,56,432345564227567616,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,56,432345564227567616,576460752303423488,12032,22016⟩) (m:=52) InwardFinite33to64Cert564 InwardFinite33to64Cert571

theorem InwardFinite33to64Cert551 : (⟨49,56,153122387330596864,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,153122387330596864,576460752303423488,12032,22016⟩) (m:=432345564227567616) InwardFinite33to64Cert552 InwardFinite33to64Cert563

theorem InwardFinite33to64Cert549 : (⟨49,56,2814749767106560,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,2814749767106560,576460752303423488,12032,22016⟩) (m:=153122387330596864) InwardFinite33to64Cert550 InwardFinite33to64Cert551

theorem InwardFinite33to64Cert547 : (⟨49,56,285212672,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,285212672,576460752303423488,12032,22016⟩) (m:=2814749767106560) InwardFinite33to64Cert548 InwardFinite33to64Cert549

theorem InwardFinite33to64Cert545 : (⟨49,56,229376,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,229376,576460752303423488,12032,22016⟩) (m:=285212672) InwardFinite33to64Cert546 InwardFinite33to64Cert547

theorem InwardFinite33to64Cert543 : (⟨49,56,16,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,16,576460752303423488,12032,22016⟩) (m:=229376) InwardFinite33to64Cert544 InwardFinite33to64Cert545

theorem InwardFinite33to64Cert585 : (⟨57,64,153122387330596864,432345564227567616,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,153122387330596864,432345564227567616,12032,22016⟩) (m:=324259173170675712) InwardFinite33to64Cert586 InwardFinite33to64Cert587

theorem InwardFinite33to64Cert589 : (⟨57,64,432345564227567616,576460752303423488,12032,15616⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨57,64,432345564227567616,576460752303423488,12032,15616⟩) (m:=60) InwardFinite33to64Cert590 InwardFinite33to64Cert591

theorem InwardFinite33to64Cert592 : (⟨57,64,432345564227567616,576460752303423488,15616,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨57,64,432345564227567616,576460752303423488,15616,22016⟩) (m:=60) InwardFinite33to64Cert593 InwardFinite33to64Cert594

theorem InwardFinite33to64Cert588 : (⟨57,64,432345564227567616,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,64,432345564227567616,576460752303423488,12032,22016⟩) (m:=15616) InwardFinite33to64Cert589 InwardFinite33to64Cert592

theorem InwardFinite33to64Cert584 : (⟨57,64,153122387330596864,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,153122387330596864,576460752303423488,12032,22016⟩) (m:=432345564227567616) InwardFinite33to64Cert585 InwardFinite33to64Cert588

theorem InwardFinite33to64Cert582 : (⟨57,64,2814749767106560,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,2814749767106560,576460752303423488,12032,22016⟩) (m:=153122387330596864) InwardFinite33to64Cert583 InwardFinite33to64Cert584

theorem InwardFinite33to64Cert580 : (⟨57,64,285212672,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,285212672,576460752303423488,12032,22016⟩) (m:=2814749767106560) InwardFinite33to64Cert581 InwardFinite33to64Cert582

theorem InwardFinite33to64Cert578 : (⟨57,64,229376,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,229376,576460752303423488,12032,22016⟩) (m:=285212672) InwardFinite33to64Cert579 InwardFinite33to64Cert580

theorem InwardFinite33to64Cert576 : (⟨57,64,16,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,64,16,576460752303423488,12032,22016⟩) (m:=229376) InwardFinite33to64Cert577 InwardFinite33to64Cert578

theorem InwardFinite33to64Cert542 : (⟨49,64,16,576460752303423488,12032,22016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,64,16,576460752303423488,12032,22016⟩) (m:=56) InwardFinite33to64Cert543 InwardFinite33to64Cert576

theorem InwardFinite33to64Cert607 : (⟨49,64,216172782113783808,378302368699121664,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,378302368699121664,22016,39936⟩) (m:=306244774661193728) InwardFinite33to64Cert608 InwardFinite33to64Cert609

theorem InwardFinite33to64Cert610 : (⟨49,64,378302368699121664,468374361246531584,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,64,378302368699121664,468374361246531584,22016,39936⟩) (m:=52) InwardFinite33to64Cert611 InwardFinite33to64Cert612

theorem InwardFinite33to64Cert606 : (⟨49,64,216172782113783808,468374361246531584,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,468374361246531584,22016,39936⟩) (m:=378302368699121664) InwardFinite33to64Cert607 InwardFinite33to64Cert610

theorem InwardFinite33to64Cert615 : (⟨57,64,468374361246531584,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,64,468374361246531584,576460752303423488,22016,39936⟩) (m:=29184) InwardFinite33to64Cert616 InwardFinite33to64Cert617

theorem InwardFinite33to64Cert613 : (⟨49,64,468374361246531584,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,64,468374361246531584,576460752303423488,22016,39936⟩) (m:=56) InwardFinite33to64Cert614 InwardFinite33to64Cert615

theorem InwardFinite33to64Cert605 : (⟨49,64,216172782113783808,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,576460752303423488,22016,39936⟩) (m:=468374361246531584) InwardFinite33to64Cert606 InwardFinite33to64Cert613

theorem InwardFinite33to64Cert603 : (⟨49,64,10696049115004928,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,10696049115004928,576460752303423488,22016,39936⟩) (m:=216172782113783808) InwardFinite33to64Cert604 InwardFinite33to64Cert605

theorem InwardFinite33to64Cert601 : (⟨49,64,60129542144,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,60129542144,576460752303423488,22016,39936⟩) (m:=10696049115004928) InwardFinite33to64Cert602 InwardFinite33to64Cert603

theorem InwardFinite33to64Cert599 : (⟨49,64,285212672,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,285212672,576460752303423488,22016,39936⟩) (m:=60129542144) InwardFinite33to64Cert600 InwardFinite33to64Cert601

theorem InwardFinite33to64Cert597 : (⟨49,64,229376,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,229376,576460752303423488,22016,39936⟩) (m:=285212672) InwardFinite33to64Cert598 InwardFinite33to64Cert599

theorem InwardFinite33to64Cert595 : (⟨49,64,16,576460752303423488,22016,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,16,576460752303423488,22016,39936⟩) (m:=229376) InwardFinite33to64Cert596 InwardFinite33to64Cert597

theorem InwardFinite33to64Cert541 : (⟨49,64,16,576460752303423488,12032,39936⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,64,16,576460752303423488,12032,39936⟩) (m:=22016) InwardFinite33to64Cert542 InwardFinite33to64Cert595

theorem InwardFinite33to64Cert631 : (⟨49,64,216172782113783808,378302368699121664,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,378302368699121664,39936,71680⟩) (m:=306244774661193728) InwardFinite33to64Cert632 InwardFinite33to64Cert633

theorem InwardFinite33to64Cert634 : (⟨49,64,378302368699121664,468374361246531584,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,64,378302368699121664,468374361246531584,39936,71680⟩) (m:=54272) InwardFinite33to64Cert635 InwardFinite33to64Cert636

theorem InwardFinite33to64Cert630 : (⟨49,64,216172782113783808,468374361246531584,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,468374361246531584,39936,71680⟩) (m:=378302368699121664) InwardFinite33to64Cert631 InwardFinite33to64Cert634

theorem InwardFinite33to64Cert639 : (⟨53,64,468374361246531584,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,64,468374361246531584,576460752303423488,39936,71680⟩) (m:=54272) InwardFinite33to64Cert640 InwardFinite33to64Cert641

theorem InwardFinite33to64Cert637 : (⟨49,64,468374361246531584,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,64,468374361246531584,576460752303423488,39936,71680⟩) (m:=52) InwardFinite33to64Cert638 InwardFinite33to64Cert639

theorem InwardFinite33to64Cert629 : (⟨49,64,216172782113783808,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,576460752303423488,39936,71680⟩) (m:=468374361246531584) InwardFinite33to64Cert630 InwardFinite33to64Cert637

theorem InwardFinite33to64Cert627 : (⟨49,64,10696049115004928,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,10696049115004928,576460752303423488,39936,71680⟩) (m:=216172782113783808) InwardFinite33to64Cert628 InwardFinite33to64Cert629

theorem InwardFinite33to64Cert625 : (⟨49,64,60129542144,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,60129542144,576460752303423488,39936,71680⟩) (m:=10696049115004928) InwardFinite33to64Cert626 InwardFinite33to64Cert627

theorem InwardFinite33to64Cert623 : (⟨49,64,285212672,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,285212672,576460752303423488,39936,71680⟩) (m:=60129542144) InwardFinite33to64Cert624 InwardFinite33to64Cert625

theorem InwardFinite33to64Cert621 : (⟨49,64,229376,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,229376,576460752303423488,39936,71680⟩) (m:=285212672) InwardFinite33to64Cert622 InwardFinite33to64Cert623

theorem InwardFinite33to64Cert619 : (⟨49,64,16,576460752303423488,39936,71680⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,16,576460752303423488,39936,71680⟩) (m:=229376) InwardFinite33to64Cert620 InwardFinite33to64Cert621

theorem InwardFinite33to64Cert651 : (⟨49,64,10696049115004928,216172782113783808,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,10696049115004928,216172782113783808,71680,131072⟩) (m:=99079191802150912) InwardFinite33to64Cert652 InwardFinite33to64Cert653

theorem InwardFinite33to64Cert656 : (⟨49,64,216172782113783808,378302368699121664,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,216172782113783808,378302368699121664,71680,131072⟩) (m:=306244774661193728) InwardFinite33to64Cert657 InwardFinite33to64Cert658

theorem InwardFinite33to64Cert659 : (⟨49,64,378302368699121664,468374361246531584,71680,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,64,378302368699121664,468374361246531584,71680,131072⟩) (m:=432345564227567616) InwardFinite33to64Cert660 InwardFinite33to64Cert661

end SharpKL
