import SharpKLOutwardMidJoin1

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem midCapCert1 : (⟨0,32,32,96,0,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,96,0,4096⟩) (m:=376) midCapCert2 midCapCert171

theorem midCapCert374 : (⟨0,32,96,120,61,148⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,61,148⟩) (m:=118) midCapCert375 midCapCert376

theorem midCapCert372 : (⟨0,32,96,120,48,148⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,48,148⟩) (m:=61) midCapCert373 midCapCert374

theorem midCapCert370 : (⟨0,32,96,120,0,148⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,0,148⟩) (m:=48) midCapCert371 midCapCert372

theorem midCapCert379 : (⟨0,32,96,108,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,96,108,148,196⟩) (m:=16) midCapCert380 midCapCert381

theorem midCapCert382 : (⟨0,32,108,120,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,108,120,148,196⟩) (m:=16) midCapCert383 midCapCert384

theorem midCapCert378 : (⟨0,32,96,120,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,120,148,196⟩) (m:=108) midCapCert379 midCapCert382

theorem midCapCert386 : (⟨0,16,96,120,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,96,120,196,244⟩) (m:=108) midCapCert387 midCapCert388

theorem midCapCert389 : (⟨16,32,96,120,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨16,32,96,120,196,244⟩) (m:=108) midCapCert390 midCapCert391

theorem midCapCert385 : (⟨0,32,96,120,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,96,120,196,244⟩) (m:=16) midCapCert386 midCapCert389

theorem midCapCert377 : (⟨0,32,96,120,148,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,148,244⟩) (m:=196) midCapCert378 midCapCert385

theorem midCapCert369 : (⟨0,32,96,120,0,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,0,244⟩) (m:=148) midCapCert370 midCapCert377

theorem midCapCert393 : (⟨0,32,120,160,0,148⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,0,148⟩) (m:=136) midCapCert394 midCapCert395

theorem midCapCert398 : (⟨0,32,120,136,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,120,136,148,196⟩) (m:=16) midCapCert399 midCapCert400

theorem midCapCert401 : (⟨0,32,136,160,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,136,160,148,196⟩) (m:=16) midCapCert402 midCapCert403

theorem midCapCert397 : (⟨0,32,120,160,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,148,196⟩) (m:=136) midCapCert398 midCapCert401

theorem midCapCert405 : (⟨0,32,120,136,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,120,136,196,244⟩) (m:=16) midCapCert406 midCapCert407

theorem midCapCert409 : (⟨0,16,136,160,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,16,136,160,196,244⟩) (m:=220) midCapCert410 midCapCert411

theorem midCapCert408 : (⟨0,32,136,160,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,136,160,196,244⟩) (m:=16) midCapCert409 midCapCert412

theorem midCapCert404 : (⟨0,32,120,160,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,196,244⟩) (m:=136) midCapCert405 midCapCert408

theorem midCapCert396 : (⟨0,32,120,160,148,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,160,148,244⟩) (m:=196) midCapCert397 midCapCert404

theorem midCapCert392 : (⟨0,32,120,160,0,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,160,0,244⟩) (m:=148) midCapCert393 midCapCert396

theorem midCapCert368 : (⟨0,32,96,160,0,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,160,0,244⟩) (m:=120) midCapCert369 midCapCert392

theorem midCapCert417 : (⟨0,16,96,120,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,96,120,244,296⟩) (m:=108) midCapCert418 midCapCert419

theorem midCapCert416 : (⟨0,32,96,120,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,96,120,244,296⟩) (m:=16) midCapCert417 midCapCert420

theorem midCapCert421 : (⟨0,32,96,120,296,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,96,120,296,360⟩) (m:=16) midCapCert422 midCapCert423

theorem midCapCert415 : (⟨0,32,96,120,244,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,244,360⟩) (m:=296) midCapCert416 midCapCert421

theorem midCapCert424 : (⟨0,32,96,120,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,120,360,488⟩) (m:=108) midCapCert425 midCapCert426

theorem midCapCert414 : (⟨0,32,96,120,244,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,244,488⟩) (m:=360) midCapCert415 midCapCert424

theorem midCapCert430 : (⟨0,32,120,136,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,120,136,244,296⟩) (m:=16) midCapCert431 midCapCert432

theorem midCapCert429 : (⟨0,32,120,136,244,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,136,244,360⟩) (m:=296) midCapCert430 midCapCert433

theorem midCapCert435 : (⟨0,32,136,160,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,136,160,244,296⟩) (m:=16) midCapCert436 midCapCert437

theorem midCapCert438 : (⟨0,32,136,160,296,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,136,160,296,360⟩) (m:=16) midCapCert439 midCapCert440

theorem midCapCert434 : (⟨0,32,136,160,244,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,136,160,244,360⟩) (m:=296) midCapCert435 midCapCert438

theorem midCapCert428 : (⟨0,32,120,160,244,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,244,360⟩) (m:=136) midCapCert429 midCapCert434

theorem midCapCert442 : (⟨0,32,120,136,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,120,136,360,488⟩) (m:=16) midCapCert443 midCapCert444

theorem midCapCert445 : (⟨0,32,136,160,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,136,160,360,488⟩) (m:=16) midCapCert446 midCapCert447

theorem midCapCert441 : (⟨0,32,120,160,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,360,488⟩) (m:=136) midCapCert442 midCapCert445

theorem midCapCert427 : (⟨0,32,120,160,244,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,160,244,488⟩) (m:=360) midCapCert428 midCapCert441

theorem midCapCert413 : (⟨0,32,96,160,244,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,160,244,488⟩) (m:=120) midCapCert414 midCapCert427

theorem midCapCert367 : (⟨0,32,96,160,0,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,160,0,488⟩) (m:=244) midCapCert368 midCapCert413

theorem midCapCert451 : (⟨0,32,160,208,0,148⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,0,148⟩) (m:=184) midCapCert452 midCapCert453

theorem midCapCert456 : (⟨0,32,160,184,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,160,184,148,196⟩) (m:=16) midCapCert457 midCapCert458

theorem midCapCert459 : (⟨0,32,184,208,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,184,208,148,196⟩) (m:=16) midCapCert460 midCapCert461

theorem midCapCert455 : (⟨0,32,160,208,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,148,196⟩) (m:=184) midCapCert456 midCapCert459

theorem midCapCert463 : (⟨0,32,160,184,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,160,184,196,244⟩) (m:=16) midCapCert464 midCapCert465

theorem midCapCert466 : (⟨0,32,184,208,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,184,208,196,244⟩) (m:=16) midCapCert467 midCapCert468

theorem midCapCert462 : (⟨0,32,160,208,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,196,244⟩) (m:=184) midCapCert463 midCapCert466

theorem midCapCert454 : (⟨0,32,160,208,148,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,208,148,244⟩) (m:=196) midCapCert455 midCapCert462

theorem midCapCert450 : (⟨0,32,160,208,0,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,208,0,244⟩) (m:=148) midCapCert451 midCapCert454

theorem midCapCert473 : (⟨0,32,208,232,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,208,232,148,196⟩) (m:=16) midCapCert474 midCapCert475

theorem midCapCert472 : (⟨0,32,208,256,148,196⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,208,256,148,196⟩) (m:=232) midCapCert473 midCapCert476

theorem midCapCert478 : (⟨0,16,208,256,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,208,256,196,244⟩) (m:=232) midCapCert479 midCapCert480

theorem midCapCert477 : (⟨0,32,208,256,196,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,208,256,196,244⟩) (m:=16) midCapCert478 midCapCert481

theorem midCapCert471 : (⟨0,32,208,256,148,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,148,244⟩) (m:=196) midCapCert472 midCapCert477

theorem midCapCert469 : (⟨0,32,208,256,0,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,0,244⟩) (m:=148) midCapCert470 midCapCert471

theorem midCapCert449 : (⟨0,32,160,256,0,244⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,256,0,244⟩) (m:=208) midCapCert450 midCapCert469

theorem midCapCert486 : (⟨0,32,160,184,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,160,184,244,296⟩) (m:=16) midCapCert487 midCapCert488

theorem midCapCert485 : (⟨0,32,160,208,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,244,296⟩) (m:=184) midCapCert486 midCapCert489

theorem midCapCert490 : (⟨0,32,160,208,296,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,296,360⟩) (m:=184) midCapCert491 midCapCert492

theorem midCapCert484 : (⟨0,32,160,208,244,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,208,244,360⟩) (m:=296) midCapCert485 midCapCert490

theorem midCapCert494 : (⟨0,32,160,184,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,160,184,360,488⟩) (m:=16) midCapCert495 midCapCert496

theorem midCapCert497 : (⟨0,32,184,208,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,184,208,360,488⟩) (m:=16) midCapCert498 midCapCert499

theorem midCapCert493 : (⟨0,32,160,208,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,208,360,488⟩) (m:=184) midCapCert494 midCapCert497

theorem midCapCert483 : (⟨0,32,160,208,244,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,208,244,488⟩) (m:=360) midCapCert484 midCapCert493

theorem midCapCert503 : (⟨0,16,208,256,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,16,208,256,244,296⟩) (m:=232) midCapCert504 midCapCert505

theorem midCapCert502 : (⟨0,32,208,256,244,296⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,208,256,244,296⟩) (m:=16) midCapCert503 midCapCert506

theorem midCapCert507 : (⟨0,32,208,256,296,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,208,256,296,360⟩) (m:=16) midCapCert508 midCapCert509

theorem midCapCert501 : (⟨0,32,208,256,244,360⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,244,360⟩) (m:=296) midCapCert502 midCapCert507

theorem midCapCert510 : (⟨0,32,208,256,360,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,208,256,360,488⟩) (m:=16) midCapCert511 midCapCert512

theorem midCapCert500 : (⟨0,32,208,256,244,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,208,256,244,488⟩) (m:=360) midCapCert501 midCapCert510

theorem midCapCert482 : (⟨0,32,160,256,244,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,160,256,244,488⟩) (m:=208) midCapCert483 midCapCert500

theorem midCapCert448 : (⟨0,32,160,256,0,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,256,0,488⟩) (m:=244) midCapCert449 midCapCert482

theorem midCapCert366 : (⟨0,32,96,256,0,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,256,0,488⟩) (m:=160) midCapCert367 midCapCert448

theorem midCapCert517 : (⟨0,32,96,108,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,108,488,800⟩) (m:=624) midCapCert518 midCapCert519

theorem midCapCert520 : (⟨0,32,108,120,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,108,120,488,800⟩) (m:=624) midCapCert521 midCapCert522

theorem midCapCert516 : (⟨0,32,96,120,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,120,488,800⟩) (m:=108) midCapCert517 midCapCert520

theorem midCapCert524 : (⟨0,32,96,108,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,96,108,800,1248⟩) (m:=16) midCapCert525 midCapCert526

theorem midCapCert527 : (⟨0,32,108,120,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,108,120,800,1248⟩) (m:=16) midCapCert528 midCapCert529

theorem midCapCert523 : (⟨0,32,96,120,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,120,800,1248⟩) (m:=108) midCapCert524 midCapCert527

theorem midCapCert515 : (⟨0,32,96,120,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,96,120,488,1248⟩) (m:=800) midCapCert516 midCapCert523

theorem midCapCert532 : (⟨0,32,120,136,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,136,488,800⟩) (m:=624) midCapCert533 midCapCert534

theorem midCapCert535 : (⟨0,32,136,160,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,136,160,488,800⟩) (m:=624) midCapCert536 midCapCert537

theorem midCapCert531 : (⟨0,32,120,160,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,488,800⟩) (m:=136) midCapCert532 midCapCert535

theorem midCapCert539 : (⟨0,32,120,136,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,120,136,800,1248⟩) (m:=16) midCapCert540 midCapCert541

theorem midCapCert542 : (⟨0,32,136,160,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,136,160,800,1248⟩) (m:=148) midCapCert543 midCapCert544

theorem midCapCert538 : (⟨0,32,120,160,800,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,120,160,800,1248⟩) (m:=136) midCapCert539 midCapCert542

theorem midCapCert530 : (⟨0,32,120,160,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,120,160,488,1248⟩) (m:=800) midCapCert531 midCapCert538

theorem midCapCert514 : (⟨0,32,96,160,488,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,96,160,488,1248⟩) (m:=120) midCapCert515 midCapCert530

theorem midCapCert548 : (⟨0,32,160,184,488,800⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,160,184,488,800⟩) (m:=624) midCapCert549 midCapCert550

end SharpKL
