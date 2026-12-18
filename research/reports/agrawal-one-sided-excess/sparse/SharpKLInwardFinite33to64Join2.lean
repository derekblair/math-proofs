import SharpKLInwardFinite33to64Join1

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem InwardFinite33to64Cert315 : (⟨41,48,60129542144,576460752303423488,22016,59392⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,60129542144,576460752303423488,22016,59392⟩) (m:=10696049115004928) InwardFinite33to64Cert316 InwardFinite33to64Cert317

theorem InwardFinite33to64Cert313 : (⟨41,48,285212672,576460752303423488,22016,59392⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,285212672,576460752303423488,22016,59392⟩) (m:=60129542144) InwardFinite33to64Cert314 InwardFinite33to64Cert315

theorem InwardFinite33to64Cert311 : (⟨41,48,229376,576460752303423488,22016,59392⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,229376,576460752303423488,22016,59392⟩) (m:=285212672) InwardFinite33to64Cert312 InwardFinite33to64Cert313

theorem InwardFinite33to64Cert309 : (⟨41,48,16,576460752303423488,22016,59392⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,16,576460752303423488,22016,59392⟩) (m:=229376) InwardFinite33to64Cert310 InwardFinite33to64Cert311

theorem InwardFinite33to64Cert349 : (⟨41,48,216172782113783808,468374361246531584,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,216172782113783808,468374361246531584,59392,86016⟩) (m:=378302368699121664) InwardFinite33to64Cert350 InwardFinite33to64Cert351

theorem InwardFinite33to64Cert348 : (⟨41,48,216172782113783808,576460752303423488,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,216172782113783808,576460752303423488,59392,86016⟩) (m:=468374361246531584) InwardFinite33to64Cert349 InwardFinite33to64Cert352

theorem InwardFinite33to64Cert346 : (⟨41,48,10696049115004928,576460752303423488,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,10696049115004928,576460752303423488,59392,86016⟩) (m:=216172782113783808) InwardFinite33to64Cert347 InwardFinite33to64Cert348

theorem InwardFinite33to64Cert344 : (⟨41,48,60129542144,576460752303423488,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,60129542144,576460752303423488,59392,86016⟩) (m:=10696049115004928) InwardFinite33to64Cert345 InwardFinite33to64Cert346

theorem InwardFinite33to64Cert342 : (⟨41,48,285212672,576460752303423488,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,285212672,576460752303423488,59392,86016⟩) (m:=60129542144) InwardFinite33to64Cert343 InwardFinite33to64Cert344

theorem InwardFinite33to64Cert340 : (⟨41,48,229376,576460752303423488,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,229376,576460752303423488,59392,86016⟩) (m:=285212672) InwardFinite33to64Cert341 InwardFinite33to64Cert342

theorem InwardFinite33to64Cert338 : (⟨41,48,16,576460752303423488,59392,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,16,576460752303423488,59392,86016⟩) (m:=229376) InwardFinite33to64Cert339 InwardFinite33to64Cert340

theorem InwardFinite33to64Cert308 : (⟨41,48,16,576460752303423488,22016,86016⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨41,48,16,576460752303423488,22016,86016⟩) (m:=59392) InwardFinite33to64Cert309 InwardFinite33to64Cert338

theorem InwardFinite33to64Cert364 : (⟨41,48,216172782113783808,468374361246531584,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,216172782113783808,468374361246531584,86016,131072⟩) (m:=378302368699121664) InwardFinite33to64Cert365 InwardFinite33to64Cert366

theorem InwardFinite33to64Cert363 : (⟨41,48,216172782113783808,576460752303423488,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,216172782113783808,576460752303423488,86016,131072⟩) (m:=468374361246531584) InwardFinite33to64Cert364 InwardFinite33to64Cert367

theorem InwardFinite33to64Cert361 : (⟨41,48,10696049115004928,576460752303423488,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,10696049115004928,576460752303423488,86016,131072⟩) (m:=216172782113783808) InwardFinite33to64Cert362 InwardFinite33to64Cert363

theorem InwardFinite33to64Cert359 : (⟨41,48,60129542144,576460752303423488,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,60129542144,576460752303423488,86016,131072⟩) (m:=10696049115004928) InwardFinite33to64Cert360 InwardFinite33to64Cert361

theorem InwardFinite33to64Cert357 : (⟨41,48,285212672,576460752303423488,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,285212672,576460752303423488,86016,131072⟩) (m:=60129542144) InwardFinite33to64Cert358 InwardFinite33to64Cert359

theorem InwardFinite33to64Cert355 : (⟨41,48,229376,576460752303423488,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,229376,576460752303423488,86016,131072⟩) (m:=285212672) InwardFinite33to64Cert356 InwardFinite33to64Cert357

theorem InwardFinite33to64Cert353 : (⟨41,48,16,576460752303423488,86016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨41,48,16,576460752303423488,86016,131072⟩) (m:=229376) InwardFinite33to64Cert354 InwardFinite33to64Cert355

theorem InwardFinite33to64Cert307 : (⟨41,48,16,576460752303423488,22016,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨41,48,16,576460752303423488,22016,131072⟩) (m:=86016) InwardFinite33to64Cert308 InwardFinite33to64Cert353

theorem InwardFinite33to64Cert193 : (⟨41,48,16,576460752303423488,94,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨41,48,16,576460752303423488,94,131072⟩) (m:=22016) InwardFinite33to64Cert194 InwardFinite33to64Cert307

theorem InwardFinite33to64Cert191 : (⟨41,48,16,576460752303423488,0,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨41,48,16,576460752303423488,0,131072⟩) (m:=94) InwardFinite33to64Cert192 InwardFinite33to64Cert193

theorem InwardFinite33to64Cert1 : (⟨33,48,16,576460752303423488,0,131072⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨33,48,16,576460752303423488,0,131072⟩) (m:=40) InwardFinite33to64Cert2 InwardFinite33to64Cert191

theorem InwardFinite33to64Cert401 : (⟨49,50,189151184349560832,576460752303423488,4224,8960⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,50,189151184349560832,576460752303423488,4224,8960⟩) (m:=243194379878006784) InwardFinite33to64Cert402 InwardFinite33to64Cert403

theorem InwardFinite33to64Cert404 : (⟨49,50,189151184349560832,576460752303423488,8960,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,50,189151184349560832,576460752303423488,8960,12032⟩) (m:=324259173170675712) InwardFinite33to64Cert405 InwardFinite33to64Cert406

theorem InwardFinite33to64Cert400 : (⟨49,50,189151184349560832,576460752303423488,4224,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,50,189151184349560832,576460752303423488,4224,12032⟩) (m:=8960) InwardFinite33to64Cert401 InwardFinite33to64Cert404

theorem InwardFinite33to64Cert398 : (⟨49,50,130604389193744384,576460752303423488,4224,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,50,130604389193744384,576460752303423488,4224,12032⟩) (m:=189151184349560832) InwardFinite33to64Cert399 InwardFinite33to64Cert400

theorem InwardFinite33to64Cert396 : (⟨49,50,130604389193744384,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,50,130604389193744384,576460752303423488,3200,12032⟩) (m:=4224) InwardFinite33to64Cert397 InwardFinite33to64Cert398

theorem InwardFinite33to64Cert412 : (⟨51,52,270215977642229760,486388759756013568,4224,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨51,52,270215977642229760,486388759756013568,4224,12032⟩) (m:=8960) InwardFinite33to64Cert413 InwardFinite33to64Cert414

theorem InwardFinite33to64Cert411 : (⟨51,52,270215977642229760,576460752303423488,4224,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨51,52,270215977642229760,576460752303423488,4224,12032⟩) (m:=486388759756013568) InwardFinite33to64Cert412 InwardFinite33to64Cert415

theorem InwardFinite33to64Cert409 : (⟨51,52,130604389193744384,576460752303423488,4224,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨51,52,130604389193744384,576460752303423488,4224,12032⟩) (m:=270215977642229760) InwardFinite33to64Cert410 InwardFinite33to64Cert411

theorem InwardFinite33to64Cert407 : (⟨51,52,130604389193744384,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨51,52,130604389193744384,576460752303423488,3200,12032⟩) (m:=4224) InwardFinite33to64Cert408 InwardFinite33to64Cert409

theorem InwardFinite33to64Cert395 : (⟨49,52,130604389193744384,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,52,130604389193744384,576460752303423488,3200,12032⟩) (m:=50) InwardFinite33to64Cert396 InwardFinite33to64Cert407

theorem InwardFinite33to64Cert393 : (⟨49,52,29273397577908224,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,52,29273397577908224,576460752303423488,3200,12032⟩) (m:=130604389193744384) InwardFinite33to64Cert394 InwardFinite33to64Cert395

theorem InwardFinite33to64Cert391 : (⟨49,52,29273397577908224,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,52,29273397577908224,576460752303423488,1984,12032⟩) (m:=3200) InwardFinite33to64Cert392 InwardFinite33to64Cert393

theorem InwardFinite33to64Cert389 : (⟨49,52,3435973836800,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,52,3435973836800,576460752303423488,1984,12032⟩) (m:=29273397577908224) InwardFinite33to64Cert390 InwardFinite33to64Cert391

theorem InwardFinite33to64Cert387 : (⟨49,52,60129542144,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,52,60129542144,576460752303423488,1984,12032⟩) (m:=3435973836800) InwardFinite33to64Cert388 InwardFinite33to64Cert389

theorem InwardFinite33to64Cert385 : (⟨49,52,60129542144,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,52,60129542144,576460752303423488,1152,12032⟩) (m:=1984) InwardFinite33to64Cert386 InwardFinite33to64Cert387

theorem InwardFinite33to64Cert383 : (⟨49,52,285212672,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,52,285212672,576460752303423488,1152,12032⟩) (m:=60129542144) InwardFinite33to64Cert384 InwardFinite33to64Cert385

theorem InwardFinite33to64Cert427 : (⟨53,56,76561193665298432,216172782113783808,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,56,76561193665298432,216172782113783808,3200,12032⟩) (m:=6144) InwardFinite33to64Cert428 InwardFinite33to64Cert429

theorem InwardFinite33to64Cert434 : (⟨53,54,216172782113783808,576460752303423488,3904,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,54,216172782113783808,576460752303423488,3904,8064⟩) (m:=270215977642229760) InwardFinite33to64Cert435 InwardFinite33to64Cert436

theorem InwardFinite33to64Cert432 : (⟨53,54,216172782113783808,576460752303423488,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,54,216172782113783808,576460752303423488,3200,8064⟩) (m:=3904) InwardFinite33to64Cert433 InwardFinite33to64Cert434

theorem InwardFinite33to64Cert437 : (⟨53,54,216172782113783808,576460752303423488,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,54,216172782113783808,576460752303423488,8064,12032⟩) (m:=360287970189639680) InwardFinite33to64Cert438 InwardFinite33to64Cert439

theorem InwardFinite33to64Cert431 : (⟨53,54,216172782113783808,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,54,216172782113783808,576460752303423488,3200,12032⟩) (m:=8064) InwardFinite33to64Cert432 InwardFinite33to64Cert437

theorem InwardFinite33to64Cert443 : (⟨55,56,216172782113783808,576460752303423488,3904,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨55,56,216172782113783808,576460752303423488,3904,8064⟩) (m:=270215977642229760) InwardFinite33to64Cert444 InwardFinite33to64Cert445

theorem InwardFinite33to64Cert441 : (⟨55,56,216172782113783808,576460752303423488,3200,8064⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨55,56,216172782113783808,576460752303423488,3200,8064⟩) (m:=3904) InwardFinite33to64Cert442 InwardFinite33to64Cert443

theorem InwardFinite33to64Cert449 : (⟨55,56,360287970189639680,522417556774977536,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨55,56,360287970189639680,522417556774977536,8064,12032⟩) (m:=432345564227567616) InwardFinite33to64Cert450 InwardFinite33to64Cert451

theorem InwardFinite33to64Cert448 : (⟨55,56,360287970189639680,576460752303423488,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨55,56,360287970189639680,576460752303423488,8064,12032⟩) (m:=522417556774977536) InwardFinite33to64Cert449 InwardFinite33to64Cert452

theorem InwardFinite33to64Cert446 : (⟨55,56,216172782113783808,576460752303423488,8064,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨55,56,216172782113783808,576460752303423488,8064,12032⟩) (m:=360287970189639680) InwardFinite33to64Cert447 InwardFinite33to64Cert448

theorem InwardFinite33to64Cert440 : (⟨55,56,216172782113783808,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨55,56,216172782113783808,576460752303423488,3200,12032⟩) (m:=8064) InwardFinite33to64Cert441 InwardFinite33to64Cert446

theorem InwardFinite33to64Cert430 : (⟨53,56,216172782113783808,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨53,56,216172782113783808,576460752303423488,3200,12032⟩) (m:=54) InwardFinite33to64Cert431 InwardFinite33to64Cert440

theorem InwardFinite33to64Cert426 : (⟨53,56,76561193665298432,576460752303423488,3200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,56,76561193665298432,576460752303423488,3200,12032⟩) (m:=216172782113783808) InwardFinite33to64Cert427 InwardFinite33to64Cert430

theorem InwardFinite33to64Cert424 : (⟨53,56,76561193665298432,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,56,76561193665298432,576460752303423488,1984,12032⟩) (m:=3200) InwardFinite33to64Cert425 InwardFinite33to64Cert426

theorem InwardFinite33to64Cert422 : (⟨53,56,10696049115004928,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,56,10696049115004928,576460752303423488,1984,12032⟩) (m:=76561193665298432) InwardFinite33to64Cert423 InwardFinite33to64Cert424

theorem InwardFinite33to64Cert420 : (⟨53,56,60129542144,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,56,60129542144,576460752303423488,1984,12032⟩) (m:=10696049115004928) InwardFinite33to64Cert421 InwardFinite33to64Cert422

theorem InwardFinite33to64Cert418 : (⟨53,56,60129542144,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨53,56,60129542144,576460752303423488,1152,12032⟩) (m:=1984) InwardFinite33to64Cert419 InwardFinite33to64Cert420

theorem InwardFinite33to64Cert416 : (⟨53,56,285212672,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨53,56,285212672,576460752303423488,1152,12032⟩) (m:=60129542144) InwardFinite33to64Cert417 InwardFinite33to64Cert418

theorem InwardFinite33to64Cert382 : (⟨49,56,285212672,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨49,56,285212672,576460752303423488,1152,12032⟩) (m:=52) InwardFinite33to64Cert383 InwardFinite33to64Cert416

theorem InwardFinite33to64Cert380 : (⟨49,56,229376,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,229376,576460752303423488,1152,12032⟩) (m:=285212672) InwardFinite33to64Cert381 InwardFinite33to64Cert382

theorem InwardFinite33to64Cert378 : (⟨49,56,16,576460752303423488,1152,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨49,56,16,576460752303423488,1152,12032⟩) (m:=229376) InwardFinite33to64Cert379 InwardFinite33to64Cert380

theorem InwardFinite33to64Cert376 : (⟨49,56,16,576460752303423488,528,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,56,16,576460752303423488,528,12032⟩) (m:=1152) InwardFinite33to64Cert377 InwardFinite33to64Cert378

theorem InwardFinite33to64Cert374 : (⟨49,56,16,576460752303423488,200,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,56,16,576460752303423488,200,12032⟩) (m:=528) InwardFinite33to64Cert375 InwardFinite33to64Cert376

theorem InwardFinite33to64Cert372 : (⟨49,56,16,576460752303423488,51,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,56,16,576460752303423488,51,12032⟩) (m:=200) InwardFinite33to64Cert373 InwardFinite33to64Cert374

theorem InwardFinite33to64Cert370 : (⟨49,56,16,576460752303423488,0,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨49,56,16,576460752303423488,0,12032⟩) (m:=51) InwardFinite33to64Cert371 InwardFinite33to64Cert372

theorem InwardFinite33to64Cert486 : (⟨57,58,243194379878006784,576460752303423488,3584,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,58,243194379878006784,576460752303423488,3584,7424⟩) (m:=288230376151711744) InwardFinite33to64Cert487 InwardFinite33to64Cert488

theorem InwardFinite33to64Cert484 : (⟨57,58,189151184349560832,576460752303423488,3584,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,58,189151184349560832,576460752303423488,3584,7424⟩) (m:=243194379878006784) InwardFinite33to64Cert485 InwardFinite33to64Cert486

theorem InwardFinite33to64Cert482 : (⟨57,58,189151184349560832,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,58,189151184349560832,576460752303423488,2880,7424⟩) (m:=3584) InwardFinite33to64Cert483 InwardFinite33to64Cert484

theorem InwardFinite33to64Cert480 : (⟨57,58,126100789566373888,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,58,126100789566373888,576460752303423488,2880,7424⟩) (m:=189151184349560832) InwardFinite33to64Cert481 InwardFinite33to64Cert482

theorem InwardFinite33to64Cert478 : (⟨57,58,76561193665298432,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,58,76561193665298432,576460752303423488,2880,7424⟩) (m:=126100789566373888) InwardFinite33to64Cert479 InwardFinite33to64Cert480

theorem InwardFinite33to64Cert476 : (⟨57,58,76561193665298432,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,58,76561193665298432,576460752303423488,1984,7424⟩) (m:=2880) InwardFinite33to64Cert477 InwardFinite33to64Cert478

theorem InwardFinite33to64Cert495 : (⟨59,60,216172782113783808,576460752303423488,3584,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨59,60,216172782113783808,576460752303423488,3584,7424⟩) (m:=270215977642229760) InwardFinite33to64Cert496 InwardFinite33to64Cert497

theorem InwardFinite33to64Cert493 : (⟨59,60,216172782113783808,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨59,60,216172782113783808,576460752303423488,2880,7424⟩) (m:=3584) InwardFinite33to64Cert494 InwardFinite33to64Cert495

theorem InwardFinite33to64Cert491 : (⟨59,60,76561193665298432,576460752303423488,2880,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨59,60,76561193665298432,576460752303423488,2880,7424⟩) (m:=216172782113783808) InwardFinite33to64Cert492 InwardFinite33to64Cert493

theorem InwardFinite33to64Cert489 : (⟨59,60,76561193665298432,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨59,60,76561193665298432,576460752303423488,1984,7424⟩) (m:=2880) InwardFinite33to64Cert490 InwardFinite33to64Cert491

theorem InwardFinite33to64Cert475 : (⟨57,60,76561193665298432,576460752303423488,1984,7424⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨57,60,76561193665298432,576460752303423488,1984,7424⟩) (m:=58) InwardFinite33to64Cert476 InwardFinite33to64Cert489

theorem InwardFinite33to64Cert501 : (⟨57,58,360287970189639680,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,58,360287970189639680,576460752303423488,7424,12032⟩) (m:=468374361246531584) InwardFinite33to64Cert502 InwardFinite33to64Cert503

theorem InwardFinite33to64Cert504 : (⟨59,60,360287970189639680,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨59,60,360287970189639680,576460752303423488,7424,12032⟩) (m:=468374361246531584) InwardFinite33to64Cert505 InwardFinite33to64Cert506

theorem InwardFinite33to64Cert500 : (⟨57,60,360287970189639680,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitN (b:=⟨57,60,360287970189639680,576460752303423488,7424,12032⟩) (m:=58) InwardFinite33to64Cert501 InwardFinite33to64Cert504

theorem InwardFinite33to64Cert498 : (⟨57,60,76561193665298432,576460752303423488,7424,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitQ (b:=⟨57,60,76561193665298432,576460752303423488,7424,12032⟩) (m:=360287970189639680) InwardFinite33to64Cert499 InwardFinite33to64Cert500

theorem InwardFinite33to64Cert474 : (⟨57,60,76561193665298432,576460752303423488,1984,12032⟩ : InwardFiniteBox).Certified :=
  inward_finite_splitA (b:=⟨57,60,76561193665298432,576460752303423488,1984,12032⟩) (m:=7424) InwardFinite33to64Cert475 InwardFinite33to64Cert498

end SharpKL
