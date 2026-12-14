import MathProofs.Erdos366.Scan
import MathProofs.Erdos366.Roots

/-!
# A complete smaller run of the same directional search

The cutoff is on the upper member, so the single remaining endpoint
is checked separately. Intervals in the cube coordinate have unequal
lengths because the number of available kernels decreases with it.
-/

namespace Erdos366

section Tables

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def p1000 : ℕ :=
  0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

private theorem table1000 : primorial 1000 = p1000 := by decide +kernel

private def p6000 : ℕ :=
  0x4b1d4408182f60b476bccae9ced862c37ff71e75d71d90d126c65da54d89f69ede968e0a456e1089ee2821c3b706731eb4873d90891e1a05b2160eff1be4df6f24d8b67a45e0ed1b317389fab822329b82a3c2e5843d8df2450abcfebc4386f152a4422d7960caf6075dbd80e99d852714d6bdbad191ed4983239d682370e6f6930ef18a2966f1bd959a54ae1316ee47ffec1c18cdf30b4c9499277ff679d20d1bd2baf0a6e395ab9475b5cc29e5a2d6724cd67654ca349f460e2f866adbb69460899d44a941b6eed589b885955dc2625192d92f4092cf9b832c3cb3e6b055adb97abe88a90d9fa83c380e3ba36e0b33de11729397c9b798f7d3bdf91823f853d2cc6f0a1da95bcf1230eafc38c153528a2964ef953509b5564853cc06cc07ceb3c286573307868ac0764f7d113ea70c8f5790d3066dd48a6aaf87c052324a7705d42e793ed9f209c3ebca4dce748ad602b9a7db6a139dfbc238b4b0a1fd9e3c22fbbc50c6f0957937d119065e7deb98f0ce5c6abfdfc9d6f3dd7b3849fcd1eec41fb7468db5ccfbc6cec5bc39e304d077836e573558d1791dbe19edf76937fe1f059bdf568b739d496fddabe4c78aa7472844b9897ce602011e45da75b5969c9a126d6639fc00a2b1759bd1ebee58898efc560e6cdd38c6527cd304f9d4274c8a6abb9e5999cc064c5fceeba565f14acfe8af7741b2aa731b52bff1d709970005251d56463f3d08d821da8845156e051e1767e2b78d15a4c0d8dfc69c06e732979862627f2508466b6071c19f0e99f718cfe4b8679321cb16f2fdbe01aec41e50dc7050277c9912ebeb48a24f6000a71e27238d4ac78b9f560028e39b44da2f70e4d0d4d4ecff364a13212c3f9c7cd6b920fbe382507c47783d609ce23cc11c791613f3a367501fac268f81aed211c351108545dd943cad56f3e896e1f7c534c573dc8382b5953a9be278898152d5b4aafb1f4f2245ff44942de1fc0c08441d32093776b62f4642832f4aa4fce9615fefc14d5919bed59db07281399d9068d7224affc2bd6ddf8df77e6e37bf8a3e3997524d58036be11f3115c025d92dcb13aedd1ba763369875278c3c36d30bbe50bfe3621b3c1fd106e021a6ab57116072f83238ff8a445f414dc20b2c65275148b27ba1e7cebe5357391e577d82dd2c9f4631bbb4cdefe590ac2a90b67190fe87b447e242ee112f78f99b604a4f7aeca918f250e108a57d648ffdb0b8c04b571041079f4513199ed393f61664a1c7bceed70fd64f1968396004280abb202e012194120c53a2470c062c59f5ddd20100b20e8165fea4fbb282720982619c4fcbb97d2dbf47264d8a02c0feaab554d85a2c89c321b507d78055e6fbef25beb20fcbeaa4c893a2802388d048a07a870b88729a6738e9d24eee41f95ba13ca1016b1b551c2d0a6092f36f73cfee1c180526284f93f784acd9f095c8f3da0be930085230a4405365e43701626365f01e1f42a0512738e262b686

private theorem table6000 : primorial 6000 = p6000 := by decide +kernel

private theorem interval {lo hi : ℕ} (h₁ : 1 ≤ lo) (h₂ : lo < hi) (h₃ : hi ≤ 100001)
    (ht : band isPower p1000 p6000 (10 ^ 15) lo hi 17 = true) :
    Clear (10 ^ 15) lo hi := by
  have h : Bounds 1000 6000 (10 ^ 15) lo hi 17 :=
    ⟨h₁,h₂,(Nat.pow_le_pow_left (show lo ≤ 100000 by omega) 3).trans (by decide),
      by norm_num; omega, by decide, by decide, by decide, by decide⟩
  rw [← table1000, ← table6000] at ht
  exact (band_iff (fun _ => isPower_iff) h).mp ht

-- Serial evaluation bounds peak memory even on high-core machines.
set_option Elab.async false

private theorem from1 : Clear (10 ^ 15) 1 2 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from2 : Clear (10 ^ 15) 2 4 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from4 : Clear (10 ^ 15) 4 8 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from8 : Clear (10 ^ 15) 8 15 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from15 : Clear (10 ^ 15) 15 26 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from26 : Clear (10 ^ 15) 26 43 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from43 : Clear (10 ^ 15) 43 67 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from67 : Clear (10 ^ 15) 67 101 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from101 : Clear (10 ^ 15) 101 148 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from148 : Clear (10 ^ 15) 148 210 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from210 : Clear (10 ^ 15) 210 290 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from290 : Clear (10 ^ 15) 290 393 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from393 : Clear (10 ^ 15) 393 521 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from521 : Clear (10 ^ 15) 521 682 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from682 : Clear (10 ^ 15) 682 884 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from884 : Clear (10 ^ 15) 884 1132 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from1132 : Clear (10 ^ 15) 1132 1430 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from1430 : Clear (10 ^ 15) 1430 1781 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from1781 : Clear (10 ^ 15) 1781 2202 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from2202 : Clear (10 ^ 15) 2202 2690 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from2690 : Clear (10 ^ 15) 2690 3259 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from3259 : Clear (10 ^ 15) 3259 3896 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from3896 : Clear (10 ^ 15) 3896 4650 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from4650 : Clear (10 ^ 15) 4650 5522 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from5522 : Clear (10 ^ 15) 5522 6438 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from6438 : Clear (10 ^ 15) 6438 7541 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from7541 : Clear (10 ^ 15) 7541 8969 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from8969 : Clear (10 ^ 15) 8969 10601 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from10601 : Clear (10 ^ 15) 10601 12381 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from12381 : Clear (10 ^ 15) 12381 14381 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from14381 : Clear (10 ^ 15) 14381 16470 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from16470 : Clear (10 ^ 15) 16470 18970 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from18970 : Clear (10 ^ 15) 18970 21470 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from21470 : Clear (10 ^ 15) 21470 24255 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from24255 : Clear (10 ^ 15) 24255 27588 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from27588 : Clear (10 ^ 15) 27588 30921 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from30921 : Clear (10 ^ 15) 30921 35632 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from35632 : Clear (10 ^ 15) 35632 41578 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from41578 : Clear (10 ^ 15) 41578 51578 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from51578 : Clear (10 ^ 15) 51578 61578 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from61578 : Clear (10 ^ 15) 61578 71578 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from71578 : Clear (10 ^ 15) 71578 81578 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from81578 : Clear (10 ^ 15) 81578 91578 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

private theorem from91578 : Clear (10 ^ 15) 91578 100001 :=
  interval (by decide) (by decide) (by decide) (by decide +kernel)

theorem clear15 : Clear (10 ^ 15) 1 100001 :=
  (((((from1.join from2).join (from4.join (from8.join from15))).join
    ((from26.join (from43.join from67)).join
    (from101.join (from148.join from210)))).join
    (((from290.join from393).join (from521.join (from682.join from884))).join
    ((from1132.join (from1430.join from1781)).join
    (from2202.join (from2690.join from3259))))).join
    ((((from3896.join from4650).join (from5522.join (from6438.join from7541))).join
    ((from8969.join (from10601.join from12381)).join
    (from14381.join (from16470.join from18970)))).join
    (((from21470.join from24255).join (from27588.join (from30921.join from35632))).join
    ((from41578.join (from51578.join from61578)).join
    (from71578.join (from81578.join from91578))))))

end Tables

end Erdos366
