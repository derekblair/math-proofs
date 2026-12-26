import SharpKLOutwardMidJoin0

namespace SharpKL
open Real Set
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem midCapCert175 : (⟨0,32,32,50,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,50,376,688⟩) (m:=41) midCapCert176 midCapCert183

theorem midCapCert192 : (⟨0,32,32,36,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,36,688,1248⟩) (m:=912) midCapCert193 midCapCert194

theorem midCapCert197 : (⟨0,32,36,41,912,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,36,41,912,1248⟩) (m:=16) midCapCert198 midCapCert199

theorem midCapCert195 : (⟨0,32,36,41,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,36,41,688,1248⟩) (m:=912) midCapCert196 midCapCert197

theorem midCapCert191 : (⟨0,32,32,41,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,41,688,1248⟩) (m:=36) midCapCert192 midCapCert195

theorem midCapCert201 : (⟨0,32,41,50,688,912⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,41,50,688,912⟩) (m:=45) midCapCert202 midCapCert203

theorem midCapCert204 : (⟨0,32,41,50,912,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,41,50,912,1248⟩) (m:=45) midCapCert205 midCapCert206

theorem midCapCert200 : (⟨0,32,41,50,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,41,50,688,1248⟩) (m:=912) midCapCert201 midCapCert204

theorem midCapCert190 : (⟨0,32,32,50,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,50,688,1248⟩) (m:=41) midCapCert191 midCapCert200

theorem midCapCert174 : (⟨0,32,32,50,376,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,50,376,1248⟩) (m:=688) midCapCert175 midCapCert190

theorem midCapCert210 : (⟨0,32,50,59,376,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,50,59,376,488⟩) (m:=16) midCapCert211 midCapCert212

theorem midCapCert213 : (⟨0,32,50,59,488,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,50,59,488,688⟩) (m:=16) midCapCert214 midCapCert215

theorem midCapCert209 : (⟨0,32,50,59,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,50,59,376,688⟩) (m:=488) midCapCert210 midCapCert213

theorem midCapCert217 : (⟨0,32,59,72,376,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,59,72,376,488⟩) (m:=16) midCapCert218 midCapCert219

theorem midCapCert220 : (⟨0,32,59,72,488,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,59,72,488,688⟩) (m:=66) midCapCert221 midCapCert222

theorem midCapCert216 : (⟨0,32,59,72,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,59,72,376,688⟩) (m:=488) midCapCert217 midCapCert220

theorem midCapCert208 : (⟨0,32,50,72,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,72,376,688⟩) (m:=59) midCapCert209 midCapCert216

theorem midCapCert225 : (⟨0,32,50,59,688,912⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,59,688,912⟩) (m:=54) midCapCert226 midCapCert227

theorem midCapCert228 : (⟨0,32,50,59,912,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,59,912,1248⟩) (m:=54) midCapCert229 midCapCert230

theorem midCapCert224 : (⟨0,32,50,59,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,50,59,688,1248⟩) (m:=912) midCapCert225 midCapCert228

theorem midCapCert232 : (⟨0,32,59,72,688,912⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,59,72,688,912⟩) (m:=66) midCapCert233 midCapCert234

theorem midCapCert235 : (⟨0,32,59,72,912,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,59,72,912,1248⟩) (m:=66) midCapCert236 midCapCert237

theorem midCapCert231 : (⟨0,32,59,72,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,59,72,688,1248⟩) (m:=912) midCapCert232 midCapCert235

theorem midCapCert223 : (⟨0,32,50,72,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,72,688,1248⟩) (m:=59) midCapCert224 midCapCert231

theorem midCapCert207 : (⟨0,32,50,72,376,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,50,72,376,1248⟩) (m:=688) midCapCert208 midCapCert223

theorem midCapCert173 : (⟨0,32,32,72,376,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,72,376,1248⟩) (m:=50) midCapCert174 midCapCert207

theorem midCapCert242 : (⟨0,32,32,36,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,32,36,1248,1696⟩) (m:=16) midCapCert243 midCapCert244

theorem midCapCert241 : (⟨0,32,32,36,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,36,1248,4096⟩) (m:=1696) midCapCert242 midCapCert245

theorem midCapCert247 : (⟨0,32,36,41,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,36,41,1248,1696⟩) (m:=16) midCapCert248 midCapCert249

theorem midCapCert250 : (⟨0,32,36,41,1696,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,36,41,1696,4096⟩) (m:=39) midCapCert251 midCapCert252

theorem midCapCert246 : (⟨0,32,36,41,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,36,41,1248,4096⟩) (m:=1696) midCapCert247 midCapCert250

theorem midCapCert240 : (⟨0,32,32,41,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,41,1248,4096⟩) (m:=36) midCapCert241 midCapCert246

theorem midCapCert254 : (⟨0,32,41,50,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,41,50,1248,1696⟩) (m:=45) midCapCert255 midCapCert256

theorem midCapCert258 : (⟨0,32,41,45,1696,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,41,45,1696,4096⟩) (m:=16) midCapCert259 midCapCert260

theorem midCapCert263 : (⟨16,32,45,50,1696,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨16,32,45,50,1696,4096⟩) (m:=48) midCapCert264 midCapCert265

theorem midCapCert261 : (⟨0,32,45,50,1696,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,45,50,1696,4096⟩) (m:=16) midCapCert262 midCapCert263

theorem midCapCert257 : (⟨0,32,41,50,1696,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,41,50,1696,4096⟩) (m:=45) midCapCert258 midCapCert261

theorem midCapCert253 : (⟨0,32,41,50,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,41,50,1248,4096⟩) (m:=1696) midCapCert254 midCapCert257

theorem midCapCert239 : (⟨0,32,32,50,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,50,1248,4096⟩) (m:=41) midCapCert240 midCapCert253

theorem midCapCert271 : (⟨0,32,50,56,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,56,1696,2240⟩) (m:=53) midCapCert272 midCapCert273

theorem midCapCert269 : (⟨0,32,50,56,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,50,56,1248,2240⟩) (m:=1696) midCapCert270 midCapCert271

theorem midCapCert275 : (⟨0,32,56,63,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,56,63,1248,1696⟩) (m:=16) midCapCert276 midCapCert277

theorem midCapCert278 : (⟨0,32,56,63,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,56,63,1696,2240⟩) (m:=59) midCapCert279 midCapCert280

theorem midCapCert274 : (⟨0,32,56,63,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,56,63,1248,2240⟩) (m:=1696) midCapCert275 midCapCert278

theorem midCapCert268 : (⟨0,32,50,63,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,63,1248,2240⟩) (m:=56) midCapCert269 midCapCert274

theorem midCapCert282 : (⟨0,32,50,56,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,56,2240,4096⟩) (m:=53) midCapCert283 midCapCert284

theorem midCapCert287 : (⟨16,32,56,63,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨16,32,56,63,2240,4096⟩) (m:=59) midCapCert288 midCapCert289

theorem midCapCert285 : (⟨0,32,56,63,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,56,63,2240,4096⟩) (m:=16) midCapCert286 midCapCert287

theorem midCapCert281 : (⟨0,32,50,63,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,63,2240,4096⟩) (m:=56) midCapCert282 midCapCert285

theorem midCapCert267 : (⟨0,32,50,63,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,50,63,1248,4096⟩) (m:=2240) midCapCert268 midCapCert281

theorem midCapCert292 : (⟨0,32,63,72,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,63,72,1248,1696⟩) (m:=16) midCapCert293 midCapCert294

theorem midCapCert295 : (⟨0,32,63,72,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,63,72,1696,2240⟩) (m:=68) midCapCert296 midCapCert297

theorem midCapCert291 : (⟨0,32,63,72,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,63,72,1248,2240⟩) (m:=1696) midCapCert292 midCapCert295

theorem midCapCert299 : (⟨0,32,63,68,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,63,68,2240,4096⟩) (m:=3136) midCapCert300 midCapCert301

theorem midCapCert302 : (⟨0,32,68,72,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,68,72,2240,4096⟩) (m:=3136) midCapCert303 midCapCert304

theorem midCapCert298 : (⟨0,32,63,72,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,63,72,2240,4096⟩) (m:=68) midCapCert299 midCapCert302

theorem midCapCert290 : (⟨0,32,63,72,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,63,72,1248,4096⟩) (m:=2240) midCapCert291 midCapCert298

theorem midCapCert266 : (⟨0,32,50,72,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,50,72,1248,4096⟩) (m:=63) midCapCert267 midCapCert290

theorem midCapCert238 : (⟨0,32,32,72,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,72,1248,4096⟩) (m:=50) midCapCert239 midCapCert266

theorem midCapCert172 : (⟨0,32,32,72,376,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,32,72,376,4096⟩) (m:=1248) midCapCert173 midCapCert238

theorem midCapCert309 : (⟨0,32,72,84,376,488⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,72,84,376,488⟩) (m:=16) midCapCert310 midCapCert311

theorem midCapCert312 : (⟨0,32,72,84,488,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,72,84,488,688⟩) (m:=16) midCapCert313 midCapCert314

theorem midCapCert308 : (⟨0,32,72,84,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,84,376,688⟩) (m:=488) midCapCert309 midCapCert312

theorem midCapCert317 : (⟨0,32,84,96,488,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,84,96,488,688⟩) (m:=16) midCapCert318 midCapCert319

theorem midCapCert315 : (⟨0,32,84,96,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,84,96,376,688⟩) (m:=488) midCapCert316 midCapCert317

theorem midCapCert307 : (⟨0,32,72,96,376,688⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,376,688⟩) (m:=84) midCapCert308 midCapCert315

theorem midCapCert322 : (⟨0,32,72,84,688,912⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,72,84,688,912⟩) (m:=16) midCapCert323 midCapCert324

theorem midCapCert325 : (⟨0,32,72,84,912,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,84,912,1248⟩) (m:=78) midCapCert326 midCapCert327

theorem midCapCert321 : (⟨0,32,72,84,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,84,688,1248⟩) (m:=912) midCapCert322 midCapCert325

theorem midCapCert330 : (⟨0,32,84,96,912,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitP (b:=⟨0,32,84,96,912,1248⟩) (m:=16) midCapCert331 midCapCert332

theorem midCapCert328 : (⟨0,32,84,96,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,84,96,688,1248⟩) (m:=912) midCapCert329 midCapCert330

theorem midCapCert320 : (⟨0,32,72,96,688,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,688,1248⟩) (m:=84) midCapCert321 midCapCert328

theorem midCapCert306 : (⟨0,32,72,96,376,1248⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,96,376,1248⟩) (m:=688) midCapCert307 midCapCert320

theorem midCapCert336 : (⟨0,32,72,78,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,78,1248,2240⟩) (m:=1696) midCapCert337 midCapCert338

theorem midCapCert339 : (⟨0,32,78,84,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,78,84,1248,2240⟩) (m:=1696) midCapCert340 midCapCert341

theorem midCapCert335 : (⟨0,32,72,84,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,84,1248,2240⟩) (m:=78) midCapCert336 midCapCert339

theorem midCapCert343 : (⟨0,32,72,78,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,78,2240,4096⟩) (m:=3136) midCapCert344 midCapCert345

theorem midCapCert346 : (⟨0,32,78,84,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,78,84,2240,4096⟩) (m:=3136) midCapCert347 midCapCert348

theorem midCapCert342 : (⟨0,32,72,84,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,84,2240,4096⟩) (m:=78) midCapCert343 midCapCert346

theorem midCapCert334 : (⟨0,32,72,84,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,84,1248,4096⟩) (m:=2240) midCapCert335 midCapCert342

theorem midCapCert351 : (⟨0,32,84,96,1248,1696⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,84,96,1248,1696⟩) (m:=90) midCapCert352 midCapCert353

theorem midCapCert354 : (⟨0,32,84,96,1696,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,84,96,1696,2240⟩) (m:=90) midCapCert355 midCapCert356

theorem midCapCert350 : (⟨0,32,84,96,1248,2240⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,84,96,1248,2240⟩) (m:=1696) midCapCert351 midCapCert354

theorem midCapCert358 : (⟨0,32,84,90,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,84,90,2240,4096⟩) (m:=3136) midCapCert359 midCapCert360

theorem midCapCert361 : (⟨0,32,90,96,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,90,96,2240,4096⟩) (m:=3136) midCapCert362 midCapCert363

theorem midCapCert357 : (⟨0,32,84,96,2240,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,84,96,2240,4096⟩) (m:=90) midCapCert358 midCapCert361

theorem midCapCert349 : (⟨0,32,84,96,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,84,96,1248,4096⟩) (m:=2240) midCapCert350 midCapCert357

theorem midCapCert333 : (⟨0,32,72,96,1248,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,72,96,1248,4096⟩) (m:=84) midCapCert334 midCapCert349

theorem midCapCert305 : (⟨0,32,72,96,376,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitT (b:=⟨0,32,72,96,376,4096⟩) (m:=1248) midCapCert306 midCapCert333

theorem midCapCert171 : (⟨0,32,32,96,376,4096⟩ : OutwardMidBox).Certified :=
  outward_mid_splitQ (b:=⟨0,32,32,96,376,4096⟩) (m:=72) midCapCert172 midCapCert305

end SharpKL
