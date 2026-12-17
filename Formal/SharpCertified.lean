module

public import SharpCert00
public import SharpCert01
public import SharpCert02
public import SharpCert03
public import SharpCert04
public import SharpCert05
public import SharpCert06
public import SharpCert07
public import SharpCert08
public import SharpCert09
public import SharpCert10
public import SharpCert11
public import SharpCert12
public import SharpCert13

@[expose] public section


/-! Combining the 415 proved subtrees covers the entire domain.
Each child shares its midpoint boundary with its sibling. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem certified : Covered startW startD startd :=
  (joinZ
    (joinX
      part000
      (joinY
        (joinZ
          part001
          (joinX
            (joinY
              (joinZ
                part002
                (joinX
                  part003
                  (joinY part004 part005)))
              part006)
            (joinY
              (joinZ
                part007
                (joinX
                  (joinY
                    (joinZ
                      part008
                      (joinX
                        (joinY part009 part010)
                        part011))
                    (joinZ
                      (joinX part012 part013)
                      (joinX
                        (joinY
                          part014
                          (joinZ part015 part016))
                        part017)))
                  part018))
              (joinZ
                (joinX part019 part020)
                (joinX
                  (joinY
                    (joinZ
                      (joinX
                        part021
                        (joinY part022 part023))
                      (joinX
                        (joinY
                          (joinZ
                            part024
                            (joinX part025 part026))
                          (joinZ
                            part027
                            (joinX part028 part029)))
                        part030))
                    (joinZ
                      part031
                      (joinX
                        (joinY part032 part033)
                        part034)))
                  part035)))))
        (joinZ
          part036
          (joinX
            part037
            (joinY
              (joinZ
                (joinX part038 part039)
                (joinX
                  (joinY
                    (joinZ part040 part041)
                    part042)
                  part043))
              part044)))))
    (joinX
      (joinY
        (joinZ
          part045
          (joinX
            part046
            (joinY
              (joinZ part047 part048)
              part049)))
        part050)
      (joinY
        (joinZ
          (joinX
            (joinY
              (joinZ
                (joinX
                  part051
                  (joinY
                    (joinZ
                      (joinX
                        part052
                        (joinY
                          part053
                          (joinZ part054 part055)))
                      (joinX
                        (joinY
                          part056
                          (joinZ
                            part057
                            (joinX
                              part058
                              (joinY part059 part060))))
                        (joinY
                          (joinZ
                            part061
                            (joinX part062 part063))
                          (joinZ
                            (joinX
                              part064
                              (joinY part065 part066))
                            (joinX
                              (joinY
                                part067
                                (joinZ part068 part069))
                              part070)))))
                    (joinZ
                      (joinX
                        part071
                        (joinY
                          (joinZ
                            part072
                            (joinX
                              part073
                              (joinY part074 part075)))
                          (joinZ
                            part076
                            (joinX
                              (joinY part077 part078)
                              (joinY part079 part080)))))
                      (joinX
                        (joinY
                          (joinZ
                            part081
                            (joinX
                              part082
                              (joinY
                                part083
                                (joinZ part084 part085))))
                          (joinZ
                            part086
                            (joinX
                              part087
                              (joinY
                                (joinZ
                                  part088
                                  (joinX
                                    part089
                                    (joinY part090 part091)))
                                (joinZ
                                  (joinX part092 part093)
                                  (joinX part094 part095))))))
                        (joinY
                          (joinZ
                            (joinX
                              (joinY
                                part096
                                (joinZ part097 part098))
                              (joinY
                                (joinZ part099 part100)
                                (joinZ part101 part102)))
                            (joinX
                              (joinY
                                (joinZ
                                  (joinX part103 part104)
                                  (joinX
                                    (joinY part105 part106)
                                    part107))
                                (joinZ
                                  (joinX part108 part109)
                                  (joinX
                                    (joinY part110 part111)
                                    part112)))
                              part113))
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part114 part115)
                                (joinZ part116 part117))
                              (joinY
                                (joinZ part118 part119)
                                (joinZ part120 part121)))
                            (joinX
                              (joinY
                                (joinZ
                                  (joinX part122 part123)
                                  (joinX
                                    (joinY part124 part125)
                                    part126))
                                (joinZ
                                  (joinX part127 part128)
                                  part129))
                              part130)))))))
                (joinX
                  (joinY
                    (joinZ
                      (joinX
                        part131
                        (joinY
                          part132
                          (joinZ part133 part134)))
                      (joinX
                        part135
                        (joinY
                          (joinZ
                            (joinX part136 part137)
                            part138)
                          (joinZ
                            (joinX
                              part139
                              (joinY part140 part141))
                            (joinX part142 part143)))))
                    (joinZ
                      (joinX
                        part144
                        (joinY
                          (joinZ
                            part145
                            (joinX
                              part146
                              (joinY part147 part148)))
                          (joinZ
                            part149
                            (joinX
                              part150
                              (joinY
                                (joinZ part151 part152)
                                part153)))))
                      (joinX
                        part154
                        (joinY
                          (joinZ
                            (joinX
                              (joinY part155 part156)
                              (joinY
                                (joinZ part157 part158)
                                (joinZ
                                  (joinX part159 part160)
                                  part161)))
                            (joinX
                              (joinY part162 part163)
                              part164))
                          (joinZ
                            (joinX
                              part165
                              (joinY
                                (joinZ part166 part167)
                                (joinZ part168 part169)))
                            (joinX
                              (joinY part170 part171)
                              part172))))))
                  (joinY
                    (joinZ
                      (joinX
                        (joinY
                          (joinZ
                            (joinX
                              part173
                              (joinY part174 part175))
                            (joinX
                              (joinY part176 part177)
                              part178))
                          (joinZ
                            (joinX
                              (joinY part179 part180)
                              (joinY
                                (joinZ part181 part182)
                                (joinZ part183 part184)))
                            (joinX
                              (joinY
                                (joinZ part185 part186)
                                (joinZ part187 part188))
                              (joinY part189 part190))))
                        (joinY
                          part191
                          (joinZ
                            (joinX
                              (joinY part192 part193)
                              part194)
                            part195)))
                      (joinX
                        (joinY
                          part196
                          (joinZ
                            (joinX
                              (joinY part197 part198)
                              part199)
                            part200))
                        part201))
                    (joinZ
                      (joinX
                        (joinY
                          (joinZ
                            (joinX
                              (joinY
                                part202
                                (joinZ part203 part204))
                              (joinY
                                (joinZ
                                  (joinX
                                    part205
                                    (joinY part206 part207))
                                  (joinX
                                    (joinY part208 part209)
                                    (joinY part210 part211)))
                                (joinZ
                                  (joinX
                                    part212
                                    (joinY part213 part214))
                                  (joinX
                                    (joinY part215 part216)
                                    part217))))
                            (joinX
                              (joinY
                                (joinZ
                                  (joinX
                                    part218
                                    (joinY part219 part220))
                                  (joinX
                                    part221
                                    (joinY part222 part223)))
                                (joinZ
                                  (joinX
                                    part224
                                    (joinY part225 part226))
                                  (joinX
                                    (joinY part227 part228)
                                    part229)))
                              (joinY
                                (joinZ
                                  (joinX
                                    (joinY part230 part231)
                                    part232)
                                  part233)
                                (joinZ part234 part235))))
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ
                                  part236
                                  (joinX part237 part238))
                                (joinZ
                                  part239
                                  (joinX part240 part241)))
                              (joinY
                                (joinZ
                                  (joinX
                                    (joinY part242 part243)
                                    (joinY part244 part245))
                                  (joinX
                                    (joinY part246 part247)
                                    part248))
                                (joinZ
                                  (joinX part249 part250)
                                  (joinX part251 part252))))
                            (joinX
                              (joinY
                                (joinZ
                                  (joinX
                                    part253
                                    (joinY part254 part255))
                                  (joinX part256 part257))
                                (joinZ
                                  (joinX part258 part259)
                                  part260))
                              (joinY
                                (joinZ part261 part262)
                                part263))))
                        (joinY
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part264 part265)
                                part266)
                              part267)
                            part268)
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part269 part270)
                                part271)
                              part272)
                            part273)))
                      (joinX
                        (joinY
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part274 part275)
                                part276)
                              part277)
                            part278)
                          (joinZ
                            (joinX
                              (joinY part279 part280)
                              part281)
                            part282))
                        part283)))))
              (joinZ
                (joinX
                  part284
                  (joinY
                    (joinZ
                      (joinX
                        part285
                        (joinY
                          (joinZ
                            (joinX
                              part286
                              (joinY part287 part288))
                            (joinX
                              (joinY part289 part290)
                              (joinY part291 part292)))
                          (joinZ
                            part293
                            (joinX
                              part294
                              (joinY part295 part296)))))
                      (joinX
                        (joinY
                          (joinZ
                            part297
                            (joinX
                              part298
                              (joinY
                                (joinZ
                                  part299
                                  (joinX part300 part301))
                                (joinZ part302 part303))))
                          (joinZ
                            part304
                            (joinX
                              part305
                              (joinY part306 part307))))
                        (joinY
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part308 part309)
                                (joinZ part310 part311))
                              part312)
                            (joinX
                              (joinY
                                (joinZ part313 part314)
                                part315)
                              part316))
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part317 part318)
                                part319)
                              part320)
                            part321))))
                    (joinZ
                      (joinX
                        part322
                        (joinY part323 part324))
                      (joinX
                        part325
                        (joinY part326 part327)))))
                (joinX
                  (joinY
                    (joinZ
                      (joinX
                        part328
                        (joinY
                          (joinZ
                            part329
                            (joinX part330 part331))
                          part332))
                      (joinX
                        part333
                        (joinY
                          (joinZ part334 part335)
                          part336)))
                    part337)
                  (joinY
                    (joinZ
                      (joinX
                        (joinY
                          (joinZ
                            (joinX
                              (joinY
                                (joinZ part338 part339)
                                part340)
                              (joinY
                                (joinZ part341 part342)
                                part343))
                            (joinX
                              (joinY
                                (joinZ part344 part345)
                                part346)
                              part347))
                          (joinZ
                            (joinX part348 part349)
                            part350))
                        part351)
                      part352)
                    (joinZ
                      (joinX part353 part354)
                      part355)))))
            (joinY
              (joinZ
                (joinX
                  (joinY
                    (joinZ
                      (joinX
                        (joinY
                          part356
                          (joinZ part357 part358))
                        part359)
                      part360)
                    (joinZ
                      (joinX
                        (joinY
                          (joinZ
                            (joinX part361 part362)
                            (joinX
                              (joinY part363 part364)
                              part365))
                          (joinZ
                            (joinX
                              (joinY part366 part367)
                              part368)
                            (joinX
                              (joinY part369 part370)
                              part371)))
                        part372)
                      part373))
                  part374)
                part375)
              (joinZ
                (joinX
                  (joinY
                    (joinZ
                      (joinX
                        (joinY
                          (joinZ
                            (joinX
                              (joinY part376 part377)
                              part378)
                            part379)
                          part380)
                        part381)
                      part382)
                    (joinZ part383 part384))
                  part385)
                part386)))
          (joinX
            (joinY
              (joinZ
                (joinX
                  (joinY
                    (joinZ
                      (joinX
                        (joinY part387 part388)
                        (joinY part389 part390))
                      part391)
                    (joinZ
                      (joinX
                        (joinY part392 part393)
                        (joinY part394 part395))
                      part396))
                  part397)
                part398)
              (joinZ
                (joinX part399 part400)
                part401))
            part402))
        (joinZ
          (joinX
            (joinY
              (joinZ
                (joinX
                  part403
                  (joinY part404 part405))
                (joinX part406 part407))
              part408)
            (joinY
              (joinZ
                (joinX
                  (joinY part409 part410)
                  part411)
                part412)
              part413))
          part414))))

#print axioms certified

end Colouring.Sharp.Cover
