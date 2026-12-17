module

public import SharpCoverage

@[expose] public section


/-! Part 14 of 14 of the real contact cover.
The kernel checks every one of these 476 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part387 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 10 4 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 20 4 1)))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 10 4 1)) (.z (.leaf 20 4 1) (.leaf 30 3 1)))
      (.y (.leaf 10 4 2) (.z (.leaf 20 4 1) (.leaf 30 3 2))))), ?_⟩
  decide +kernel

theorem part388 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 4 1)))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 40 4 1) (.leaf 40 4 1)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 3 1))
        (.z (.leaf 40 4 1) (.leaf 40 4 1)))
      (.y
        (.z (.x (.leaf 30 4 1) (.leaf 40 3 1)) (.leaf 40 3 2))
        (.z (.leaf 40 4 1) (.leaf 40 4 1))))), ?_⟩
  decide +kernel

theorem part389 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 10 4 1) (.leaf 10 4 1)) (.leaf 10 4 2))
        (.z (.x (.leaf 20 4 1) (.leaf 20 4 1)) (.x (.leaf 20 4 1) (.leaf 30 3 1))))
      (.y (.leaf 10 4 2) (.z (.x (.leaf 30 3 1) (.leaf 30 3 2)) (.leaf 30 3 2))))
    (.x (.y (.leaf 20 3 1) (.leaf 30 3 2)) (.y (.leaf 30 3 1) (.leaf 40 3 2)))), ?_⟩
  decide +kernel

theorem part390 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 30 4 1) (.leaf 40 3 1)) (.y (.leaf 40 3 1) (.leaf 40 3 1)))
          (.x (.leaf 30 4 1) (.leaf 40 3 1)))
        (.z
          (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
          (.x (.leaf 40 4 1) (.leaf 40 3 2))))
      (.y
        (.z (.x (.leaf 40 3 2) (.leaf 40 3 2)) (.leaf 40 4 2))
        (.z (.x (.leaf 40 4 2) (.leaf 40 3 2)) (.leaf 40 4 2))))
    (.x (.y (.leaf 40 4 2) (.leaf 40 4 2)) (.leaf 40 4 2))), ?_⟩
  decide +kernel

theorem part391 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxLo (BoxLo (BoxLo startD))) (BoxHi (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 20 3 1) (.leaf 30 3 2)) (.leaf 20 4 2))
        (.x (.leaf 30 3 2) (.leaf 30 3 2)))
      (.z (.x (.leaf 30 5 3) (.leaf 40 4 2)) (.leaf 40 4 2)))
    (.y
      (.z (.x (.leaf 20 4 2) (.leaf 30 3 2)) (.leaf 40 3 2))
      (.z (.x (.leaf 40 3 2) (.leaf 40 3 2)) (.leaf 40 3 3)))), ?_⟩
  decide +kernel

theorem part392 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.y
        (.z
          (.x
            (.y (.leaf 0 0 0) (.leaf 0 0 0))
            (.y (.leaf 40 4 1) (.z (.leaf 0 0 0) (.leaf 40 4 1))))
          (.x (.leaf 40 4 1) (.leaf 40 4 1)))
        (.z
          (.x
            (.y (.leaf 0 0 0) (.leaf 0 0 0))
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 40 4 1)) (.leaf 40 4 1))
        (.z (.leaf 60 4 1) (.leaf 60 3 1)))
      (.y (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 1)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part393 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 60 4 1) (.leaf 0 0 0)))
          (.x (.leaf 60 4 1) (.leaf 60 4 1)))
        (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y (.leaf 60 4 1) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part394 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2))
          (.x (.leaf 40 4 1) (.leaf 60 3 1)))
        (.z
          (.x (.y (.leaf 60 3 1) (.leaf 60 3 2)) (.leaf 60 4 1))
          (.x (.leaf 60 3 1) (.leaf 60 3 1))))
      (.y
        (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 2))
        (.z (.x (.leaf 60 3 2) (.leaf 60 3 1)) (.leaf 60 4 1))))
    (.x (.y (.leaf 40 4 1) (.leaf 60 4 1)) (.y (.leaf 60 3 1) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part395 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 80 3 1) (.leaf 0 0 0)) (.leaf 60 4 1))
          (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part396 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxHi (BoxLo (BoxLo startD))) (BoxHi (BoxLo (BoxHi (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 40 4 2) (.leaf 40 4 1)) (.leaf 60 4 1))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y
      (.z (.x (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 1))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part397 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxLo (BoxLo startD)) (BoxLo (BoxHi (BoxHi startd))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.y (.leaf 30 3 1) (.leaf 40 3 2)) (.leaf 30 3 2)) (.leaf 30 4 3))
          (.z
            (.x (.y (.leaf 40 4 2) (.leaf 40 4 2)) (.leaf 40 3 4))
            (.x (.leaf 40 3 3) (.leaf 60 3 2))))
        (.y (.leaf 40 4 2) (.z (.leaf 60 4 2) (.leaf 60 3 1))))
      (.x (.y (.leaf 40 3 3) (.leaf 60 4 2)) (.leaf 40 4 2)))
    (.z
      (.x
        (.y
          (.z
            (.x (.y (.leaf 60 3 2) (.leaf 60 4 1)) (.leaf 60 4 1))
            (.x (.leaf 60 3 1) (.leaf 0 0 0)))
          (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.y (.leaf 60 4 1) (.leaf 0 0 0)))
      (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part398 :
    Covered (BoxLo (BoxHi startW)) (BoxLo (BoxLo startD)) (BoxHi (BoxHi (BoxHi startd))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 40 3 2) (.leaf 60 3 1)) (.leaf 30 4 2))
        (.x (.leaf 40 3 1) (.leaf 60 3 1)))
      (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 5 3)) (.leaf 0 0 0)))
    (.y
      (.z (.x (.leaf 40 4 2) (.leaf 80 3 1)) (.x (.leaf 60 3 1) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part399 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxHi (BoxLo startD)) (BoxLo (BoxHi (BoxHi startd))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z
            (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
            (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.y
          (.z
            (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
            (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part400 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxHi (BoxLo startD)) (BoxLo (BoxHi (BoxHi startd))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part401 :
    Covered (BoxLo (BoxHi startW)) (BoxHi (BoxLo startD)) (BoxHi (BoxHi (BoxHi startd))) := by
  refine ⟨(.x
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part402 :
    Covered (BoxHi (BoxHi startW)) (BoxLo startD) (BoxHi (BoxHi startd)) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.x (.leaf 60 4 2) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.leaf 0 0 0))
      (.leaf 0 0 0))
    (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part403 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part404 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxLo (BoxLo (BoxHi startD))) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
              (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y
        (.z
          (.x
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part405 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxHi (BoxLo (BoxHi startD))) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.z
    (.leaf 0 0 0)
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part406 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxHi (BoxLo (BoxHi startd))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part407 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxHi (BoxLo (BoxHi startd))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part408 :
    Covered (BoxLo (BoxHi startW)) (BoxHi (BoxHi startD)) (BoxLo (BoxHi startd)) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0)))
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part409 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxLo (BoxHi startD))) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part410 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxLo (BoxHi startD))) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part411 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part412 :
    Covered (BoxHi (BoxHi startW)) (BoxLo (BoxHi startD)) (BoxHi (BoxLo (BoxHi startd))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part413 :
    Covered (BoxHi (BoxHi startW)) (BoxHi (BoxHi startD)) (BoxLo (BoxHi startd)) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.leaf 0 0 0))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part414 :
    Covered (BoxHi startW) (BoxHi startD) (BoxHi (BoxHi startd)) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z
              (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
              (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0)))
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
