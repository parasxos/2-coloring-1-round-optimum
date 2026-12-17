module

public import SharpCoverage

@[expose] public section


/-! Part 13 of 14 of the real contact cover.
The kernel checks every one of these 595 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part351 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo startD))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z
            (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part352 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxLo (BoxHi (BoxLo startD))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z
              (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part353 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo startD))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part354 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo startD))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part355 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxHi (BoxHi (BoxLo startD))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part356 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 20 3 2) (.z (.x (.leaf 0 0 0) (.leaf 40 3 1)) (.leaf 40 3 3))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 20 3 1)) (.leaf 20 3 2))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 30 3 1))
          (.x (.leaf 30 3 1) (.leaf 40 3 1))))
      (.y (.leaf 30 3 2) (.leaf 40 3 2)))), ?_⟩
  decide +kernel

theorem part357 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 40 3 1)) (.x (.leaf 40 4 1) (.leaf 60 3 1)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 3 1))
        (.x (.leaf 40 4 1) (.leaf 60 3 1))))), ?_⟩
  decide +kernel

theorem part358 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 40 4 1))
        (.x (.y (.leaf 40 3 1) (.leaf 40 4 1)) (.leaf 40 4 1)))
      (.z
        (.x
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 60 3 1))))
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1))))
          (.leaf 40 4 2))))
    (.y
      (.z (.x (.leaf 40 3 2) (.leaf 60 3 2)) (.leaf 40 4 2))
      (.z (.x (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 2)))), ?_⟩
  decide +kernel

theorem part359 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z (.x (.leaf 40 4 2) (.leaf 60 3 1)) (.x (.leaf 40 3 2) (.leaf 60 3 1)))
    (.z
      (.x (.y (.leaf 60 3 3) (.leaf 60 3 1)) (.leaf 80 3 1))
      (.x (.leaf 60 4 2) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part360 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxLo (BoxLo startD))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 20 3 2) (.z (.leaf 30 4 2) (.leaf 40 3 2))) (.leaf 40 4 2))
        (.x (.leaf 30 4 2) (.leaf 40 3 2)))
      (.z
        (.x
          (.y
            (.z (.x (.leaf 40 4 1) (.leaf 40 3 2)) (.x (.leaf 40 4 2) (.leaf 60 3 2)))
            (.z
              (.x (.y (.leaf 40 4 1) (.leaf 40 4 2)) (.leaf 60 3 2))
              (.x (.leaf 40 4 2) (.leaf 60 3 1))))
          (.y (.leaf 60 3 2) (.leaf 60 3 1)))
        (.x (.y (.leaf 40 4 3) (.z (.leaf 60 3 4) (.leaf 60 3 1))) (.leaf 60 3 2))))
    (.y (.z (.leaf 60 4 2) (.leaf 60 4 1)) (.leaf 60 3 3))), ?_⟩
  decide +kernel

theorem part361 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part362 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)) (.leaf 60 3 1))
      (.x (.leaf 60 4 1) (.leaf 60 3 1)))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.leaf 60 4 1))
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part363 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
      (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part364 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 60 4 2) (.z (.leaf 60 4 1) (.leaf 60 4 1))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 2))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 60 4 1) (.leaf 60 3 1))))
      (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part365 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.x (.leaf 60 3 1) (.leaf 80 3 1)) (.leaf 60 4 1))
    (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part366 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part367 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part368 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.leaf 0 0 0))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part369 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part370 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part371 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part372 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 60 3 1) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part373 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxLo (BoxLo startD))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z
              (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 3 1))
              (.x (.leaf 60 4 1) (.leaf 60 3 1)))
            (.z
              (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 3 1))
              (.x (.leaf 60 4 1) (.leaf 0 0 0))))
          (.y (.leaf 60 3 1) (.leaf 0 0 0)))
        (.x (.y (.leaf 60 4 2) (.z (.leaf 60 4 2) (.leaf 80 3 1))) (.leaf 80 3 1)))
      (.z
        (.x
          (.y
            (.z
              (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.x (.leaf 60 4 1) (.leaf 0 0 0)))
            (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part374 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxLo (BoxLo startD)) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part375 :
    Covered (BoxHi (BoxHi startW)) (BoxLo (BoxLo startD)) (BoxHi (BoxLo (BoxHi startd))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z (.x (.leaf 40 3 2) (.leaf 60 3 1)) (.x (.leaf 40 3 2) (.leaf 60 3 1)))
            (.z (.x (.leaf 40 4 3) (.leaf 60 3 1)) (.x (.leaf 60 3 2) (.leaf 0 0 0))))
          (.y (.leaf 60 4 1) (.leaf 0 0 0)))
        (.x (.y (.leaf 60 4 2) (.leaf 60 3 1)) (.leaf 0 0 0)))
      (.z
        (.x
          (.y
            (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part376 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part377 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part378 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part379 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part380 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
            (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part381 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxHi (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y (.leaf 0 0 0) (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part382 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxHi (BoxLo startD))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part383 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxHi (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z
              (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z
              (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x
          (.y
            (.z
              (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part384 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxHi (BoxLo startD))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part385 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxHi (BoxLo startD)) (BoxLo (BoxLo (BoxHi startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part386 :
    Covered (BoxHi (BoxHi startW)) (BoxHi (BoxLo startD)) (BoxHi (BoxLo (BoxHi startd))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
