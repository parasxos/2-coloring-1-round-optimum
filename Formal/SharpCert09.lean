module

public import SharpCoverage

@[expose] public section


/-! Part 10 of 14 of the real contact cover.
The kernel checks every one of these 596 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part248 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1)))
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 0 0 0)))
      (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part249 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part250 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part251 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part252 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part253 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part254 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part255 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
        (.z (.leaf 0 0 0) (.leaf 60 4 1))))), ?_⟩
  decide +kernel

theorem part256 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.leaf 60 4 1) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part257 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 60 4 1) (.leaf 60 4 1)) (.z (.leaf 60 4 1) (.leaf 60 4 1)))
        (.y (.leaf 60 4 1) (.leaf 60 4 1)))
      (.x (.leaf 60 4 2) (.leaf 60 4 1)))
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 60 4 1)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.leaf 60 4 1) (.leaf 0 0 0)))
      (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part258 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part259 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x
        (.y (.leaf 0 0 0) (.leaf 0 0 0))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part260 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.y
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part261 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
          (.y (.leaf 60 4 1) (.leaf 60 4 1)))
        (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
          (.y (.leaf 60 4 1) (.leaf 80 4 1)))
        (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1))))
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 80 4 1)))), ?_⟩
  decide +kernel

theorem part262 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 80 4 1)))
    (.y (.leaf 60 4 1) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part263 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part264 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 40 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.leaf 40 4 1) (.leaf 40 4 1)))
        (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1)))
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 3 1))))
          (.y (.leaf 40 4 1) (.leaf 60 3 2)))
        (.x (.y (.z (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)) (.leaf 60 3 1))))
    (.y
      (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 2))
      (.z (.x (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 2)))), ?_⟩
  decide +kernel

theorem part265 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 2))
      (.z (.x (.leaf 40 4 2) (.leaf 60 3 1)) (.leaf 60 4 1)))
    (.y (.leaf 60 3 1) (.leaf 60 3 1))), ?_⟩
  decide +kernel

theorem part266 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
              (.z (.leaf 60 4 1) (.leaf 60 4 1)))
            (.y (.leaf 60 4 1) (.leaf 60 4 1)))
          (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
        (.z
          (.x (.y (.leaf 60 4 1) (.leaf 60 4 2)) (.leaf 60 4 1))
          (.x (.leaf 60 4 1) (.leaf 60 4 1))))
      (.y (.leaf 60 4 2) (.z (.leaf 60 4 1) (.leaf 60 4 1))))
    (.x
      (.y
        (.z (.leaf 60 4 2) (.leaf 60 4 1))
        (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1)))
      (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part267 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.x (.leaf 60 3 2) (.leaf 60 3 1)) (.leaf 60 4 1))
    (.z (.x (.leaf 60 4 1) (.leaf 80 3 1)) (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part268 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 60 3 1) (.leaf 60 3 1)) (.leaf 60 3 1))
        (.x (.leaf 60 3 1) (.leaf 60 3 1)))
      (.z
        (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 3 1))
        (.x (.leaf 60 3 2) (.leaf 0 0 0))))
    (.y (.leaf 60 3 1) (.leaf 80 3 1))), ?_⟩
  decide +kernel

theorem part269 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y
            (.z (.leaf 60 4 1) (.leaf 60 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
          (.leaf 60 4 1))
        (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
          (.y (.leaf 80 3 1) (.leaf 0 0 0)))
        (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part270 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 60 4 1) (.leaf 80 3 1)) (.leaf 60 4 1))
      (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part271 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part272 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part273 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 80 3 1) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part274 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 40 4 1)))
          (.y (.leaf 40 4 1) (.leaf 40 4 1)))
        (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1)))
      (.z
        (.x
          (.y
            (.z (.leaf 0 0 0) (.leaf 40 4 1))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.leaf 40 4 1) (.z (.leaf 40 4 1) (.leaf 60 3 1))))
        (.x (.y (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))))
    (.y
      (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 2))
      (.z (.x (.leaf 40 4 2) (.leaf 60 3 1)) (.x (.leaf 60 3 1) (.leaf 60 3 1))))), ?_⟩
  decide +kernel

theorem part275 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 40 4 1) (.leaf 40 4 1)) (.leaf 40 4 1))
      (.z (.x (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 40 4 2)))
    (.y (.leaf 40 4 1) (.leaf 60 3 1))), ?_⟩
  decide +kernel

theorem part276 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
            (.y (.leaf 60 4 1) (.leaf 60 4 1)))
          (.x (.y (.leaf 60 3 1) (.leaf 60 4 1)) (.leaf 60 4 1)))
        (.z
          (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
          (.x (.leaf 60 4 1) (.leaf 60 4 1))))
      (.y
        (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1))
        (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1))))
    (.x
      (.y (.z (.x (.leaf 60 3 2) (.leaf 60 3 1)) (.leaf 60 4 1)) (.leaf 60 4 2))
      (.y (.leaf 60 3 2) (.leaf 60 4 1)))), ?_⟩
  decide +kernel

theorem part277 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 40 4 1) (.leaf 60 3 2)) (.leaf 60 3 1))
      (.x (.leaf 60 3 1) (.leaf 60 3 1)))
    (.z
      (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
      (.x (.leaf 60 4 1) (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part278 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 40 4 1) (.leaf 60 3 1)) (.leaf 60 3 1))
        (.x (.leaf 60 3 1) (.leaf 60 3 1)))
      (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 2)))
    (.y (.leaf 60 4 1) (.leaf 60 4 1))), ?_⟩
  decide +kernel

theorem part279 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 60 4 1) (.leaf 60 4 1)) (.leaf 60 4 1))
          (.x (.leaf 60 4 1) (.leaf 60 4 1)))
        (.z
          (.x (.y (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1))
          (.x (.leaf 60 4 1) (.leaf 80 3 1))))
      (.y
        (.z (.x (.leaf 60 4 1) (.leaf 60 3 1)) (.leaf 60 4 1))
        (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.x
      (.y (.z (.leaf 60 4 1) (.leaf 60 4 1)) (.z (.leaf 60 4 1) (.leaf 0 0 0)))
      (.y (.leaf 80 3 1) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
