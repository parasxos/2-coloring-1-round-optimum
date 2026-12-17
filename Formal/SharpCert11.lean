module

public import SharpCoverage

@[expose] public section


/-! Part 12 of 14 of the real contact cover.
The kernel checks every one of these 596 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part313 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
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
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part314 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part315 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part316 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
    (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part317 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part318 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part319 :
    Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part320 :
    Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part321 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x
          (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part322 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo startD))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part323 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
              (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y
        (.z
          (.x
            (.y
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
              (.z (.leaf 0 0 0) (.leaf 0 0 0)))
            (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part324 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part325 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxLo startD))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z
            (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
            (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part326 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part327 :
    Covered (BoxHi (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxHi (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.x
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part328 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo startD))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part329 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part330 :
    Covered (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part331 :
    Covered (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y
          (.z
            (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
            (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x
        (.leaf 0 0 0)
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part332 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.leaf 0 0 0)
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part333 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxHi (BoxLo startD))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0))))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part334 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part335 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part336 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxLo (BoxHi startd)))) := by
  refine ⟨(.z
    (.x
      (.y (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part337 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxHi (BoxHi (BoxLo startD))) (BoxHi (BoxLo (BoxHi startd))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.leaf 0 0 0)
          (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
        (.leaf 0 0 0)))
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part338 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part339 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part340 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part341 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part342 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part343 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part344 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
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
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part345 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd)))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.leaf 0 0 0) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part346 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo startD))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part347 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part348 :
    Covered (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part349 :
    Covered (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part350 :
    Covered (BoxLo (BoxHi (BoxLo (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
