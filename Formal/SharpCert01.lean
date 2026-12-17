module

public import SharpCoverage

@[expose] public section


/-! Part 2 of 14 of the real contact cover.
The kernel checks every one of these 576 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part010 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x
      (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 40 4 1)))))), ?_⟩
  decide +kernel

theorem part011 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 30 3 1) (.z (.leaf 0 0 0) (.leaf 40 4 1))) (.leaf 40 4 2))
      (.x (.y (.leaf 40 3 2) (.leaf 40 4 2)) (.leaf 60 3 2)))
    (.z
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y (.leaf 60 4 2) (.leaf 60 3 1)))
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 60 3 1)) (.leaf 60 4 2))
          (.z (.leaf 60 4 1) (.leaf 60 3 2)))
        (.leaf 60 3 1)))), ?_⟩
  decide +kernel

theorem part012 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part013 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x
        (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part014 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 60 4 1)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part015 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part016 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxHi (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.x
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y (.leaf 0 0 0) (.leaf 0 0 0))
          (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part017 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 60 4 1))
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1))
          (.z (.x (.leaf 60 4 1) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.leaf 0 0 0)))
    (.z
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0))
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part018 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxLo (BoxLo startD)) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 60 3 1) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 60 4 1)))
        (.leaf 0 0 0))
      (.x
        (.y (.z (.x (.leaf 60 3 1) (.leaf 0 0 0)) (.leaf 80 4 1)) (.leaf 0 0 0))
        (.leaf 0 0 0)))
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part019 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxLo startD)) (BoxLo (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z
            (.leaf 0 0 0)
            (.x
              (.leaf 0 0 0)
              (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
          (.z
            (.leaf 0 0 0)
            (.x
              (.leaf 0 0 0)
              (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))))))), ?_⟩
  decide +kernel

theorem part020 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxHi (BoxLo startD)) (BoxLo (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.z (.leaf 0 0 0) (.leaf 0 0 0))) (.leaf 0 0 0))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.leaf 0 0 0)))
    (.z
      (.x
        (.y
          (.z (.leaf 0 0 0) (.leaf 0 0 0))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0))
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part021 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxHi (BoxLo startD))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
    (.z
      (.leaf 0 0 0)
      (.x
        (.leaf 0 0 0)
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))), ?_⟩
  decide +kernel

theorem part022 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.leaf 0 0 0))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part023 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part024 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.x
    (.y
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
      (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.y
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part025 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
      (.x
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.z
      (.x
        (.leaf 0 0 0)
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

theorem part026 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxLo (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part027 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.x
    (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
    (.y
      (.z
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part028 :
    Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.y
    (.z
      (.x
        (.leaf 0 0 0)
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.z
      (.x
        (.leaf 0 0 0)
        (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.y (.leaf 0 0 0) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part029 :
    Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi startW))))) (BoxHi (BoxLo (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo startd))))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part030 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxHi (BoxLo startD))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.leaf 0 0 0))
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part031 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxHi (BoxHi (BoxLo startD))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.x
    (.y
      (.z
        (.leaf 0 0 0)
        (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
      (.leaf 0 0 0))
    (.y
      (.z
        (.x
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
          (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part032 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxHi (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))
        (.z
          (.x (.leaf 0 0 0) (.leaf 0 0 0))
          (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z
          (.x
            (.leaf 0 0 0)
            (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0))))
          (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part033 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxHi (BoxHi (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))
    (.x
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
      (.y
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
        (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part034 :
    Covered (BoxHi (BoxLo (BoxHi (BoxHi startW)))) (BoxHi (BoxHi (BoxLo startD))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.y
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part035 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxHi (BoxLo startD)) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))
    (.z
      (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
      (.x (.leaf 0 0 0) (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part036 :
    Covered (BoxHi startW) (BoxHi startD) (BoxLo (BoxLo startd)) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))))
      (.leaf 0 0 0))), ?_⟩
  decide +kernel

theorem part037 :
    Covered (BoxLo (BoxHi startW)) (BoxHi startD) (BoxHi (BoxLo startd)) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part038 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxLo (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z
      (.leaf 0 0 0)
      (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
    (.leaf 0 0 0)), ?_⟩
  decide +kernel

theorem part039 :
    Covered (BoxHi (BoxHi (BoxHi startW))) (BoxLo (BoxHi startD)) (BoxLo (BoxHi (BoxLo startd))) := by
  refine ⟨(.y
    (.z
      (.x
        (.y
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0))
      (.x
        (.y
          (.z
            (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))
            (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0)))
    (.z
      (.x (.leaf 0 0 0) (.leaf 0 0 0))
      (.x
        (.y
          (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
          (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
        (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part040 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxLo (BoxHi startD))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
          (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
        (.x (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0)) (.leaf 0 0 0))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
