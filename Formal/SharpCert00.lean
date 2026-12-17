module

public import SharpCoverage

@[expose] public section


/-! Part 1 of 14 of the real contact cover.
The kernel checks every one of these 123 closed dyadic cells. -/

namespace Colouring.Sharp.Cover

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem part000 :
    Covered (BoxLo startW) startD (BoxLo startd) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part001 :
    Covered (BoxHi startW) (BoxLo startD) (BoxLo (BoxLo startd)) := by
  refine ⟨(.x
    (.leaf 0 0 0)
    (.y
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))), ?_⟩
  decide +kernel

theorem part002 :
    Covered (BoxLo (BoxHi startW)) (BoxLo (BoxLo startD)) (BoxLo (BoxHi (BoxLo startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part003 :
    Covered (BoxLo (BoxLo (BoxHi startW))) (BoxLo (BoxLo startD)) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.leaf 0 0 0), ?_⟩
  decide +kernel

theorem part004 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxLo (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.z
    (.leaf 0 0 0)
    (.x
      (.leaf 0 0 0)
      (.y
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z (.leaf 0 0 0) (.leaf 0 0 0))
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))))), ?_⟩
  decide +kernel

theorem part005 :
    Covered (BoxHi (BoxLo (BoxHi startW))) (BoxHi (BoxLo (BoxLo startD))) (BoxHi (BoxHi (BoxLo startd))) := by
  refine ⟨(.z
    (.leaf 0 0 0)
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0))))
              (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))))))))), ?_⟩
  decide +kernel

theorem part006 :
    Covered (BoxLo (BoxHi startW)) (BoxHi (BoxLo startD)) (BoxHi (BoxLo startd)) := by
  refine ⟨(.z
    (.leaf 0 0 0)
    (.x
      (.leaf 0 0 0)
      (.y
        (.z
          (.leaf 0 0 0)
          (.x
            (.leaf 0 0 0)
            (.y
              (.z
                (.leaf 0 0 0)
                (.x (.leaf 0 0 0) (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.leaf 0 0 0))))
              (.leaf 0 0 0))))
        (.leaf 0 0 0)))), ?_⟩
  decide +kernel

theorem part007 :
    Covered (BoxHi (BoxHi startW)) (BoxLo (BoxLo startD)) (BoxLo (BoxHi (BoxLo startd))) := by
  refine ⟨(.x
    (.y
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.leaf 0 0 0) (.leaf 0 0 0))
            (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0))))))
      (.z
        (.leaf 0 0 0)
        (.x
          (.leaf 0 0 0)
          (.y
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
            (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x
          (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
          (.leaf 0 0 0))))), ?_⟩
  decide +kernel

theorem part008 :
    Covered (BoxLo (BoxHi (BoxHi startW))) (BoxLo (BoxLo (BoxLo startD))) (BoxLo (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.x
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0))))
    (.y
      (.z (.x (.leaf 0 0 0) (.leaf 0 0 0)) (.x (.leaf 0 0 0) (.leaf 0 0 0)))
      (.z
        (.x (.leaf 0 0 0) (.leaf 0 0 0))
        (.x (.y (.leaf 0 0 0) (.leaf 0 0 0)) (.y (.leaf 0 0 0) (.leaf 60 4 1)))))), ?_⟩
  decide +kernel

theorem part009 :
    Covered (BoxLo (BoxLo (BoxHi (BoxHi startW)))) (BoxLo (BoxLo (BoxLo (BoxLo startD)))) (BoxHi (BoxHi (BoxHi (BoxLo startd)))) := by
  refine ⟨(.z
    (.x (.leaf 0 0 0) (.y (.leaf 0 0 0) (.leaf 0 0 0)))
    (.x
      (.y (.z (.leaf 0 0 0) (.leaf 0 0 0)) (.z (.leaf 0 0 0) (.leaf 0 0 0)))
      (.y
        (.z (.leaf 0 0 0) (.leaf 20 3 1))
        (.z (.leaf 0 0 0) (.x (.leaf 0 0 0) (.leaf 0 0 0)))))), ?_⟩
  decide +kernel

end Colouring.Sharp.Cover
